-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PlanarReduction

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Chords
open Radial

noncomputable def axes : R2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

theorem axes_volume : MeasurePreserving axes volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem coord (s y : ℝ) : axes.symm (s,y) = WithLp.toLp 2 ![s,y] := by
  ext i
  fin_cases i <;> rfl

theorem polar (r θ : ℝ) : axes.symm (polarCoord.symm (r,θ)) = rot2Equiv θ (axisPoint r) := by
  rw [polarCoord_symm_apply,coord,rot2Equiv_apply]
  simp [axisPoint,mul_comm]

theorem inner_polar {F : R2 → R2 → ENNReal} (hf : Measurable F.uncurry) (x : R2) :
    (∫⁻ y, F x y) = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * F x (x + rot2Equiv θ (axisPoint r)) := by
  let f := fun p : ℝ × ℝ => F x (x+axes.symm p)
  have hm : Measurable (fun z => F x (x+z)) :=
    hf.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hpol : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • f (polarCoord.symm p)) := by
    simp only [smul_eq_mul,polarCoord_symm_apply]
    exact measurable_fst.ennreal_ofReal.mul (hm.comp (axes.symm.measurable.comp (by fun_prop)))
  rw [← lintegral_add_left_eq_self (F x) x,← axes_volume.symm.lintegral_comp hm]
  change (∫⁻ p, f p) = _
  rw [← lintegral_comp_polarCoord_symm f,polarCoord_target,Measure.volume_eq_prod,
    ← Measure.prod_restrict,lintegral_prod_symm _ hpol.aemeasurable]
  simp only [smul_eq_mul,f,polar]

/-- For a rotationally invariant nonnegative pair kernel the direction
can be fixed before integrating over both endpoints of the chord. -/
theorem horizontal {F : R2 → R2 → ENNReal} (hf : Measurable F.uncurry)
    (hi : ∀ θ x y, F (rot2Equiv θ x) (rot2Equiv θ y) = F x y) :
    (∫⁻ x, ∫⁻ y, F x y) = ENNReal.ofReal (2*Real.pi) *
      ∫⁻ y : ℝ, ∫⁻ s : ℝ, ∫⁻ r in Ioi (0:ℝ),
        ENNReal.ofReal r * F (axes.symm (s,y)) (axes.symm (s,y)+axisPoint r) := by
  let J := fun x θ => ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * F x (x + rot2Equiv θ (axisPoint r))
  let G := fun x => ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * F x (x + axisPoint r)
  have hJ : Measurable J.uncurry := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun p : (R2 × ℝ) × ℝ => ENNReal.ofReal p.2 *
        F p.1.1 (p.1.1 + rot2Equiv p.1.2 (axisPoint p.2))) ?_
    refine measurable_snd.ennreal_ofReal.mul (hf.comp (measurable_fst.fst.prodMk
      (measurable_fst.fst.add ?_)))
    simp_rw [rot2Equiv_apply]
    simp [axisPoint]
    fun_prop
  have hG : Measurable G := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun p : R2 × ℝ => ENNReal.ofReal p.2 * F p.1 (p.1 + axisPoint p.2)) ?_
    refine measurable_snd.ennreal_ofReal.mul (hf.comp (measurable_fst.prodMk
      (measurable_fst.add ?_)))
    unfold axisPoint
    fun_prop
  have hconst (θ : ℝ) : (∫⁻ x, J x θ) = ∫⁻ x, G x := by
    have hm : Measurable (fun x => J x θ) := hJ.comp (measurable_id.prodMk measurable_const)
    rw [← (rot2Equiv θ).measurePreserving.lintegral_comp hm]
    simp only [J,← map_add,hi,G]
  simp_rw [inner_polar hf]
  change (∫⁻ x, ∫⁻ θ in Ioo (-Real.pi) Real.pi, J x θ) = _
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  simp_rw [hconst]
  rw [setLIntegral_const,Real.volume_Ioo,show Real.pi - -Real.pi = 2*Real.pi by ring,mul_comm,
    ← axes_volume.symm.lintegral_comp hG,Measure.volume_eq_prod,
    lintegral_prod_symm (fun p => G (axes.symm p)) (hG.comp axes.symm.measurable).aemeasurable]

end AdhesionContactLaw.Chords
