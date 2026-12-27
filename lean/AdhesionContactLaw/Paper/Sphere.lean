-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.SphericalKernel
public import AdhesionContactLaw.Proofs.EllipsePatch

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

theorem disk_eq {a : ℝ} (ha : 0 < a) : openEllipse a (1*a) = Metric.ball (0:R2) a := by
  ext x
  simp only [openEllipse,one_mul,Set.mem_ofPred_eq,Metric.mem_ball,dist_zero_right]
  rw [div_pow,div_pow,← add_div,div_lt_one (by positivity : 0 < a^2)]
  have he : ‖x‖^2=x 0^2+x 1^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two,Real.norm_eq_abs]
  rw [← he]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

theorem sphere_seminorm {a : ℝ} (ha : 0 < a) (R : ℝ) :
    gagliardoEnergyENN (Metric.ball (0:R2) a) (ellipsoidProfile R R) =
      ENNReal.ofReal (32*Real.pi*a^5/(45*R^2)) := by
  let D := Metric.ball (0:R2) a
  let h := ellipsoidProfile R R
  let F := fun x y : R2 => ENNReal.ofReal ((h x-h y)^2 / ‖x-y‖^3)
  have he (x : R2) : h x = ‖x‖^2/(2*R) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two,Real.norm_eq_abs,h,ellipsoidProfile,add_div]
  have heq (x : R2) : (∫⁻ y, Chords.kernel a R x y) =
      D.indicator (fun x => ∫⁻ y in D, F x y) x := by
    have hi (v : R2) : ‖v‖^2 < a^2 ↔ v ∈ D := by
      simp only [D,Metric.mem_ball,dist_zero_right]
      constructor <;> intro h <;> nlinarith [norm_nonneg v]
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem (show y ∈ Metric.ball (0:R2) a from hy)]
        simp [Chords.kernel,hi,hx,hy,F,he,sub_div]
      · rw [Set.indicator_of_notMem (show y ∉ Metric.ball (0:R2) a from hy)]
        simp [Chords.kernel,hi,hx,hy]
    · simp [Chords.kernel,hi,hx]
  have htotal := Chords.total ha R
  simp_rw [heq] at htotal
  rw [lintegral_indicator measurableSet_ball] at htotal
  exact htotal

theorem disk_solution {E a : ℝ} (D : RieszHalfSpace) (hE : 0 < E) (ha : 0 < a) (R : ℝ) :
    let Ω := Metric.ball (0:R2) a
    let h := ellipsoidProfile R R
    K_varENN E Ω = ENNReal.ofReal (2*E*a) ∧
    unrestrictedEnergy E Ω h = ENNReal.ofReal (4*E*a^5/(45*R^2)) ∧
    ∀ d, IsLeast (traceValues E Ω h d) (4*E*a^5/(45*R^2)+E*a*(d-a^2/(3*R))^2) := by
  intro Ω h
  obtain ⟨_,hk,hu,hd⟩ := Galin.patch_solution D hE ha zero_lt_one le_rfl R R
  have hmeas : volume.restrict (closedEllipse a (1*a)) = volume.restrict Ω := by
    rw [Galin.same_trace ha (by positivity),disk_eq ha]
  have he : Real.pi*E*a/ellipticK (1-1^2) = 2*E*a := by
    rw [one_pow,sub_self,ellipticK_zero]
    field_simp
  have hval : sSup (galinValues E R R a 1) = 4*E*a^5/(45*R^2) := by
    rw [(galin_maximum hE ha zero_lt_one le_rfl R R).csSup_eq]
    simp only [one_pow,sub_self,one_mul,ellipQuadForm,M0_closed,M1_closed,M2_closed,
      ellipticK_zero,ite_true,mul_zero,zero_mul,sub_zero,add_zero,zero_pow (by decide : 2 ≠ 0)]
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    field_simp
    ring
  have hmean : a^2/6*(R⁻¹+1^2*R⁻¹) = a^2/(3*R) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold K_varENN at hk
  unfold unrestrictedEnergy at hu
  unfold traceValues at hd
  rw [hmeas,he] at hk
  rw [hmeas,hval] at hu
  simp_rw [hmeas,he,hval,hmean,show 2*E*a/2=E*a by ring] at hd
  exact ⟨hk,hu,hd⟩

/-- The intrinsic energy on a disk is obtained by integrating the original
two-point kernel. It is half of the finite-field minimum with almost
everywhere trace on the disk, given the whole-plane Riesz representation. -/
theorem thm_4a_disk {a E R : ℝ} (ha : 0 < a) (hE : 0 < E) (hR : 0 < R) :
    let Ω := Metric.ball (0:R2) a
    let h := ellipsoidProfile R R
    U_gagENN E Ω h = ENNReal.ofReal (2*E*a^5/(45*R^2)) ∧
    (RieszHalfSpace → U_gagENN E Ω h / unrestrictedEnergy E Ω h = 1/2) := by
  intro Ω h
  have hu : U_gagENN E Ω h = ENNReal.ofReal (2*E*a^5/(45*R^2)) := by
    unfold Ω h U_gagENN
    rw [sphere_seminorm ha,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  refine ⟨hu,fun D => ?_⟩
  have hden : 0 < 4*E*a^5/(45*R^2) := by positivity
  rw [hu,(disk_solution D hE ha R).2.1,← ENNReal.ofReal_div_of_pos hden,
    show 2*E*a^5/(45*R^2)/(4*E*a^5/(45*R^2)) = (1/2:ℝ) by field_simp; norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end AdhesionContactLaw.Paper
