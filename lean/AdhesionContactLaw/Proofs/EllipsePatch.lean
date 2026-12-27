-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.TraceMinimum
public import AdhesionContactLaw.Proofs.EllipseMeasure

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

/-- The zero-load and prescribed-displacement problems on the closed ellipse.
The only analytic input is the inverse half-Laplacian on the whole plane. -/
theorem patch_solution {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) (r1 r2 : ℝ) :
    let Ω := closedEllipse a (g*a)
    let h := ellipsoidProfile r1 r2
    let K := Real.pi*E*a/ellipticK (1-g^2)
    let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    let U := sSup (galinValues E r1 r2 a g)
    volume.real Ω = Real.pi*g*a^2 ∧ K_varENN E Ω = ENNReal.ofReal K ∧
    unrestrictedEnergy E Ω h = ENNReal.ofReal U ∧
    ∀ d : ℝ, IsLeast (traceValues E Ω h d) (U+K/2*(d-d₀)^2) := by
  intro Ω h K d₀ U
  have hsame := same_trace ha (mul_pos hg ha)
  obtain ⟨v,hv,htv,hK,hm⟩ := flat_solution D hE ha hg hg1
  obtain ⟨u,hu,htu,hmin,hgreat,horth⟩ := unrestricted_galin (r1 := r1) (r2 := r2) D hE ha hg hg1
  have hU : U = U_el E u := hgreat.csSup_eq
  refine ⟨?_,?_,?_,fun d => ?_⟩
  · rw [measureReal_def,closed_area ha (mul_pos hg ha),ENNReal.toReal_ofReal (by positivity)]
    ring
  · unfold K_varENN Ω
    rw [hsame]
    exact flat_stiffness D hE ha hg hg1
  · unfold unrestrictedEnergy Ω
    rw [hsame,hU]
    exact hmin.symm.trans (ENNReal.ofReal_toReal (finite_elastic hu E)).symm
  · unfold traceValues Ω
    rw [hsame,hU]
    have hleast := trace_minimum hE hu hv htu htv hmin (horth v hv htv) hm d
    rw [hK] at hleast
    exact hleast

theorem patch_force {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) (w r1 r2 d : ℝ) :
    let K := Real.pi*E*a/ellipticK (1-g^2)
    let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    HasDerivAt (patchPotential E w (closedEllipse a (g*a)) (ellipsoidProfile r1 r2))
      (-(K*(d₀-d))) d := by
  intro K d₀
  let U := sSup (galinValues E r1 r2 a g)
  have he := (patch_solution D hE ha hg hg1 r1 r2).2.2.2
  have H := ((((hasDerivAt_id' d).sub_const d₀).pow 2).const_mul (K/2)).const_add U
  have hder := H.sub_const (w * volume.real (closedEllipse a (g*a)))
  convert hder using 1
  · funext t
    unfold patchPotential
    rw [(he t).csInf_eq]
    rfl
  · ring

/-- Equality of the two potentials for every positive scale, sufficient
for derivatives and local minima at any positive scale. -/
theorem patch_scale {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) (w r1 r2 d : ℝ)
    {lam : ℝ} (hl : 0 < lam) :
    patchPotential E w (closedEllipse (lam*a) (g*(lam*a))) (ellipsoidProfile r1 r2) d =
      ellipsePotential E w r1 r2 a g d lam := by
  obtain ⟨hA,_,_,hmin⟩ := patch_solution D hE (mul_pos hl ha) hg hg1 r1 r2
  rw [patchPotential,(hmin d).csInf_eq,hA]
  unfold ellipsePotential
  dsimp only
  ring

end AdhesionContactLaw.Galin
