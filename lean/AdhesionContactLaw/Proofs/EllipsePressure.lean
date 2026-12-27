-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.EllipsePatch
public import AdhesionContactLaw.Proofs.EllipseModels

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

theorem load_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l c d : ℝ) :
    Integrable (load a b l c d) volume :=
  memLp_one_iff_integrable.mp (load_memLp ha hb l c d (by norm_num) (by norm_num))

theorem load_mass {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (l c d : ℝ) :
    (∫ x, load a (g*a) l c d x) = 2*Real.pi*l := by
  have he (x : R2) : load a (g*a) l c d x =
      load a (g*a) l 0 0 x + load a (g*a) 0 c d x := by
    unfold load disk
    split <;> ring
  simp_rw [he]
  rw [integral_add (load_integrable ha (mul_pos hg ha) l 0 0)
    (load_integrable ha (mul_pos hg ha) 0 c d),flat_load ha (mul_pos hg ha),load_zero,
    galin_zero_load ha hg,add_zero]

/-- The mean is taken against the actual unit-punch pressure. The
orthogonality of the zero-load field gives both principal moments. -/
theorem height_mean {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) (r1 r2 : ℝ) :
    let K := Real.pi*E*a/ellipticK (1-g^2)
    let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    let p := unitPressure E a g
    (∫ x, p x) = K ∧ (∫ x, p x * ellipsoidProfile r1 r2 x) / K = d₀ := by
  intro K d₀ p
  have hK := ellipticK_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith)
  have hKp : 0 < K := by unfold K; positivity
  let l := E*a/(2*ellipticK (1-g^2))
  have hp := load_four_thirds ha (mul_pos hg ha) l 0 0
  have hm : (∫ x, p x) = K := by
    unfold p unitPressure K
    rw [flat_load ha (mul_pos hg ha)]
    ring
  obtain ⟨v,hv,hpot,hweak⟩ := D E hE _ (load_meas a (g*a) l 0 0) hp
  have ht : ∀ᵐ x ∂volume.restrict (openEllipse a (g*a)), v x = 1 := by
    filter_upwards [ae_restrict_mem (ellipse_meas a (g*a)),ae_restrict_of_ae hpot] with x hx he
    rw [he, evaluate ha hg hg1 l 0 0 x hx]
    simp only [tracePoly, mul_zero, add_zero, M0_closed, l]
    field_simp
  obtain ⟨u,hu,htu,_,_,horth⟩ := unrestricted_galin (r1 := r1) (r2 := r2) D hE ha hg hg1
  have hz : (∫ x, p x * u x) = 0 :=
    (hweak u hu).symm.trans ((pairing_comm E v u).trans (horth v hv ht))
  have he (x : R2) (hx : x ∈ openEllipse a (g*a) → u x = d₀-ellipsoidProfile r1 r2 x) :
      p x * ellipsoidProfile r1 r2 x = d₀*p x - p x * u x := by
    by_cases h : x ∈ openEllipse a (g*a)
    · rw [hx h]
      ring
    · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at h
      simp [p,unitPressure,load,disk,h]
  have : ENNReal.HolderTriple (4/3) 4 1 := by
    apply ENNReal.HolderConjugate.of_toReal
    constructor <;> norm_num
  refine ⟨hm,(div_eq_iff hKp.ne').mpr ?_⟩
  calc
    _ = ∫ x, d₀*p x - p x * u x := integral_congr_ae
      (((ae_restrict_iff' (ellipse_meas a (g*a))).mp htu).mono he)
    _ = d₀*K := by
      have hi : Integrable (fun x => d₀*p x) volume :=
        (load_integrable ha (mul_pos hg ha) l 0 0).const_mul d₀
      have hj : Integrable (fun x => p x * u x) volume := hp.integrable_mul hu.2.1
      rw [integral_sub hi hj,integral_const_mul,hm,hz,sub_zero]

theorem optimal_trace {E a g r1 r2 : ℝ} (hE : 0 < E)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) {c : ℝ × ℝ}
    (hopt : galinValue E r1 r2 a g c = sSup (galinValues E r1 r2 a g)) (d : ℝ)
    (x : R2) (hx : x ∈ openEllipse a (g*a)) :
    let K := Real.pi*E*a/ellipticK (1-g^2)
    let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
    let F := K*(d₀-d)
    (1/(Real.pi*E)) * (∫ y, load a (g*a) (-F/(2*Real.pi)) c.1 c.2 y / ‖x-y‖) =
      d-ellipsoidProfile r1 r2 x := by
  intro K d₀ F
  have hK := ellipticK_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith)
  obtain ⟨_,h₁,h₂⟩ := galin_first_variations hE ha hg hg1 hopt
  have h₃ : M0_closed (1-g^2)*c.1 + M1_closed (1-g^2)*c.2 =
      -(4*E*a^3/3)*((1/2)*(r1⁻¹+g^2*r2⁻¹)) := by
    linear_combination (norm := (field_simp; ring)) (5*E*a/Real.pi)*h₁
  have h₄ : M1_closed (1-g^2)*c.1 + M2_closed (1-g^2)*c.2 =
      -(4*E*a^3/3)*((1/2)*(r1⁻¹-g^2*r2⁻¹)) := by
    linear_combination (norm := (field_simp; ring)) (5*E*a/Real.pi)*h₂
  rw [evaluate ha hg hg1 _ _ _ x hx]
  unfold tracePoly
  dsimp only
  rw [h₃,h₄]
  unfold F K d₀ M0_closed ellipsoidProfile
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  ring

end AdhesionContactLaw.Galin
