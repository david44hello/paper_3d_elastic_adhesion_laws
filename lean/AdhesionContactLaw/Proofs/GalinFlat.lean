-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinMinimum

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

theorem flat_load {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l : ℝ) :
    (∫ x, load a b l 0 0 x) = 2*Real.pi*l := by
  have he (x : R2) : load a b l 0 0 x = (l/(a*b))*baseDensity (‖coords a b x‖^2) := by
    rw [coords_sq,load,disk,baseDensity]
    split <;> ring
  have hbase (s : ℝ) : 0 ≤ baseDensity s := by
    unfold baseDensity
    split <;> positivity
  have h := base_moment (p := 1) (by norm_num) (by norm_num)
  simp_rw [Real.rpow_one, Real.norm_of_nonneg (hbase _)] at h
  have hi := integral_comp_diag_div_R2 ha hb (fun X : R2 => baseDensity (‖X‖^2))
  rw [integral_radial_sq_R2 baseDensity, h, smul_eq_mul] at hi
  simp_rw [he]
  rw [integral_const_mul]
  unfold coords
  rw [hi]
  field_simp
  ring

/-- Unit displacement on the ellipse. Against any finite-energy field,
the elastic pairing depends only on its trace on the contact patch. -/
theorem flat_solution {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    let Ω := openEllipse a (g*a)
    let K := Real.pi*E*a/ellipticK (1-g^2)
    ∃ v : R2 → ℝ, FiniteField v ∧
      (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧ B_el E v v = K ∧
      (∀ f h : R2 → ℝ, FiniteField f → FiniteField h → f ≤ᵐ[volume.restrict Ω] h →
        B_el E v f ≤ B_el E v h) := by
  intro Ω K
  have hK := ellipticK_pos (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith)
  let l := E*a/(2*ellipticK (1-g^2))
  have hl : 0 < l := by unfold l; positivity
  have hp := load_four_thirds ha (mul_pos hg ha) l 0 0
  obtain ⟨v,hv,hpot,hweak⟩ := D E hE _ (load_meas a (g*a) l 0 0) hp
  have ht : ∀ᵐ x ∂volume.restrict Ω, v x = 1 := by
    filter_upwards [ae_restrict_mem (ellipse_meas a (g*a)),ae_restrict_of_ae hpot] with x hx he
    rw [he, evaluate ha hg hg1 l 0 0 x hx]
    simp only [tracePoly, mul_zero, add_zero, M0_closed, l]
    field_simp
  refine ⟨v,hv,ht,?_,?_⟩
  · rw [hweak v hv]
    have he : K = 2*Real.pi*l := by unfold K l; ring
    rw [he, ← flat_load ha (mul_pos hg ha)]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (ellipse_meas a (g*a))).mp ht] with x hx
    by_cases h : x ∈ openEllipse a (g*a)
    · rw [hx h, mul_one]
    · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at h
      simp [load,disk,h]
  · intro f h hf hh hfh
    have : ENNReal.HolderTriple (4/3) 4 1 := by
      apply ENNReal.HolderConjugate.of_toReal
      constructor <;> norm_num
    rw [hweak f hf,hweak h hh]
    refine integral_mono_ae (hp.integrable_mul hf.2.1) (hp.integrable_mul hh.2.1) ?_
    filter_upwards [(ae_restrict_iff' (ellipse_meas a (g*a))).mp hfh] with x hx
    by_cases hmem : x ∈ openEllipse a (g*a)
    · apply mul_le_mul_of_nonneg_left (hx hmem)
      unfold load disk
      simp only [mul_zero, zero_mul, add_zero]
      split <;> positivity
    · change ¬ ((x 0/a)^2 + (x 1/(g*a))^2 < 1) at hmem
      simp [load,disk,hmem]

/-- Flat-punch stiffness as the actual L⁴ obstacle infimum. -/
theorem flat_stiffness {E a g : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (ha : 0 < a) (hg : 0 < g) (hg1 : g ≤ 1) :
    K_varENN E (openEllipse a (g*a)) = ENNReal.ofReal (Real.pi*E*a/ellipticK (1-g^2)) := by
  obtain ⟨v,hv,ht,hK,hm⟩ := flat_solution D hE ha hg hg1
  rw [← hK,B_self hE hv,ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 2 = 2 by norm_num,show U_el E v = (U_elENN E v).toReal by rfl,
    ENNReal.ofReal_toReal (finite_elastic hv E),K_varENN]
  congr 1
  refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv.1 (iInf_le_of_le hv.2.1
    (iInf_le _ (ht.mono fun _ hx => hx.ge))))) ?_
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hl => le_iInf fun hge => ?_
  by_cases htop : gagliardoEnergyENN univ f = ⊤
  · conv_rhs => rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hfin : FiniteField f := ⟨hf, hl, lt_top_iff_ne_top.mpr htop⟩
  apply energy_ge_of_pairing hE hv hfin
  apply hm v f hv hfin
  filter_upwards [ht,hge] with x hx hh
  exact hx.le.trans hh

end AdhesionContactLaw.Galin
