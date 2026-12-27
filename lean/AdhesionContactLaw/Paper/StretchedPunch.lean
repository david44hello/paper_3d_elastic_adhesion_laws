-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.Anisotropic
public import AdhesionContactLaw.Proofs.EllipseMeasure
public import AdhesionContactLaw.Proofs.SlabExample
@[expose] public section
open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper.Stretch
open Galin

/-- Determinant-one stretch. The pullback in the plane is its inverse. -/
noncomputable def A (s : ℝ) (x : R2) : R2 := WithLp.toLp 2 ![s*x 0, x 1/s]
noncomputable def pull (s : ℝ) := coords s s⁻¹
noncomputable def n (θ : ℝ) : R2 := WithLp.toLp 2 ![Real.cos θ,Real.sin θ]
noncomputable def γ (s : ℝ) (q : R2) : ℝ := if q = 0 then 2 else 2*‖q‖/‖A s q‖
noncomputable def ρ (s θ : ℝ) := 2/‖A s (n θ)‖
noncomputable def unitLoad (s : ℝ) := load s s⁻¹ (1/Real.pi) 0 0

theorem n_unit (θ : ℝ) : ‖n θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [n,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]

theorem A_smul (s r : ℝ) (x : R2) : A s (r • x) = r • A s x := by
  ext i
  fin_cases i <;> simp [A] <;> ring

theorem pull_sub (s : ℝ) (x y : R2) : pull s (x-y) = pull s x - pull s y := by
  ext i
  fin_cases i <;> simp [pull,coords] <;> ring

theorem A_pull {s : ℝ} (hs : 0 < s) (x : R2) : A s (pull s x) = x := by
  ext i
  fin_cases i <;> simp [A,pull,coords,hs.ne']
  field_simp

theorem pull_A {s : ℝ} (hs : 0 < s) (x : R2) : pull s (A s x) = x := by
  ext i
  fin_cases i <;> simp [A,pull,coords,hs.ne']

theorem A_ne {s : ℝ} (hs : 0 < s) {q : R2} (hq : q ≠ 0) : A s q ≠ 0 := by
  intro h
  have he := pull_A hs q
  rw [h] at he
  exact hq (he.symm.trans (by ext i; fin_cases i <;> simp [pull,coords]))

theorem angular {s : ℝ} (hs : 0 < s) :
    Continuous (ρ s) ∧ Function.Periodic (ρ s) Real.pi ∧ (∀ θ, 0 < ρ s θ) := by
  have hn (θ : ℝ) : 0 < ‖A s (n θ)‖ :=
    norm_pos_iff.mpr (A_ne hs (norm_ne_zero_iff.mp (by simp [n_unit])))
  refine ⟨continuous_const.div ?_ (fun θ => (hn θ).ne'),?_,fun θ => div_pos two_pos (hn θ)⟩
  · unfold A n
    fun_prop
  · intro θ
    have he : n (θ+Real.pi) = (-1:ℝ) • n θ := by
      ext i
      fin_cases i <;> simp [n]
    simp only [ρ,he,A_smul,norm_smul,norm_neg,norm_one,one_mul]

theorem polar {q : R2} (hq : q ≠ 0) : ‖q‖ • n (planeAngle q) = q := by
  let z : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro he
    apply hq
    ext i
    fin_cases i
    · simpa [z] using congrArg Complex.re he
    · simpa [z] using congrArg Complex.im he
  have he : ‖z‖ • n (planeAngle q) = q := by
    change ‖z‖ • n z.arg = q
    ext i
    fin_cases i
    · simp [n,Complex.cos_arg hz,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz),
        show z.re = q 0 by simp [z]]
    · simp [n,Complex.sin_arg,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz),
        show z.im = q 1 by simp [z]]
  have heq : ‖q‖ = ‖z‖ := by
    simpa only [norm_smul,n_unit,mul_one,norm_norm] using (congrArg norm he).symm
  rw [heq,he]

theorem γ_meas (s : ℝ) : Measurable (γ s) := by
  unfold γ
  apply Measurable.ite (measurableSet_singleton (0:R2)) measurable_const
  unfold A
  fun_prop

theorem γ_angle (s : ℝ) (q : R2) (hq : q ≠ 0) :
    γ s q = ρ s (planeAngle q) := by
  have h := congrArg (A s) (polar hq)
  rw [A_smul] at h
  rw [γ,if_neg hq,ρ,← h,norm_smul,norm_norm]
  have hq' := norm_pos_iff.mpr hq
  field_simp

theorem γ_lower {s : ℝ} (hs : 1 ≤ s) (q : R2) : 2/s ≤ γ s q := by
  have hp := lt_of_lt_of_le zero_lt_one hs
  by_cases hq : q = 0
  · rw [γ,if_pos hq]
    exact div_le_self (by norm_num) hs
  have hn := norm_pos_iff.mpr (A_ne hp hq)
  have hle : ‖A s q‖ ≤ s*‖q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow s,
      EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [A,Fin.sum_univ_two,Real.norm_eq_abs,div_pow]
    have hh : q 1 ^ 2 / s ^ 2 ≤ s ^ 2 * q 1 ^ 2 :=
      (div_le_self (sq_nonneg _) (one_le_pow₀ hs)).trans
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs))
    linarith
  rw [γ,if_neg hq,div_le_div_iff₀ hp hn]
  linarith

theorem green_rotation (s : ℝ) {x : R2} (hx : x ≠ 0) :
    ρ s (planeAngle x + Real.pi / 2) / (2*Real.pi*‖x‖) =
      1 / (Real.pi * ‖pull s x‖) := by
  have he : ‖pull s x‖ = ‖x‖ * ‖A s (n (planeAngle x+Real.pi/2))‖ := by
    have h : pull s x = ‖x‖ • pull s (n (planeAngle x)) := by
      conv_lhs => rw [← polar hx]
      ext i
      fin_cases i <;> simp [pull,coords] <;> ring
    rw [h,norm_smul,norm_norm]
    congr 1
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp [A,n,pull,coords,Fin.sum_univ_two,Real.norm_eq_abs,Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two,mul_comm]
    simp [add_comm]
  rw [he,ρ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem kernel (s : ℝ) {x : R2} (hx : x ∈ openEllipse s s⁻¹) (hs : 0 < s) :
    (∫ y, unitLoad s y * (1/(Real.pi * ‖pull s (x-y)‖))) = 1 := by
  let f := fun y => load 1 (1*1) (1/Real.pi) 0 0 y / ‖pull s x - y‖
  have he (y : R2) :
      unitLoad s y * (1/(Real.pi * ‖pull s (x-y)‖)) = (1/Real.pi) * f (coords s s⁻¹ y) := by
    rw [pull_sub]
    simp [f,unitLoad,load,pull,coords,hs.ne']
    <;> ring
  simp_rw [he]
  rw [integral_const_mul]
  have hch := integral_comp_diag_div_R2 hs (inv_pos.mpr hs) f
  rw [mul_inv_cancel₀ hs.ne',one_smul] at hch
  change (1/Real.pi)*(∫ y : R2, f (WithLp.toLp 2 ![y 0/s,y 1/s⁻¹])) = _
  rw [hch]
  have h : (pull s x 0/1)^2 + (pull s x 1/(1*1))^2 < 1 := by
    simpa [pull,coords,openEllipse] using hx
  unfold f
  rw [evaluate zero_lt_one zero_lt_one le_rfl _ _ _ _ h]
  simp only [tracePoly,mul_zero,zero_mul,add_zero,one_pow,sub_self,M0_closed,ellipticK_zero]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem load_nonneg (s : ℝ) (hs : 0 < s) (x : R2) : 0 ≤ unitLoad s x := by
  unfold unitLoad load disk
  simp only [mul_zero,zero_mul,add_zero]
  split <;> positivity

theorem load_trace {s : ℝ} (hs : 0 < s) {g : R2 → ℝ}
    (ht : ∀ᵐ x ∂volume.restrict (openEllipse s s⁻¹), g x = 1) :
    (∫ x, unitLoad s x * g x) = 2 := by
  have hl : (∫ x, unitLoad s x) = 2 := by
    rw [unitLoad,flat_load hs (inv_pos.mpr hs)]
    field_simp [Real.pi_ne_zero]
  rw [← hl]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' (ellipse_meas _ _)).mp ht] with x hx
  by_cases h : x ∈ openEllipse s s⁻¹
  · rw [hx h,mul_one]
  · change ¬ ((x 0/s)^2 + (x 1/s⁻¹)^2 < 1) at h
    simp only [unitLoad,load,disk,if_neg h,mul_zero,zero_mul]

/-- The pressure for unit displacement is the pullback of the circular
one. Its work is fixed by the trace, so it realizes the true infimum. -/
theorem solution (FS : FourierScaling2D) (P : AbelConvolution FS) {s : ℝ} (hs : 1 ≤ s) :
    let Ω := openEllipse s s⁻¹
    K_anisoENN FS (γ s) Ω = ENNReal.ofReal 2 ∧
    ∃ v : R2 → ℝ, FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      U_el_aniso (γ s) (FS.F v) = 1 ∧
      ∀ u, FiniteField u → B_el_aniso (γ s) (FS.F u) (FS.F v) = ∫ x, unitLoad s x * u x := by
  intro Ω
  have sp := lt_of_lt_of_le zero_lt_one hs
  have hmin : 0 < 2/s := by positivity
  have hpos : ∀ q, 0 < γ s q := fun q => hmin.trans_le (γ_lower hs q)
  obtain ⟨hc,hper,hp⟩ := angular sp
  let K := fun x => ρ s (planeAngle x + Real.pi / 2) / (2*Real.pi*‖x‖)
  obtain ⟨v,hv,hweak,hpot⟩ := P (ρ s) (γ s) K hc hper hp (γ_meas s) (γ_angle s)
    (fun x hx => aniso_green_abel_limit hc hper (norm_pos_iff.mpr hx) (planeAngle x))
    (unitLoad s) (load_meas _ _ _ _ _) (load_four_thirds sp (inv_pos.mpr sp) _ _ _) (load_nonneg s sp)
  have ht : ∀ᵐ x ∂volume.restrict Ω, v x = 1 := by
    filter_upwards [ae_restrict_mem (ellipse_meas _ _),ae_restrict_of_ae hpot] with x hx he
    rw [he.2,← kernel s hx sp]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y : R2 ∂volume, y ≠ x from by simp [ae_iff]] with y hy
    rw [show K (x-y) = _ from green_rotation s (sub_ne_zero.mpr hy.symm)]
  have hU : U_el_aniso (γ s) (FS.F v) = 1 := by
    have hB := hweak v hv
    rw [B_el_aniso_self,load_trace sp ht] at hB
    linarith
  refine ⟨?_,v,hv,ht,hU,hweak⟩
  have hint := integrable_aniso_of_finiteField FS hmin (γ_meas s) (γ_lower hs) hv
  unfold K_anisoENN
  have hlo : ∀ u, FiniteField u → (∀ᵐ x ∂volume.restrict Ω, u x = 1) →
      U_el_aniso (γ s) (FS.F v) ≤ U_el_aniso (γ s) (FS.F u) := by
    intro u hu hut
    have h := B_el_aniso_cauchy_schwarz FS hpos hu hv
      (integrable_aniso_of_finiteField FS hmin (γ_meas s) (γ_lower hs) hu) hint
      (integrable_aniso_cross_of_finiteField FS hmin (γ_meas s) (γ_lower hs) hu hv)
    rw [hweak u hu,load_trace sp hut,hU] at h
    linarith
  have he : ENNReal.ofReal 2 = 2 * ENNReal.ofReal (U_el_aniso (γ s) (FS.F v)) := by
    rw [hU]; norm_num
  rw [he]
  congr 1
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le ht (iInf_le _ hint)))
  · exact le_iInf fun u => le_iInf fun hu => le_iInf fun hut => le_iInf fun _ =>
      ENNReal.ofReal_le_ofReal (hlo u hu hut)

theorem pull_smul (s r : ℝ) (x : R2) : pull s (r • x) = r • pull s x := by
  ext i
  fin_cases i <;> simp [pull,coords] <;> ring

theorem pull_symm (s : ℝ) (x y : R2) : inner ℝ (pull s x) y = inner ℝ x (pull s y) := by
  simp [PiLp.inner_apply,pull,coords,Fin.sum_univ_two]
  <;> ring

/-- A boundary point and its outer unit normal, with the normal
multiplier c. The supporting half-plane is verified below. -/
def Edge (s : ℝ) (x N : R2) (c : ℝ) : Prop :=
  ‖pull s x‖ = 1 ∧ ‖N‖ = 1 ∧ 0 < c ∧ pull s (pull s x) = c • N

theorem normal_exists {s : ℝ} (hs : 0 < s) {x : R2} (hx : ‖pull s x‖ = 1) :
    ∃ N c, Edge s x N c := by
  let z := pull s (pull s x)
  have hp : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he := A_pull hs (pull s x)
    change A s z = _ at he
    rw [h,show A s 0 = 0 by ext i; fin_cases i <;> simp [A]] at he
    rw [← he,norm_zero] at hx
    exact zero_ne_one hx
  refine ⟨‖z‖⁻¹ • z,‖z‖,hx,?_,hp,(smul_inv_smul₀ hp.ne' z).symm⟩
  simp [norm_smul,hp.ne']

theorem edge_support {s c : ℝ} {x N : R2} (h : Edge s x N c) :
    ∀ y ∈ openEllipse s s⁻¹, inner ℝ N (y-x) < 0 := by
  intro y hy
  have hyn : ‖pull s y‖ < 1 := by
    have hs : ‖pull s y‖^2 < 1 := by rw [pull,coords_sq]; exact hy
    nlinarith [norm_nonneg (pull s y)]
  rw [← mul_lt_mul_iff_right₀ h.2.2.1,mul_zero,← real_inner_smul_left,← h.2.2.2,
    pull_symm,pull_sub,inner_sub_right,real_inner_self_eq_norm_sq,h.1]
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (pull s x) (pull s y))
  rw [h.1] at hb
  linarith

theorem edge_compliance {s c : ℝ} {x N : R2} (hs : 0 < s) (h : Edge s x N c) :
    γ s N = 2 * c := by
  have h0 := norm_ne_zero_iff.mp (h.2.1.trans_ne one_ne_zero)
  have hn := congrArg (A s) h.2.2.2
  rw [A_pull hs,A_smul] at hn
  have he := h.1
  rw [hn,norm_smul,Real.norm_of_nonneg h.2.2.1.le] at he
  rw [γ,if_neg h0,h.2.1,mul_one]
  exact (div_eq_iff (norm_ne_zero_iff.mpr (A_ne hs h0))).mpr (by rw [mul_assoc,he,mul_one])

theorem radial_drop {s c : ℝ} {x N : R2} (h : Edge s x N c) (δ : ℝ) :
    1 - ‖pull s (x - δ • N)‖^2 = δ * (2*c - δ * ‖pull s N‖^2) := by
  have hn : inner ℝ (pull s x) (pull s N) = c := by
    rw [← pull_symm,h.2.2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,h.2.1]
    ring
  rw [pull_sub,pull_smul,norm_sub_sq_real,real_inner_smul_right,hn,h.1,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- The edge limit uses the actual inward normal, in physical distance.
The directional compliance cancels its geometric factor exactly. -/
theorem uniform_release {s c w : ℝ} {x N : R2} (hs : 0 < s) (hw : 0 < w)
    (h : Edge s x N c) :
    let d := √(2 * Real.pi * w)
    let I := √(2 * Real.pi) * d * (1/Real.pi) / √(2*c)
    Tendsto (fun δ : ℝ => √(2 * Real.pi * δ) * (d * unitLoad s (x - δ • N)))
      (𝓝[>] 0) (𝓝 I) ∧ γ s N / 4 * I^2 = w := by
  intro d I
  have hc := h.2.2.1
  constructor
  · let D := fun δ : ℝ => 2*c - δ * ‖pull s N‖^2
    have hD : Continuous D := by unfold D; fun_prop
    have hD0 : D 0 = 2*c := by simp [D]
    have hpos : 0 < D 0 := by rw [hD0]; positivity
    have ht : Tendsto D (𝓝[>] 0) (𝓝 (2*c)) := hD0 ▸ hD.continuousWithinAt
    have hlim := (tendsto_const_nhds (x := √(2*Real.pi)*d*(1/Real.pi))).div
      (Real.continuous_sqrt.continuousAt.tendsto.comp ht) (by positivity)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds (by positivity : 0 < 2*c))]
      with δ hδ hDδ
    have hδ' : 0 < δ := hδ
    have he := radial_drop h δ
    change 1 - ‖pull s (x - δ • N)‖^2 = δ * D δ at he
    rw [pull,coords_sq] at he
    have hlt : ((x - δ • N) 0 / s)^2 + ((x - δ • N) 1 / s⁻¹)^2 < 1 := by
      linarith [mul_pos hδ' (show 0 < D δ from hDδ)]
    simp only [unitLoad,load,disk,if_pos hlt,mul_inv_cancel₀ hs.ne',one_div,
      inv_one,one_mul,zero_mul,mul_zero,add_zero,Function.comp_apply]
    simp only [Pi.div_apply,Function.comp_apply]
    rw [he,Real.sqrt_mul hδ'.le,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
    field_simp
  · unfold I d
    rw [edge_compliance hs h,div_pow,mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring

theorem ellipse_ceiling (FS : FourierScaling2D) (P : AbelConvolution FS)
    {s w : ℝ} (hs : 1 < s) (hw : 0 < w) :
    let Ω := openEllipse s s⁻¹
    let d := √(2*Real.pi*w)
    let force := ∫ x, d * unitLoad s x
    K_anisoENN FS (γ s) Ω = ENNReal.ofReal 2 ∧
    volume.real Ω = Real.pi ∧
    force = F_EB w (K_anisoENN FS (γ s) Ω).toReal (volume.real Ω) ∧
    ∀ x : R2, ‖pull s x‖ = 1 → ∃ N c, Edge s x N c ∧
      (∀ y ∈ Ω, inner ℝ N (y-x) < 0) ∧
      ∃ I, Tendsto (fun δ : ℝ => √(2 * Real.pi * δ) * (d * unitLoad s (x - δ • N)))
        (𝓝[>] 0) (𝓝 I) ∧ γ s N / 4 * I^2 = w := by
  intro Ω d force
  have sp := zero_lt_one.trans hs
  have hk := (solution FS P hs.le).1
  have harea : volume.real Ω = Real.pi := by
    unfold Ω
    rw [measureReal_def,open_area sp (inv_pos.mpr sp),mul_assoc,mul_inv_cancel₀ sp.ne',mul_one,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  refine ⟨hk,harea,?_,fun x hx => ?_⟩
  · change (∫ x, d * unitLoad s x) = _
    unfold Ω at *
    rw [integral_const_mul,unitLoad,flat_load sp (inv_pos.mpr sp),hk,harea,
      ENNReal.toReal_ofReal (by norm_num)]
    unfold F_EB d
    rw [show 2*Real.pi*(1/Real.pi) = 2 by field_simp]
    rw [show 4*w*2*Real.pi = 2*Real.pi*w*2^2 by ring,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*w),
      Real.sqrt_sq (by norm_num)]
  · obtain ⟨N,c,he⟩ := normal_exists sp hx
    exact ⟨N,c,he,edge_support he,_,uniform_release sp hw he⟩

end AdhesionContactLaw.Paper.Stretch
