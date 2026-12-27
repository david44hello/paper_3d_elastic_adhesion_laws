-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.PhysicalLayer
@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw.PhysicalLayer
open LayerMode

/-- Kinematic quantities, independent of the constitutive law. -/
noncomputable def twiceSym (G : SlabMatrix) : ℝ :=
  2 * ∑ i, ∑ j, ((G i j + G j i)/2)^2

noncomputable def divSq (G : SlabMatrix) : ℝ := (∑ i, G i i)^2

noncomputable def total (H : ℝ) (G : SlabGradient) (f : SlabMatrix → ℝ) :=
  ∫ x, ∫ z in Ioo (0:ℝ) H, f (G x z)

/-- The scalar longitudinal and normal amplitudes form a Path. The
third component is transverse to the wavevector. -/
structure Phase where
  v : Path
  Y : ℝ → ℝ
  DY : ℝ → ℝ
  hy : ∀ z, HasDerivAt Y (DY z) z
  hdy : Continuous DY

def Boundary (bond : Bool) (sol : Prop) (ξ r : ℝ) (v : Path) : Prop :=
  v.W 0 = r ∧ v.W ξ = 0 ∧ (bond = true → v.X ξ = 0) ∧
    (sol → ∀ z ∈ Icc 0 ξ, v.X z + v.DW z = 0)

def Phase.trace (w : Phase) (bond : Bool) (sol : Prop) (ξ r : ℝ) : Prop :=
  Boundary bond sol ξ r w.v ∧ (bond = true → w.Y ξ = 0)

/-- In the horizontal frame aligned with q the gradient has first
column (X,Y,-W), zero second column, and third column (X',Y',W').
For the two real quadratures the signs are absorbed in X and Y. -/
noncomputable def Phase.matrix (w : Phase) (z : ℝ) : SlabMatrix :=
  ![![w.v.X z,0,w.v.DX z],![w.Y z,0,w.DY z],![-w.v.W z,0,w.v.DW z]]

noncomputable def Phase.sq (w : Phase) (ξ : ℝ) :=
  ∫ z in (0:ℝ)..ξ, twiceSym (w.matrix z)

noncomputable def Phase.dv (w : Phase) (ξ : ℝ) :=
  ∫ z in (0:ℝ)..ξ, divSq (w.matrix z)

noncomputable def freqWeight (q : R2) := (1 / (2*Real.pi)^2) * ‖q‖

noncomputable def longitudinal (v : Path) : Phase :=
  ⟨v,fun _ => 0,fun _ => 0,fun _ => hasDerivAt_const _ _,continuous_const⟩

def ContinuousDepthFamily (w : ℝ → Path) : Prop :=
  ∀ a : Path → (ℝ → ℝ), a = Path.X ∨ a = Path.DX ∨ a = Path.W ∨ a = Path.DW →
    ContinuousOn (fun t : ℝ × ℝ => a (w t.1) t.2) (Ioi 0 ×ˢ univ)

/-- A Sobolev strip class with a flag for zero divergence. Trial only
uses its numerical parameter to test equality with 1. -/
abbrev Strip (bond : Bool) (sol : Bool) := Trial bond (if sol then 1 else 2)

/-- Parseval for the symmetric gradient and divergence on a horizontal
strip, in a frame along q. Analysis includes ordinary one-dimensional
smooth approximation in the trace class, for both real phases. The
inverse transform is used only on purely longitudinal data. Its
integrability condition is on strain, independently of any material.
No modulus, stiffness, variational minimum or stress solution enters. -/
structure StripTransform (FS : FourierScaling2D) : Prop where
  meas : ∀ u, FiniteField u → Measurable (FS.F u)
  analyze : ∀ (bond sol : Bool) (H : ℝ), 0 < H → ∀ u, FiniteField u →
    ∀ F : Strip bond sol H u, ∃ S D : R2 → ℝ,
      Integrable S volume ∧ Integrable D volume ∧
      total H F.G twiceSym = ∫ q, S q ∧ total H F.G divSq = ∫ q, D q ∧
      ∀ᵐ q ∂volume, let ξ := ‖q‖*H
        ∃ v w : ℕ → Phase,
          (∀ j, (v j).trace bond (sol = true) ξ ‖FS.F u q‖ ∧
            (w j).trace bond (sol = true) ξ 0) ∧
          Tendsto (fun j => freqWeight q * ((v j).sq ξ + (w j).sq ξ)) atTop (𝓝 (S q)) ∧
          Tendsto (fun j => freqWeight q * ((v j).dv ξ + (w j).dv ξ)) atTop (𝓝 (D q))
  synthesize : ∀ (bond sol : Bool) (H : ℝ), 0 < H → ∀ u, FiniteField u →
    ∀ w : ℝ → Path, ContinuousDepthFamily w →
      (∀ ξ, 0 < ξ → Boundary bond (sol = true) ξ 1 (w ξ)) →
      let S := fun q : R2 => spectral (FS.F u) q ((longitudinal (w (‖q‖*H))).sq (‖q‖*H))
      let D := fun q : R2 => spectral (FS.F u) q ((longitudinal (w (‖q‖*H))).dv (‖q‖*H))
      (∃ g : R2 → ℝ, Integrable g volume ∧ ∀ᵐ q ∂volume, S q ≤ g q ∧ D q ≤ g q) →
        Integrable S volume ∧ Integrable D volume ∧
        ∃ F : Strip bond sol H u, total H F.G twiceSym = ∫ q, S q ∧ total H F.G divSq = ∫ q, D q

noncomputable def lam (κ : ℝ) := 2*m κ*(1-m κ)/bulk κ
noncomputable def combine (κ s d : ℝ) := m κ*s + lam κ*d

theorem sym_moments {H : ℝ} {G : SlabGradient} (h : SlabMoments H G) :
    SlabL1 H (fun x z => twiceSym (G x z)) ∧ SlabL1 H (fun x z => divSq (G x z)) := by
  constructor
  · apply h twiceSym (by unfold twiceSym; fun_prop)
    intro c M
    simp only [twiceSym,Fin.sum_univ_three]
    ring
  · apply h divSq (by unfold divSq; fun_prop)
    intro c M
    simp only [divSq,Fin.sum_univ_three]
    ring

theorem raw_total {E κ H : ℝ} {G : SlabGradient} (h : SlabMoments H G) :
    raw E κ H G = E/4 * combine κ (total H G twiceSym) (total H G divSq) := by
  obtain ⟨hs,hd⟩ := sym_moments h
  have he (x : R2) :
      (∫ z in Ioo (0:ℝ) H, lame E κ (G x z)) =
        E/4 * (m κ * (∫ z in Ioo (0:ℝ) H, twiceSym (G x z)) +
          lam κ * (∫ z in Ioo (0:ℝ) H, divSq (G x z))) := by
    have hpt (z : ℝ) : lame E κ (G x z) =
        E/4 * (m κ * twiceSym (G x z) + lam κ * divSq (G x z)) := by
      unfold lame twiceSym lam divSq
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_add ((hs.inner x).const_mul _) ((hd.inner x).const_mul _),
      integral_const_mul,integral_const_mul]
  unfold raw total combine
  simp_rw [he]
  rw [integral_const_mul,integral_add (hs.outer.const_mul _) (hd.outer.const_mul _),
    integral_const_mul,integral_const_mul]

theorem matrix_sq (w : Phase) (z : ℝ) :
    twiceSym (w.matrix z) =
      ((w.v.X z - w.v.DW z)^2 + (w.v.DX z - w.v.W z)^2 + w.Y z ^ 2 + w.DY z ^ 2)
       + (w.v.X z + w.v.DW z)^2 ∧
    divSq (w.matrix z) = (w.v.X z + w.v.DW z)^2 := by
  norm_num [twiceSym,divSq,Phase.matrix,Fin.sum_univ_three]
  <;> ring

theorem Phase.cont (w : Phase) :
    Continuous (fun z => twiceSym (w.matrix z)) ∧ Continuous (fun z => divSq (w.matrix z)) := by
  have := w.v.cx
  have := w.v.cw
  have := w.v.hdx
  have := w.v.hdw
  have hc : Continuous w.Y := continuous_iff_continuousAt.mpr fun z => (w.hy z).continuousAt
  have := w.hdy
  simp_rw [fun z => (matrix_sq w z).1,fun z => (matrix_sq w z).2]
  constructor <;> fun_prop

theorem Phase.order (w : Phase) {ξ : ℝ} (hξ : 0 < ξ) :
    0 ≤ w.dv ξ ∧ w.dv ξ ≤ w.sq ξ := by
  constructor
  · apply intervalIntegral.integral_nonneg hξ.le
    intro z _
    exact sq_nonneg _
  · apply intervalIntegral.integral_mono_on hξ.le
      (w.cont.2.intervalIntegrable _ _) (w.cont.1.intervalIntegrable _ _)
    intro z _
    rw [(matrix_sq w z).1,(matrix_sq w z).2]
    exact le_add_of_nonneg_left (by positivity)

theorem phase_action {bond : Bool} {κ ξ r : ℝ} (hξ : 0 < ξ) (w : Phase)
    (hw : Boundary bond (κ = 1) ξ r w.v) :
    combine κ (w.sq ξ) (w.dv ξ) =
      action κ ξ w.v + m κ * ∫ z in (0:ℝ)..ξ, w.Y z ^ 2 + w.DY z ^ 2 := by
  have hy : Continuous w.Y := continuous_iff_continuousAt.mpr fun z => (w.hy z).continuousAt
  have ht : IntervalIntegrable (fun z => w.Y z ^ 2 + w.DY z ^ 2) volume 0 ξ :=
    ((hy.pow 2).add (w.hdy.pow 2)).intervalIntegrable _ _
  have hs := (strain_continuous κ w.v).intervalIntegrable (μ := volume) 0 ξ
  unfold combine Phase.sq Phase.dv action
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul (m κ) (fun z => w.Y z ^ 2 + w.DY z ^ 2),
    ← intervalIntegral.integral_add (w.cont.1.intervalIntegrable _ _ |>.const_mul _)
      (w.cont.2.intervalIntegrable _ _ |>.const_mul _),
    ← intervalIntegral.integral_add hs (ht.const_mul _)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hξ.le]
  intro z hz
  dsimp only
  rw [(matrix_sq w z).1,(matrix_sq w z).2]
  unfold strain density lam
  by_cases hk : κ = 1
  · rw [hw.2.2.2 hk z hz]
    ring
  · have hn : bulk κ ≠ 0 := by unfold bulk; exact div_ne_zero (sub_ne_zero.mpr hk) (by norm_num)
    have hc : m κ + 2*m κ*(1-m κ)/bulk κ = m κ / bulk κ := by
      field_simp
      unfold m bulk
      ring
    linear_combination (w.v.X z+w.v.DW z)^2 * hc

noncomputable def rescalePath (r : ℝ) (v : Path) : Path where
  X z := r * v.X z
  W z := r * v.W z
  DX z := r * v.DX z
  DW z := r * v.DW z
  hx z := (v.hx z).const_mul _
  hw z := (v.hw z).const_mul _
  hdx := continuous_const.mul v.hdx
  hdw := continuous_const.mul v.hdw

theorem rescale_action (κ ξ r : ℝ) (v : Path) :
    action κ ξ (rescalePath r v) = r^2 * action κ ξ v := by
  unfold action
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [strain,rescalePath,density]
  ring

theorem phase_lower {bond : Bool} {κ ξ r : ℝ} (hk : 1 ≤ κ) (hξ : 0 < ξ) (w : Phase)
    (hw : Boundary bond (κ = 1) ξ r w.v) :
    symbol bond κ ξ * r^2 ≤ combine κ (w.sq ξ) (w.dv ξ) := by
  rw [phase_action hξ w hw]
  have hm : 0 ≤ m κ := by unfold m; linarith
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hm
    (intervalIntegral.integral_nonneg hξ.le fun z _ => by positivity))
  by_cases h : r = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact intervalIntegral.integral_nonneg hξ.le fun _ _ => density_nn hk _ _ _
  have hunit : Allowed bond κ ξ (rescalePath r⁻¹ w.v) := by
    simp only [Allowed,rescalePath,hw.1,hw.2.1,inv_mul_cancel₀ h,mul_zero,true_and]
    exact ⟨fun hb => by rw [hw.2.2.1 hb,mul_zero],
      fun hv z hz => by rw [← mul_add,hw.2.2.2 hv z hz,mul_zero]⟩
  have hle := (minimum_mode (bond := bond) hk _ hξ).2
    (show action κ ξ (rescalePath r⁻¹ w.v) ∈ values bond κ ξ from ⟨_,hunit,rfl⟩)
  rw [rescale_action,inv_pow,inv_mul_eq_div] at hle
  exact (le_div_iff₀ (sq_pos_of_ne_zero h)).mp hle

theorem two_phase_lower {bond : Bool} {κ ξ r : ℝ} (hk : 1 ≤ κ) (hξ : 0 < ξ)
    {v w : Phase} (hv : Boundary bond (κ = 1) ξ r v.v)
    (hw : Boundary bond (κ = 1) ξ 0 w.v) :
    symbol bond κ ξ * r^2 ≤ combine κ (v.sq ξ + w.sq ξ) (v.dv ξ + w.dv ξ) := by
  have h1 := phase_lower hk hξ v hv
  have h2 := phase_lower hk hξ w hw
  unfold combine at *
  linarith

theorem coefficient_pos {κ : ℝ} (hk : 1 ≤ κ) : 0 < m κ ∧ 0 < m κ + lam κ := by
  have hm : 0 < m κ := by unfold m; linarith
  refine ⟨hm,?_⟩
  rcases hk.eq_or_lt with h | h
  · subst κ
    norm_num [m,lam,bulk]
  · have hd : 0 < bulk κ := by unfold bulk; linarith
    have he : m κ + lam κ = m κ / bulk κ := by
      unfold lam
      field_simp
      unfold m bulk
      ring
    rw [he]; positivity

theorem control {κ s d : ℝ} (hd : 0 ≤ d) (hl : d ≤ s) :
    min (m κ) (m κ + lam κ) * s ≤ combine κ s d := by
  have h := mul_le_mul_of_nonneg_right (min_le_left (m κ) (m κ + lam κ)) (sub_nonneg.mpr hl)
  have h' := mul_le_mul_of_nonneg_right (min_le_right (m κ) (m κ + lam κ)) hd
  unfold combine
  linarith

noncomputable def flag (κ : ℝ) : Bool := decide (κ = 1)

theorem flag_iff (κ : ℝ) : flag κ = true ↔ κ = 1 := by simp [flag]

def toStrip {bond : Bool} {κ H : ℝ} {u : R2 → ℝ} (F : Trial bond κ H u) :
    Strip bond (flag κ) H u :=
  ⟨F.w,F.G,F.top,F.bottom,F.meas_w,F.meas_G,F.sq_w,F.moments,F.horizontal,F.vertical_int,
    F.vertical,fun h => F.div (by simp [flag] at h; tauto)⟩

def fromStrip {bond : Bool} {κ H : ℝ} {u : R2 → ℝ} (F : Strip bond (flag κ) H u) :
    Trial bond κ H u :=
  ⟨F.w,F.G,F.top,F.bottom,F.meas_w,F.meas_G,F.sq_w,F.moments,F.horizontal,F.vertical_int,
    F.vertical,fun h => F.div (by simp [flag,h])⟩

theorem combination_integral {S D : R2 → ℝ} (hs : Integrable S volume) (hd : Integrable D volume)
    (κ : ℝ) :
    combine κ (∫ q, S q) (∫ q, D q) = ∫ q, combine κ (S q) (D q) := by
  unfold combine
  rw [integral_add (hs.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul]

theorem analyze_trial {FS : FourierScaling2D} (T : StripTransform FS)
    (bond : Bool) {E κ H : ℝ} (hk : 1 ≤ κ) (hH : 0 < H)
    (u : R2 → ℝ) (hu : FiniteField u) (F : Trial bond κ H u) :
    ∃ e : R2 → ℝ, Integrable e volume ∧ raw E κ H F.G = E/4 * ∫ q, e q ∧
      ∀ᵐ q ∂volume, e q ∈ closure {r | ∃ l ∈ values bond κ (‖q‖*H), spectral (FS.F u) q l ≤ r} := by
  obtain ⟨S,D,hs,hd,he₁,he₂,hseq⟩ := T.analyze bond (flag κ) H hH u hu (toStrip F)
  change total H F.G twiceSym = _ at he₁
  change total H F.G divSq = _ at he₂
  refine ⟨fun q => combine κ (S q) (D q),(hs.const_mul _).add (hd.const_mul _),?_,?_⟩
  · rw [raw_total F.moments,he₁,he₂,combination_integral hs hd]
  filter_upwards [hseq,show ∀ᵐ q : R2 ∂volume, q ≠ 0 from by simp [ae_iff]] with q hq hne
  let ξ := ‖q‖*H
  have hξ : 0 < ξ := mul_pos (norm_pos_iff.mpr hne) hH
  obtain ⟨v,w,hvw,hS,hD⟩ := hq
  apply subset_closure
  refine ⟨symbol bond κ ξ,(minimum_mode hk _ hξ).1,?_⟩
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hS.const_mul (m κ)).add (hD.const_mul (lam κ)))
  filter_upwards with j
  have hv := (hvw j).1.1
  have hw := (hvw j).2.1
  rw [flag_iff] at hv hw
  have hlow := mul_le_mul_of_nonneg_left (two_phase_lower hk hξ hv hw)
    (by unfold freqWeight; positivity : 0 ≤ freqWeight q)
  change spectral (FS.F u) q (symbol bond κ ξ) ≤ m κ * (freqWeight q * ((v j).sq ξ + (w j).sq ξ)) +
    lam κ * (freqWeight q * ((v j).dv ξ + (w j).dv ξ))
  unfold spectral
  unfold combine at hlow
  change freqWeight q * symbol bond κ ξ * ‖FS.F u q‖ ^ 2 ≤ _
  linarith

/-- Solve continuously in frequency. The first coefficient is the
reciprocal of the computed stiffness. The first base equation then
fixes the second through a strictly positive denominator. -/
theorem continuous_coefficients (bond : Bool) {κ : ℝ} (hk : 1 ≤ κ) :
    ∃ a b : ℝ → ℝ, ContinuousOn a (Ioi 0) ∧ ContinuousOn b (Ioi 0) ∧
      ∀ ξ, 0 < ξ → 0 < a ξ ∧ Base bond κ (a ξ) (b ξ) ξ ∧
        2 / airyDDD (a ξ) (b ξ) 0 = symbol bond κ ξ := by
  have hex (ξ : ℝ) : ∃ a b : ℝ, 0 < ξ → 0 < a ∧ Base bond κ a b ξ := by
    by_cases h : 0 < ξ
    · obtain ⟨a,b,ha,hb⟩ := modes_exist bond hk ξ h
      exact ⟨a,b,fun _ => ⟨ha,hb⟩⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose a b hab using hex
  have he (ξ : ℝ) (hξ : 0 < ξ) :
      2 / airyDDD (a ξ) (b ξ) 0 = symbol bond κ ξ := by
    have h := (hab ξ hξ).2
    cases bond
    · exact frictionless_from_airy hξ h.1 h.2
    · exact bonded_from_airy hξ hk h.1 h.2
  have ha (ξ : ℝ) (hξ : ξ ∈ Ioi (0:ℝ)) : symbol bond κ ξ = (a ξ)⁻¹ := by
    rw [← he ξ hξ,(airy_mode _ _ 0).2.2.1]
    have hp := (hab ξ hξ).1
    field_simp
  have hca : ContinuousOn a (Ioi 0) := by
    apply ((symbol_continuous hk bond).inv₀ (fun ξ hξ => ?_)).congr
    · intro ξ hξ
      change a ξ = (symbol bond κ ξ)⁻¹
      rw [ha ξ hξ,inv_inv]
    · rw [ha ξ hξ]
      exact inv_ne_zero (hab ξ hξ).1.ne'
  refine ⟨a,b,hca,?_,fun ξ hξ => ⟨(hab ξ hξ).1,(hab ξ hξ).2,he ξ hξ⟩⟩
  cases bond
  · let f := fun ξ => -(sinh ξ + a ξ * ξ * sinh ξ) / (sinh ξ + ξ * cosh ξ)
    have hf : ContinuousOn f (Ioi 0) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · intro ξ hξ
        have hξ' : 0 < ξ := hξ
        exact (add_pos (Real.sinh_pos_iff.mpr hξ') (mul_pos hξ' (Real.cosh_pos _))).ne'
    apply hf.congr
    intro ξ hξ
    have hξ' : 0 < ξ := hξ
    have h := (hab ξ hξ').2.1
    unfold airyD at h
    unfold f
    apply (eq_div_iff (add_pos (Real.sinh_pos_iff.mpr hξ')
      (mul_pos hξ' (Real.cosh_pos _))).ne').mpr
    linarith
  · let f := fun ξ => -(4*cosh ξ + (2*(κ-1)*sinh ξ + 4*ξ*cosh ξ)*a ξ) /
      (2*(κ+1)*cosh ξ + 4*ξ*sinh ξ)
    have hden (ξ : ℝ) (hξ : 0 < ξ) : 0 < 2*(κ+1)*cosh ξ+4*ξ*sinh ξ := by
      have hkp : 0 < κ := by linarith
      have hs := Real.sinh_pos_iff.mpr hξ
      have hc := Real.cosh_pos ξ
      positivity
    have hf : ContinuousOn f (Ioi 0) := by
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · exact fun ξ hξ => (hden ξ hξ).ne'
    apply hf.congr
    intro ξ hξ
    have h := (hab ξ hξ).2.1
    unfold airyDD airy at h
    unfold f
    apply (eq_div_iff (hden ξ hξ).ne').mpr
    linarith

theorem continuous_profiles (bond : Bool) {κ : ℝ} (hk : 1 ≤ κ) :
    ∃ w : ℝ → Path, ContinuousDepthFamily w ∧ ∀ ξ, 0 < ξ →
      Allowed bond κ ξ (w ξ) ∧ action κ ξ (w ξ) = symbol bond κ ξ := by
  obtain ⟨a,b,hca,hcb,hab⟩ := continuous_coefficients bond hk
  let c := fun ξ => (2*m κ*a ξ)⁻¹
  let w := fun ξ => response κ (a ξ) (b ξ) (c ξ)
  have hm := (coefficient_pos hk).1
  have hc : ContinuousOn c (Ioi 0) :=
    (continuousOn_const.mul hca).inv₀ fun ξ hξ => by
      have h := (hab ξ hξ).1
      exact (mul_pos (mul_pos two_pos hm) h).ne'
  refine ⟨w,?_,?_⟩
  · intro f hf
    have hp : MapsTo (fun p : ℝ × ℝ => p.1) (Ioi 0 ×ˢ univ) (Ioi 0) := fun _ h => h.1
    have h₁ := hca.comp continuous_fst.continuousOn hp
    have h₂ := hcb.comp continuous_fst.continuousOn hp
    have h₃ := hc.comp continuous_fst.continuousOn hp
    simp only [Function.comp_def] at h₁ h₂ h₃
    rcases hf with rfl|rfl|rfl|rfl <;>
      simp only [w,response,airy,airyD,airyDD,airyDDD] <;> fun_prop
  · intro ξ hξ
    obtain ⟨ha,hbase,he⟩ := hab ξ hξ
    have hsc : 2 * m κ * a ξ * c ξ = 1 := mul_inv_cancel₀ (by positivity)
    have hu : Allowed bond κ ξ (w ξ) := response_allowed hbase hsc
    refine ⟨hu,?_⟩
    have hshear : bond = false → airyD (a ξ) (b ξ) ξ = 0 := by
      intro h
      subst bond
      exact hbase.1
    calc
        action κ ξ (w ξ) = ∫ z in (0:ℝ)..ξ, 2 * (m κ*c ξ) * work (a ξ) (b ξ) (w ξ) z := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hξ.le]
          exact fun _ hz => stress_strain hz hu
        _ = symbol bond κ ξ := by
          rw [intervalIntegral.integral_const_mul, work_one hu hshear,mul_one,
            ← he,(airy_mode _ _ 0).2.2.1]
          unfold c
          field_simp

/-- The Airy profiles have exactly the minimum weighted cost. The two
strain moments separately have integrable majorants, including when the
Lamé parameter is negative or incompressibility is imposed. -/
theorem synthesize_trial {FS : FourierScaling2D} (T : StripTransform FS)
    (bond : Bool) {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (hH : 0 < H)
    (u : R2 → ℝ) (hu : FiniteField u) (f : ℝ → ℝ)
    (hf : ∀ ξ, 0 < ξ → f ξ ∈ values bond κ ξ)
    (hi : Integrable (fun q => spectral (FS.F u) q (f (‖q‖*H))) volume) :
    ∃ F : Trial bond κ H u,
      raw E κ H F.G ≤ E/4 * ∫ q, spectral (FS.F u) q (f (‖q‖*H)) := by
  obtain ⟨w,hcont,hmin⟩ := continuous_profiles bond hk
  let S := fun q : R2 => spectral (FS.F u) q ((longitudinal (w (‖q‖*H))).sq (‖q‖*H))
  let D := fun q : R2 => spectral (FS.F u) q ((longitudinal (w (‖q‖*H))).dv (‖q‖*H))
  let g := fun q : R2 => spectral (FS.F u) q (f (‖q‖*H))
  have hstep : ∀ᵐ q ∂volume, 0 ≤ D q ∧ D q ≤ S q ∧ combine κ (S q) (D q) ≤ g q := by
    filter_upwards [show ∀ᵐ q : R2 ∂volume, q ≠ 0 from by simp [ae_iff]] with q hne
    let ξ := ‖q‖ * H
    have hξ : 0 < ξ := mul_pos (norm_pos_iff.mpr hne) hH
    let v := longitudinal (w ξ)
    have horder := v.order hξ
    have he : combine κ (v.sq ξ) (v.dv ξ) = symbol bond κ ξ := by
      have h := phase_action (bond := bond) (r := 1) (κ := κ) hξ v (hmin _ hξ).1
      have hz : (∫ z in (0:ℝ)..ξ, v.Y z ^ 2 + v.DY z ^ 2) = 0 := by
        simp [v,longitudinal]
      rw [h,hz,mul_zero,add_zero]
      exact (hmin ξ hξ).2
    refine ⟨?_,spectral_mono _ _ horder.2,?_⟩
    · have h := spectral_mono (FS.F u) q horder.1
      change 0 ≤ spectral (FS.F u) q (v.dv ξ)
      simpa only [spectral,mul_zero,zero_mul] using h
    · have hle := spectral_mono (FS.F u) q ((minimum_mode hk ξ hξ).2 (hf ξ hξ))
      rw [← he] at hle
      refine le_trans (le_of_eq ?_) hle
      change combine κ (spectral (FS.F u) q (v.sq ξ)) (spectral (FS.F u) q (v.dv ξ)) = _
      unfold spectral combine
      ring
  let c := min (m κ) (m κ + lam κ)
  have hc : 0 < c := lt_min (coefficient_pos hk).1 (coefficient_pos hk).2
  have hb : ∃ g : R2 → ℝ, Integrable g volume ∧ ∀ᵐ q ∂volume, S q ≤ g q ∧ D q ≤ g q := by
    refine ⟨fun q => c⁻¹*g q,hi.const_mul _,?_⟩
    filter_upwards [hstep] with q hq
    have hle : S q ≤ c⁻¹*g q := (le_inv_mul_iff₀ hc).mpr
      ((control hq.1 hq.2.1).trans hq.2.2)
    exact ⟨hle,hq.2.1.trans hle⟩
  have hbnd (ξ : ℝ) (hξ : 0 < ξ) : Boundary bond (flag κ = true) ξ 1 (w ξ) := by
    rw [flag_iff]
    exact (hmin ξ hξ).1
  obtain ⟨hS,hD,F,h1,h2⟩ := T.synthesize bond (flag κ) H hH u hu w hcont hbnd hb
  refine ⟨fromStrip F,?_⟩
  change raw E κ H F.G ≤ _
  rw [raw_total F.moments,h1,h2,combination_integral hS hD]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae ((hS.const_mul (m κ)).add (hD.const_mul (lam κ))) hi
      (hstep.mono fun _ hq => hq.2.2)) (by positivity)

/-- The variational separation, derived from the kinematic transform.
All elastic constants enter after the horizontal transform. -/
theorem separation {FS : FourierScaling2D} (T : StripTransform FS) : Separation FS where
  measurable := T.meas
  analyze := by
    intro bond E κ H _ hk _ hH u hu F
    exact analyze_trial T bond hk hH u hu F
  synthesize := by
    intro bond E κ H hE hk _ hH u hu f _ hf hi
    exact synthesize_trial T bond hE hk hH u hu f hf hi

theorem bulk_formula {FS : FourierScaling2D} (T : StripTransform FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    (bond : Bool) (u : R2 → ℝ) :
    (InSpace bond κ H u ↔ Paper.FiniteLayerField FS (symbol bond κ) H u) ∧
    (InSpace bond κ H u → energy bond E κ H u =
      E/4 * ∫ q, 1/(2*Real.pi)^2 * ‖q‖ * symbol bond κ (‖q‖*H) * ‖FS.F u q‖^2) :=
  physical_energy (separation T) hE hk h7 hH u

open Paper

/-- The derivative of the physical minimum, continuous and strictly
negative for a nonzero trace at every positive thickness. -/
theorem bulk_regular {FS : FourierScaling2D} (T : StripTransform FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    {bond : Bool} {u : R2 → ℝ} (hu : InSpace bond κ H u) :
    let dU := fun K => (E / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (symbol bond κ) (‖q‖ * K) * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun K => energy bond E κ K u) (dU H) H ∧
    ContinuousAt dU H ∧ dU H ≤ 0 ∧
    (volume {x : R2 | u x ≠ 0} ≠ 0 → dU H < 0) := by
  intro dU
  have hv := (physical_energy (separation T) hE hk h7 hH u).1.mp hu
  have h : HasDerivAt (fun K => U_el_layer E (symbol bond κ) K (FS.F u)) (dU H) H ∧
      ContinuousAt dU H ∧ dU H ≤ 0 ∧
      (0 < E → volume {x : R2 | u x ≠ 0} ≠ 0 → dU H < 0) := by
    cases bond
    · exact thm_6b_plancherel_frictionless_regular FS hE.le hH hv
    · exact thm_6b_plancherel_bonded_regular FS hE.le hk hH hv
  refine ⟨h.1.congr_of_eventuallyEq ?_,h.2.1,h.2.2.1,h.2.2.2 hE⟩
  filter_upwards [eventually_gt_nhds hH] with K hK
  have eq := physical_energy (separation T) hE hk h7 hK (bond := bond) u
  have cls := symbol_class hk bond
  exact eq.2 (eq.1.mpr ((layer_low_iff FS hK cls u).mpr ((layer_low_iff FS hH cls u).mp hv)))

/-- The full local-minimum law from horizontal Fourier kinematics. -/
theorem bulk_virial {FS : FourierScaling2D} (T : StripTransform FS)
    {E κ H d ε : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    {bond : Bool} (hε : 0 < ε) (he : ε < 1/2)
    {φ : ℝ → ℝ} {u h g : R2 → ℝ} {A : Set ℝ}
    (hu : InSpace bond κ H u) (hh : ContDiff ℝ 1 h)
    (hm : Measurable φ) (hp : ∀ s ∈ A, DifferentiableAt ℝ φ s)
    (hi : Integrable (fun x => φ (u x + h x - d)) volume)
    (hb : Integrable g volume)
    (hwall : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε, u y + h (t⁻¹ • y) - d ∈ A)
    (hdom : ∀ᵐ y ∂volume, ∀ t ∈ Metric.ball (1:ℝ) ε,
      ‖deriv φ (u y + h (t⁻¹ • y) - d) * fderiv ℝ h (t⁻¹ • y) y‖ ≤ g y)
    (hs : Minimum FS bond E κ H d A φ u h) :
    let p := fun x => -deriv φ (u x + h x - d)
    let dU := fun K => (E / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv (symbol bond κ) (‖q‖ * K) * ‖FS.F u q‖ ^ 2
    HasDerivAt (fun K => energy bond E κ K u) (dU H) H ∧
    ContinuousAt dU H ∧ dU H ≤ 0 ∧
    energy bond E κ H u - ∫ x : R2, p x * fderiv ℝ h x x =
      2 * U_adh φ u h d + H * dU H ∧
    energy bond E κ H u - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d :=
  virial (separation T) hE hk h7 hH hε he hu hh hm hp hi hb hwall hdom hs

end AdhesionContactLaw.PhysicalLayer
