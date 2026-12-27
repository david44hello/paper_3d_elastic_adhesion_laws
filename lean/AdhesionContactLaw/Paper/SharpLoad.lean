-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.Anisotropic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-! # Sharp loads for anisotropic patches

At fixed patch, the generalized force conjugate to approach is the
displacement derivative of the minimized elastic energy. Tension has the
opposite sign. We prove differentiability, then identify this force with
the weak reaction on **any** lift of the constant trace one. -/

noncomputable def anisoPull (FS : FourierScaling2D) (γ : R2 → ℝ)
    (Ω : Set R2) (h : R2 → ℝ) (d : ℝ) : ℝ :=
  -deriv (fun t => E_pullback_aniso FS γ Ω h t 1) d

/-- Prescribed displacement, with no assumption on the reaction. -/
def AnisoEquilibrium (FS : FourierScaling2D) (γ : R2 → ℝ) (Ω : Set R2)
    (h : R2 → ℝ) (d : ℝ) (u : R2 → ℝ) : Prop :=
  FiniteField u ∧ (∀ᵐ x ∂volume.restrict Ω, u x = d - h x) ∧
    ∀ r, FiniteField r → (∀ᵐ x ∂volume.restrict Ω, r x = d - h x) →
      U_el_aniso γ (FS.F u) ≤ U_el_aniso γ (FS.F r)

section
variable (FS : FourierScaling2D) {γ : R2 → ℝ} {γ_min γ_max : ℝ}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ) (hγ_ge : ∀ q, γ_min ≤ γ q)
    (hγ_le : ∀ q, γ q ≤ γ_max)
    {Ω : Set R2} {h u : R2 → ℝ} {d : ℝ}

include hγ_min hγ_meas hγ_ge in
private theorem trial_bound (hu : FiniteField u)
    (ht : ∀ᵐ x ∂volume.restrict Ω, u x = d - h x) :
    E_pullback_aniso FS γ Ω h d 1 ≤ U_el_aniso γ (FS.F u) := by
  unfold E_pullback_aniso
  simp only [inv_one, one_smul]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, _, _, _, rfl⟩
    exact U_el_aniso_nonneg (fun q => hγ_min.trans_le (hγ_ge q)) _
  · exact ⟨u, hu, integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu, ht, rfl⟩

include hγ_min hγ_meas hγ_ge in
private theorem equilibrium_value (he : AnisoEquilibrium FS γ Ω h d u) :
    E_pullback_aniso FS γ Ω h d 1 = U_el_aniso γ (FS.F u) := by
  unfold E_pullback_aniso
  simp only [inv_one, one_smul]
  apply IsLeast.csInf_eq
  refine ⟨⟨u, he.1, integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge he.1,
    he.2.1, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, _, ht, rfl⟩
  exact he.2.2 r hr ht

include hγ_min hγ_meas hγ_ge in
/-- The gap between the trial energy and the minimum at displacement
d + tc is nonnegative and vanishes at zero. Its derivative identifies
the reaction, including the zero-trace and unit-trace cases. -/
theorem aniso_virtual_work (he : AnisoEquilibrium FS γ Ω h d u)
    {P : ℝ} (hd : HasDerivAt (fun s => E_pullback_aniso FS γ Ω h s 1) P d)
    {z : R2 → ℝ} (hz : FiniteField z) {c : ℝ}
    (htz : ∀ᵐ x ∂volume.restrict Ω, z x = c) :
    B_el_aniso γ (FS.F u) (FS.F z) = P * c := by
  let W := fun r => U_el_aniso γ (FS.F r)
  let R := B_el_aniso γ (FS.F u) (FS.F z)
  let m := fun s => E_pullback_aniso FS γ Ω h s 1
  have hval : m d = W u := equilibrium_value FS hγ_min hγ_meas hγ_ge he
  have hloc : IsLocalMin (fun t : ℝ => W u + t * R + t ^ 2 * W z - m (d + t * c)) 0 := by
    refine Eventually.of_forall fun t => ?_
    have hle : m (d + t * c) ≤ W (fun x => u x + t * z x) :=
      trial_bound FS hγ_min hγ_meas hγ_ge (he.1.shift hz t) (by
        filter_upwards [he.2.1, htz] with x hx hy
        rw [hx, hy]; ring)
    have hexp : W (fun x => u x + t * z x) = W u + t * R + t ^ 2 * W z :=
      U_el_aniso_add_smul FS (fun q => hγ_min.trans_le (hγ_ge q)) he.1 hz t
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge he.1)
        (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hz)
        (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge he.1 hz)
    rw [hexp] at hle
    simpa [hval] using sub_nonneg.mpr hle
  have htrial := (((hasDerivAt_id' (0 : ℝ)).mul_const R).const_add (W u)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (W z))
  have hdisp := ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add d
  have hm : HasDerivAt m P (d + 0 * c) := by simpa [m] using hd
  have hchain := HasDerivAt.comp (h₂ := m) 0 hm hdisp
  have hdiff := hloc.hasDerivAt_eq_zero (htrial.sub hchain)
  simpa [R, sub_eq_zero] using hdiff

include hγ_min hγ_meas hγ_ge hγ_le in
private theorem aniso_equilibrium_unique (he : AnisoEquilibrium FS γ Ω h d u)
    {P : ℝ} (hd : HasDerivAt (fun s => E_pullback_aniso FS γ Ω h s 1) P d)
    {r : R2 → ℝ} (hr : AnisoEquilibrium FS γ Ω h d r) :
    r =ᵐ[volume] u := by
  let z := fun x => r x - u x
  have hz : FiniteField z := hr.1.difference he.1
  have hzero := aniso_virtual_work FS hγ_min hγ_meas hγ_ge he hd hz (c := 0) (by
    filter_upwards [hr.2.1, he.2.1] with x hx hy
    simp [z, hx, hy])
  have hexp := U_el_aniso_add_smul FS (fun q => hγ_min.trans_le (hγ_ge q)) he.1 hz 1
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge he.1)
    (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hz)
    (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge he.1 hz)
  rw [show (fun x => u x + 1 * z x) = r by funext x; unfold z; ring, hzero] at hexp
  have hae : z =ᵐ[volume] 0 := by
    by_contra hn
    have hmax := hγ_min.trans_le ((hγ_ge 0).trans (hγ_le 0))
    have hp := (finiteField_positive (show 0 < 2 / γ_max by positivity) hz hn).trans_le
      (U_el_aniso_two_sided_bounds FS hγ_min hγ_meas hγ_ge hγ_le hz).1
    linarith [hr.2.2 u he.1 he.2.1]
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

end

/-- Theorem 6(a)(i), transfer of Theorem 2(a). The unit field, zero-load
field and mean work simultaneously for all signed loads and displacements.
The force is the negative minimum derivative and equals minus the weak
reaction on any unit lift. If smooth tests represent the reaction by an
integrable pressure, this is also minus its integral. -/
theorem thm_6a_capacitary_mean (FS : FourierScaling2D) {γ : R2 → ℝ}
    {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (X : ExtensionInput Ω)
    (hf : volume Ω < ⊤) (hp : 0 < volume Ω) {h : R2 → ℝ}
    (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤) :
    let K := (K_anisoENN FS γ Ω).toReal
    ∃ (v u₀ : R2 → ℝ) (d₀ : ℝ),
      0 < K ∧ K_anisoENN FS γ Ω = ENNReal.ofReal K ∧
      FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      2 * U_el_aniso γ (FS.F v) = K ∧
      (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = h x) →
        d₀ = B_el_aniso γ (FS.F v) (FS.F f) / K) ∧
      FiniteField u₀ ∧ (∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x) ∧
      B_el_aniso γ (FS.F u₀) (FS.F v) = 0 ∧
      U_rough_anisoENN FS γ Ω h = ENNReal.ofReal (U_el_aniso γ (FS.F u₀)) ∧
      (∀ F : ℝ, anisoPull FS γ Ω h (d₀ - F / K) = F) ∧
      ∀ d : ℝ, let F := anisoPull FS γ Ω h d
               let u := fun x => u₀ x + (d - d₀) * v x
               HasDerivAt (fun t => E_pullback_aniso FS γ Ω h t 1) (-F) d ∧
               F = K * (d₀ - d) ∧ d = d₀ - F / K ∧
               AnisoEquilibrium FS γ Ω h d u ∧
               u = (fun x => u₀ x - (F / K) * v x) ∧
               U_el_aniso γ (FS.F u) = U_el_aniso γ (FS.F u₀) + F^2 / (2*K) ∧
               ∀ r, AnisoEquilibrium FS γ Ω h d r →
                 r =ᵐ[volume] u ∧
                 (∀ z, FiniteField z → (∀ᵐ x ∂volume.restrict Ω, z x = 1) →
                   F = -B_el_aniso γ (FS.F r) (FS.F z)) ∧
                 (∀ p, IntegrableOn p Ω volume → WeakTest.SmoothDensity →
                   WeakTest.SmoothBalance Ω p (fun z => B_el_aniso γ (FS.F r) (FS.F z)) →
                   F = -(∫ x in Ω, p x)) := by
  intro K
  let U := (U_rough_anisoENN FS γ Ω h).toReal
  obtain ⟨hk, hrough, v, u₀, hv, ht, hK, hvE, hu₀, horth, huE, d₀, hut, hmean, _, _, hpar⟩ :=
    aniso_patch_parabola FS hγ_min hγ_meas hγ_ge hγ_le D X hf hp h₂ hg
  have hder (d : ℝ) : HasDerivAt (fun t => E_pullback_aniso FS γ Ω h t 1)
      (K * (d - d₀)) d := by
    have hd := ((((hasDerivAt_id' d).sub_const d₀).pow 2).const_mul (K / 2)).const_add U
    convert hd using 1
    · exact funext fun t => (hpar t).2
    · ring
  have hpull (d : ℝ) : anisoPull FS γ Ω h d = K * (d₀ - d) := by
    unfold anisoPull
    rw [(hder d).deriv]; ring
  have hkpos : 0 < K := hK
  refine ⟨v, u₀, d₀, hK, hk, hv, ht, hvE, hmean, hu₀, hut, horth, ?_, ?_, ?_⟩
  · rw [huE]; exact hrough
  · intro F
    rw [hpull]; field_simp [hkpos.ne']; ring
  intro d F u
  have hF : F = K * (d₀ - d) := hpull d
  have hd : HasDerivAt (fun t => E_pullback_aniso FS γ Ω h t 1) (-F) d := by
    rw [hF, show -(K * (d₀ - d)) = K * (d - d₀) by ring]
    exact hder d
  have hshift : F / K = d₀ - d := by rw [hF]; field_simp [hkpos.ne']
  have hu : FiniteField u := hu₀.shift hv _
  have hval : U_el_aniso γ (FS.F u) = U + K / 2 * (d - d₀)^2 := by
    have hvK : U_el_aniso γ (FS.F v) = K / 2 := by
      have hh : 2 * U_el_aniso γ (FS.F v) = K := hvE
      linarith
    unfold u
    rw [U_el_aniso_add_smul FS (fun q => hγ_min.trans_le (hγ_ge q)) hu₀ hv (d - d₀)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀)
      (integrable_aniso_of_finiteField FS hγ_min hγ_meas hγ_ge hv)
      (integrable_aniso_cross_of_finiteField FS hγ_min hγ_meas hγ_ge hu₀ hv),
      horth, hvK, huE]
    unfold U; ring
  have he : AnisoEquilibrium FS γ Ω h d u := by
    refine ⟨hu, ?_, fun r hr hrt => ?_⟩
    · filter_upwards [hut, ht] with x hx hy
      unfold u; rw [hx, hy]; ring
    · have hmin : E_pullback_aniso FS γ Ω h d 1 = U + K / 2 * (d - d₀)^2 := (hpar d).2
      rw [hval, ← hmin]
      exact trial_bound FS hγ_min hγ_meas hγ_ge hr hrt
  refine ⟨hd, hF, by rw [hshift]; ring, he, ?_, ?_, ?_⟩
  · funext x; unfold u; rw [hshift]; ring
  · rw [hval, huE, hF]; unfold U; field_simp [hkpos.ne']; ring
  intro r hr
  have hunit (z : R2 → ℝ) (hz : FiniteField z)
      (htz : ∀ᵐ x ∂volume.restrict Ω, z x = 1) :
      F = -B_el_aniso γ (FS.F r) (FS.F z) := by
    rw [aniso_virtual_work FS hγ_min hγ_meas hγ_ge hr hd hz htz, mul_one, neg_neg]
  refine ⟨aniso_equilibrium_unique FS hγ_min hγ_meas hγ_ge hγ_le he hd hr, hunit, ?_⟩
  intro p hip hdens hbal
  rw [hunit v hv ht, aniso_bounded_test FS hγ_min hγ_meas hγ_ge hγ_le hdens hip hr.1 hbal v hv
    ⟨1, ht.mono fun x hx => by simp [hx]⟩]
  congr 1
  exact integral_congr_ae (ht.mono fun x hx => by simp [hx])

/-- Theorem 6(a)(i), flat specialization of the Pythagorean law and
transfer of the non-strict part of Theorem 2(b). The unit potential,
positive stiffness and force law are derived. The boundary formula for
the shape derivative and the release-rate bounds enter only the last
implication. -/
theorem thm_6a_pythagorean_and_flat_punch {B : Type*} [MeasurableSpace B]
    (FS : FourierScaling2D) {γ : R2 → ℝ} {E γ_min γ_max : ℝ} {hE : 0 < E}
    (hγ_min : 0 < γ_min) (hγ_meas : Measurable γ)
    (hγ_ge : ∀ q, γ_min ≤ γ q) (hγ_le : ∀ q, γ q ≤ γ_max)
    (hγ_hom : ∀ lam : ℝ, 0 < lam → ∀ q : R2, γ (lam • q) = γ q)
    (D : FractionalSobolevData E hE) {Ω : Set R2} (X : ExtensionInput Ω)
    (hf : volume Ω < ⊤) (hp : 0 < volume Ω) {w : ℝ} (hw : 0 < w) (d : ℝ) :
    let K := (K_anisoENN FS γ Ω).toReal
    let F_pull := anisoPull FS γ Ω 0 d
    0 < K ∧ K_anisoENN FS γ Ω = ENNReal.ofReal K ∧
    F_pull = K * (-d) ∧
    HasDerivAt (fun t => E_pullback_aniso FS γ Ω 0 t 1) (-F_pull) d ∧
    (∃ u, AnisoEquilibrium FS γ Ω 0 d u) ∧
    (∀ r, AnisoEquilibrium FS γ Ω 0 d r →
      U_el_aniso γ (FS.F r) = F_pull ^ 2 / (2 * K) ∧
      ∀ z, FiniteField z → (∀ᵐ x ∂volume.restrict Ω, z x = 1) →
        F_pull = -B_el_aniso γ (FS.F r) (FS.F z)) ∧
    (0 ≤ F_pull →
      ∀ (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ),
        (∀ s, 0 ≤ G_loc s) → (∀ s, G_loc s ≤ w) →
        (∀ x₀ : R2, Integrable (fun s => G_loc s * inner ℝ (pos s - x₀) (normal s)) μB) →
        (∀ x₀ : R2, Integrable (fun s => max (inner ℝ (pos s - x₀) (normal s)) 0) μB) →
        (∀ x₀ : R2, HasDerivAt (flatEnergy_aniso FS γ Ω x₀ d)
          (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) →
        (∀ x₀ : R2, F_pull ^ 2 / (2 * K) =
          ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) ∧
        F_pull ≤ projectionCeiling w K μB pos normal ∧
        (∀ x₀ : R2, (∀ s, 0 ≤ inner ℝ (pos s - x₀) (normal s)) →
          (1 / 2 : ℝ) * (∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB) = volume.real Ω →
          F_pull ≤ F_EB w K (volume.real Ω))) := by
  intro K F_pull
  have hγ_pos : ∀ q, 0 < γ q := fun q => hγ_min.trans_le (hγ_ge q)
  have hz : FiniteField (0 : R2 → ℝ) :=
    ⟨measurable_const, MemLp.zero, by simp [gagliardoEnergyENN]⟩
  have hF0 : FS.F (0 : R2 → ℝ) = 0 := by
    rw [FS.eq_fourierTransform2D 0 (integrable_zero _ _ _)]
    ext q; simp [fourierTransform2D]
  obtain ⟨v, u₀, d₀, hk, hK_eq, _, _, _, hmean, _, _, _, _, _, hall⟩ :=
    thm_6a_capacitary_mean FS hγ_min hγ_meas hγ_ge hγ_le D X hf hp (h := 0)
      MemLp.zero (by simp [gagliardoEnergyENN])
  have hK : 0 < K := hk
  have hd₀ : d₀ = 0 := by
    have h := hmean 0 hz (Eventually.of_forall fun _ => rfl)
    simpa [hF0, B_el_aniso] using h
  obtain ⟨hd, hforce, _, he, _, hpyth, htests⟩ := hall d
  have hFd : F_pull = K * (-d) := by rw [hd₀, zero_sub] at hforce; exact hforce
  have hE0 : U_el_aniso γ (FS.F u₀) = 0 := by
    have he0 := (hall d₀).2.2.2.1
    have he0' : AnisoEquilibrium FS γ Ω 0 0 u₀ := by simpa [hd₀] using he0
    apply le_antisymm _ (U_el_aniso_nonneg hγ_pos _)
    have hle := he0'.2.2 0 hz (by simp)
    simpa [hF0, U_el_aniso] using hle
  refine ⟨hK, hK_eq, hFd, hd, ⟨_, he⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨heq, hunit, _⟩ := htests r hr
    refine ⟨?_, hunit⟩
    rw [U_el_aniso_congr_ae FS γ hr.1 he.1 heq, hpyth, hE0, zero_add]
  · intro hF μB pos normal G_loc hG_nn hG_le hint_G hint_pos hHad
    have hHK : ∀ x₀ : R2, F_pull ^ 2 / (2 * K) =
        ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB := by
      intro x₀
      have hflat_lin : ∀ lam : ℝ, 0 < lam →
          flatEnergy_aniso FS γ Ω x₀ d lam = lam * ((1 / 2 : ℝ) * K * d ^ 2) := by
        intro lam hlam
        unfold flatEnergy_aniso
        have hset : (fun x : R2 => x₀ + lam • (x - x₀)) '' Ω =
            (fun y : R2 => y + x₀) '' ((fun z : R2 => lam • z) '' ((fun x : R2 => x + (-x₀)) '' Ω)) := by
          ext y; simp only [Set.mem_image]
          constructor
          · rintro ⟨x, hxΩ, rfl⟩
            exact ⟨lam • (x + (-x₀)), ⟨x + (-x₀), ⟨x, hxΩ, rfl⟩, rfl⟩, by rw [← sub_eq_add_neg]; abel⟩
          · rintro ⟨_, ⟨_, ⟨x, hxΩ, rfl⟩, rfl⟩, rfl⟩
            exact ⟨x, hxΩ, by rw [← sub_eq_add_neg]; abel⟩
        rw [hset, K_anisoENN_translate, K_anisoENN_scale FS hγ_pos hγ_hom _ hlam,
          K_anisoENN_translate, hK_eq, ← ENNReal.ofReal_mul hlam.le,
          ENNReal.toReal_ofReal (by positivity)]; ring
      have hd_flat : HasDerivAt (flatEnergy_aniso FS γ Ω x₀ d) ((1 / 2 : ℝ) * K * d ^ 2) 1 := by
        have hlin : HasDerivAt (fun lam : ℝ => lam * ((1 / 2 : ℝ) * K * d ^ 2)) ((1 / 2 : ℝ) * K * d ^ 2) 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((1 / 2 : ℝ) * K * d ^ 2)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam; exact hflat_lin lam hlam
      have heq := hd_flat.unique (hHad x₀)
      have hFK : F_pull ^ 2 / (2 * K) = (1 / 2 : ℝ) * K * d ^ 2 := by rw [hFd]; field_simp [hK.ne']
      linarith
    have hle_each : ∀ x₀ : R2, F_pull ≤ Real.sqrt (4 * w * K * A_plus μB pos normal x₀) := by
      intro x₀
      have h1 := hHK x₀
      have hle_int : ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ≤
          w * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB := by
        rw [← integral_const_mul]
        refine integral_mono (hint_G x₀) ((hint_pos x₀).const_mul w) fun s => ?_
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hG_nn s)).trans
          (mul_le_mul_of_nonneg_right (hG_le s) (le_max_right _ _))
      have hsq : F_pull ^ 2 ≤ 4 * w * K * A_plus μB pos normal x₀ := by
        unfold A_plus
        have h2 : F_pull ^ 2 / (2 * K) ≤
            2 * w * ((1 / 2) * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
        have hcancel : 2 * K * (F_pull ^ 2 / (2 * K)) = F_pull ^ 2 := by field_simp [hK.ne']
        linarith
      have hAp_nn : 0 ≤ A_plus μB pos normal x₀ :=
        mul_nonneg (by norm_num) (integral_nonneg fun s => le_max_right _ _)
      exact (Real.le_sqrt hF (by positivity)).mpr hsq
    refine ⟨hHK, le_ciInf hle_each, fun x₀ hstar hdiv => ?_⟩
    have hA_eq : A_plus μB pos normal x₀ = volume.real Ω := by
      unfold A_plus; simp_rw [fun s => max_eq_left (hstar s)]; exact hdiv
    simpa only [hA_eq, F_EB] using hle_each x₀

end AdhesionContactLaw.Paper
