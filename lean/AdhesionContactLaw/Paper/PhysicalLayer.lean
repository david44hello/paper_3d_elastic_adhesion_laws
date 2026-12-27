-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.IsotropicLayers
public import AdhesionContactLaw.Proofs.ModeMinimum
public import AdhesionContactLaw.Proofs.AiryExistence
public import AdhesionContactLaw.Proofs.SlabExample
@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw
namespace PhysicalLayer
open LayerMode

/-- Real three-dimensional displacements, with the same line and moment
conditions as the bonded slab. Only the vertical component is clamped
for a frictionless base, so horizontal components need not be in L².
The divergence constraint is local and imposed only for κ = 1. -/
structure Trial (bond : Bool) (κ H : ℝ) (u : R2 → ℝ) where
  w : R2 → ℝ → Fin 3 → ℝ
  G : SlabGradient
  top : ∀ x, w x 0 2 = u x
  bottom : ∀ x z, H ≤ z → ∀ i, bond = true ∨ i = 2 → w x z i = 0
  meas_w : ∀ i, Measurable (fun p : R2 × ℝ => w p.1 p.2 i)
  meas_G : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j)
  sq_w : ∀ i, bond = true ∨ i = 2 → SlabL1 H (fun x z => (w x z i)^2)
  moments : SlabMoments H G
  horizontal : ∀ᵐ z ∂volume.restrict (Ioo 0 H), HorizontalFTC w G z
  vertical_int : ∀ x i, IntervalIntegrable (fun z => G x z i 2) volume 0 H
  vertical : ∀ x i z₁ z₂, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ H →
    w x z₂ i - w x z₁ i = ∫ z in z₁..z₂, G x z i 2
  div : κ = 1 → ∀ᵐ x ∂volume, ∀ᵐ z ∂volume.restrict (Ioo 0 H), ∑ i, G x z i i = 0

/-- Lamé density in terms of plane-strain modulus E and κ = 3 - 4ν.
At incompressibility only shear energy remains on divergence-free fields. -/
noncomputable def lame (E κ : ℝ) (G : SlabMatrix) :=
  E/4 * (2*m κ * (∑ i, ∑ j, ((G i j + G j i)/2)^2) +
    (2*m κ*(1-m κ)/bulk κ) * (∑ i, G i i)^2)

noncomputable def raw (E κ H : ℝ) (G : SlabGradient) :=
  ∫ x, ∫ z in Ioo (0:ℝ) H, lame E κ (G x z)

noncomputable def energy (bond : Bool) (E κ H : ℝ) (u : R2 → ℝ) :=
  sInf {e | ∃ F : Trial bond κ H u, e = raw E κ H F.G}

/-- Connection with the existing variational infimum over bonded 3D fields.
The constitutive condition identifies the tensor on all real gradients. -/
theorem bonded_eq (T : ElasticTensor3D) {κ : ℝ} (hk : 1 < κ) (E H : ℝ) (u : R2 → ℝ)
    (hT : ∀ G, T.density G = lame E κ G) :
    U_slab_3D T H u = energy true E κ H u := by
  unfold U_slab_3D energy
  congr 1
  ext e
  constructor
  · rintro ⟨F,rfl⟩
    let F' : Trial true κ H u :=
      ⟨F.w,F.G,F.top_trace,fun x z hz i _ => F.bottom_bonded x z hz i,
        F.meas_w,F.meas_G,fun i _ => F.sq_w i,F.moments,F.horizontal_ftc,F.vert_int,F.vertical_ftc,
        fun he => (hk.ne he.symm).elim⟩
    exact ⟨F',by simp only [F',slab3DEnergy,raw,hT]⟩
  · rintro ⟨F,rfl⟩
    let F' : BondedSlabField T H u :=
      ⟨F.w,F.G,F.top,fun x z hz i => F.bottom x z hz i (Or.inl rfl),F.meas_w,F.meas_G,
        fun i => F.sq_w i (Or.inl rfl),F.moments,F.horizontal,F.vertical_int,F.vertical⟩
    exact ⟨F',by simp only [F',slab3DEnergy,raw,hT]⟩

theorem symmetric_example (G : SlabMatrix) : symmetricStrainTensor.density G = lame 1 3 G := by
  norm_num [ElasticTensor3D.density,symmetricStrainTensor,lame,bulk,m,Fin.sum_univ_three]
  ring

/-- Evaluation on the longitudinal gradient with shear X' - W. The
horizontal and vertical normal strains have the same phase, and the
two shear terms have the orthogonal phase. -/
theorem longitudinal_density {κ : ℝ} (E x y r s : ℝ) (hc : κ = 1 → x+y = 0) :
    lame E κ ![![x,0,r],![0,0,0],![s,0,y]] = E/4 * density κ x y (r+s) := by
  norm_num [lame,density,Fin.sum_univ_three]
  by_cases h : κ = 1
  · have hy : y = -x := by linarith [hc h]
    rw [hy,h]
    norm_num [bulk,m]
    ring_nf
    simp
  · unfold bulk m
    field_simp [sub_ne_zero.mpr h]
    ring_nf
    simp

/-- Weighted plane-wave energy per unit squared normal amplitude.
All factors are independent of the backing. -/
noncomputable def spectral (F : R2 → ℂ) (q : R2) (e : ℝ) :=
  (1 / (2 * Real.pi)^2) * ‖q‖ * e * ‖F q‖^2

theorem spectral_mono (F : R2 → ℂ) (q : R2) : Monotone (spectral F q) := by
  intro x y h
  unfold spectral
  gcongr

/-- Horizontal Fourier decomposition and synthesis, before solving a
single mode. The lower direction allows limits of smooth depth profiles
and nonnegative energy in the transverse and unused phase components.
The upper direction synthesizes a family of attainable longitudinal
energies. These are analytical inputs on trials. No stiffness, Airy
equations, minima, derivatives or contact potentials occur in them. -/
structure Separation (FS : FourierScaling2D) : Prop where
  measurable : ∀ u, FiniteField u → Measurable (FS.F u)
  analyze : ∀ (bond : Bool) {E κ H : ℝ}, 0 < E → 1 ≤ κ → κ < 7 → 0 < H →
    ∀ u, FiniteField u → ∀ F : Trial bond κ H u, ∃ e : R2 → ℝ,
      Integrable e volume ∧ raw E κ H F.G = E/4 * ∫ q, e q ∧
      ∀ᵐ q ∂volume, e q ∈ closure {r | ∃ l ∈ values bond κ (‖q‖*H), spectral (FS.F u) q l ≤ r}
  synthesize : ∀ (bond : Bool) {E κ H : ℝ}, 0 < E → 1 ≤ κ → κ < 7 → 0 < H →
    ∀ u, FiniteField u → ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) →
    (∀ ξ, 0 < ξ → f ξ ∈ values bond κ ξ) →
    Integrable (fun q => spectral (FS.F u) q (f (‖q‖*H))) volume →
    ∃ F : Trial bond κ H u,
      raw E κ H F.G = E/4 * ∫ q, spectral (FS.F u) q (f (‖q‖*H))

noncomputable def symbol (bond : Bool) (κ : ℝ) := if bond then Phi_bond κ else Phi_fric

theorem symbol_continuous {κ : ℝ} (hk : 1 ≤ κ) (bond : Bool) :
    ContinuousOn (symbol bond κ) (Ioi 0) := by
  intro ξ hξ
  cases bond
  · exact (hasDerivAt_Phi_fric hξ).continuousAt.continuousWithinAt
  · exact (hasDerivAt_Phi_bond hk hξ).continuousAt.continuousWithinAt

theorem symbol_measurable (κ : ℝ) (bond : Bool) : Measurable (symbol bond κ) := by
  unfold symbol
  split <;> first | (unfold Phi_fric; fun_prop) | (unfold Phi_bond; fun_prop)

open Paper

/-- A bound on the physical energy for every displacement field, including
unsolved transverse components. Integrability follows from the bound. -/
theorem lower {FS : FourierScaling2D} (S : Separation FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    {bond : Bool} {u : R2 → ℝ} (hu : FiniteField u)
    (hmode : ∀ ξ, 0 < ξ → IsLeast (values bond κ ξ) (symbol bond κ ξ))
    (F : Trial bond κ H u) :
    FiniteLayerField FS (symbol bond κ) H u ∧
    U_el_layer E (symbol bond κ) H (FS.F u) ≤ raw E κ H F.G := by
  obtain ⟨e,hi,he,hr⟩ := S.analyze bond hE hk h7 hH u hu F
  let f := fun q => spectral (FS.F u) q (symbol bond κ (‖q‖*H))
  have hm : Measurable f := by
    have h := S.measurable u hu
    have h' := symbol_measurable κ bond
    unfold f spectral
    fun_prop
  have hle : ∀ᵐ q ∂volume, 0 ≤ f q ∧ f q ≤ e q := by
    filter_upwards [hr,show ∀ᵐ q : R2 ∂volume, q ≠ 0 from ae_iff.mpr (by simp)] with q hq hne
    have hx := mul_pos (norm_pos_iff.mpr hne) hH
    have h := hmode _ hx
    constructor
    · have hnn := action_nn hk hx h.1
      unfold f spectral
      positivity
    · apply (isClosed_Ici.closure_subset_iff.mpr ?_) hq
      rintro r ⟨l,hl,hll⟩
      exact (spectral_mono _ _ (h.2 hl)).trans hll
  have hf : Integrable f volume := by
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hle] with q hq
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  refine ⟨⟨hu,((S.measurable _ hu).norm.pow_const 2).aestronglyMeasurable,hf⟩,?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hi (hle.mono fun _ h => h.2)) (by positivity)

theorem at_all_depths {FS : FourierScaling2D} (S : Separation FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    {bond : Bool} {u : R2 → ℝ} (hu : FiniteField u)
    (hmode : ∀ ξ, 0 < ξ → IsLeast (values bond κ ξ) (symbol bond κ ξ)) :
    (Nonempty (Trial bond κ H u) ↔ FiniteLayerField FS (symbol bond κ) H u) ∧
    (FiniteLayerField FS (symbol bond κ) H u →
      energy bond E κ H u = U_el_layer E (symbol bond κ) H (FS.F u)) := by
  have upper (hv : FiniteLayerField FS (symbol bond κ) H u) :=
    S.synthesize bond hE hk h7 hH u hu _ (symbol_continuous hk bond)
      (fun ξ hξ => (hmode ξ hξ).1) hv.2.2
  refine ⟨⟨fun ⟨F⟩ => (lower S hE hk h7 hH hu hmode F).1,fun hv => ?_⟩,?_⟩
  · exact ⟨(upper hv).choose⟩
  · intro hv
    apply IsLeast.csInf_eq
    obtain ⟨F,hF⟩ := upper hv
    refine ⟨⟨F,hF.symm⟩,?_⟩
    rintro _ ⟨G,rfl⟩
    exact (lower S hE hk h7 hH hu hmode G).2

theorem modes_exist (bond : Bool) {κ : ℝ} (hk : 1 ≤ κ)
    (ξ : ℝ) (hξ : 0 < ξ) : ∃ a b, 0 < a ∧ Base bond κ a b ξ := by
  cases bond
  · exact frictionless_mode_exists hξ
  · exact bonded_mode_exists hξ hk

theorem minimum_mode {bond : Bool} {κ : ℝ} (hk : 1 ≤ κ)
    (ξ : ℝ) (hξ : 0 < ξ) : IsLeast (values bond κ ξ) (symbol bond κ ξ) := by
  obtain ⟨a,b,ha,hbase⟩ := modes_exist bond hk ξ hξ
  have he := action_least hk hξ ha hbase
  cases bond
  · rw [frictionless_from_airy hξ hbase.1 hbase.2] at he
    exact he
  · rw [bonded_from_airy hξ hk hbase.1 hbase.2] at he
    exact he

noncomputable def lowPower (bond : Bool) (κ : ℝ) : ℕ := if bond ∧ κ = 1 then 1 else 0

theorem symbol_class {κ : ℝ} (hk : 1 ≤ κ) (bond : Bool) :
    LayerSymbol (symbol bond κ) (lowPower bond κ) := by
  cases bond
  · exact Or.inl ⟨rfl,by simp [lowPower]⟩
  · rcases hk.eq_or_lt with h | h
    · subst κ; exact Or.inr (Or.inr ⟨rfl,by simp [lowPower]⟩)
    · exact Or.inr (Or.inl ⟨κ,h,rfl,by simp [lowPower,h.ne']⟩)

def InSpace (bond : Bool) (κ H : ℝ) (u : R2 → ℝ) : Prop :=
  FiniteField u ∧ Nonempty (Trial bond κ H u)

def Minimum (FS : FourierScaling2D) (bond : Bool) (E κ H d : ℝ) (A : Set ℝ) (φ : ℝ → ℝ)
    (u h : R2 → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ v, InSpace bond κ H v →
    (∀ᵐ x ∂volume, v x + h x - d ∈ A) →
    Integrable (fun x => φ (v x + h x - d)) volume →
    layerDistSq FS (lowPower bond κ) v u < η →
    energy bond E κ H u + Phi_cohesive φ u h d ≤ energy bond E κ H v + Phi_cohesive φ v h d

theorem physical_energy {FS : FourierScaling2D} (S : Separation FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 ≤ κ) (h7 : κ < 7) (hH : 0 < H)
    {bond : Bool} (u : R2 → ℝ) :
    (InSpace bond κ H u ↔ FiniteLayerField FS (symbol bond κ) H u) ∧
    (InSpace bond κ H u → energy bond E κ H u = U_el_layer E (symbol bond κ) H (FS.F u)) := by
  have h (hu : FiniteField u) := at_all_depths S hE hk h7 hH (u := u) hu (minimum_mode (bond := bond) hk)
  exact ⟨⟨fun hu => (h hu.1).1.mp hu.2,fun hv => ⟨hv.1,(h hv.1).1.mpr hv⟩⟩,
    fun hu => (h hu.1).2 ((h hu.1).1.mp hu.2)⟩

theorem bonded_isotropic {FS : FourierScaling2D} (S : Separation FS)
    {E κ H : ℝ} (hE : 0 < E) (hk : 1 < κ) (h7 : κ < 7) (hH : 0 < H)
    {u : R2 → ℝ} (T : ElasticTensor3D)
    (hT : ∀ G, T.density G = lame E κ G) (hu : FiniteLayerField FS (Phi_bond κ) H u) :
    U_slab_3D T H u = U_el_layer E (Phi_bond κ) H (FS.F u) := by
  rw [bonded_eq T hk E H u hT]
  have h := physical_energy S hE hk.le h7 hH (bond := true) u
  exact h.2 (h.1.mpr hu)

/-- The virial identity and signed height derivative for the bulk
minimum itself, for both backings and the full range of Poisson ratios. -/
theorem virial {FS : FourierScaling2D} (S : Separation FS)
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
    energy bond E κ H u - ∫ x : R2, p x * fderiv ℝ h x x ≤ 2 * U_adh φ u h d := by
  intro p dU
  have cls := symbol_class hk bond
  have eq := physical_energy S hE hk h7 hH (bond := bond)
  have hu' := (eq u).1.mp hu
  have hs' : IsotropicLayerMinimum FS (symbol bond κ) (lowPower bond κ) E H d A φ u h := by
    obtain ⟨η,hη,hmin⟩ := hs
    refine ⟨η,hη,fun v hv hgap hint hdist => ?_⟩
    have hv' := (eq v).1.mpr hv
    rw [← (eq u).2 hu,← (eq v).2 hv']
    exact hmin v hv' hgap hint hdist
  obtain ⟨hd,hc,hn,hw,hle⟩ := thm_6b_isotropic_at_minimum FS cls hE hH hε he hu'
    (S.measurable u hu.1) hh hm hp hi hb hwall hdom hs'
  rw [(eq u).2 hu]
  refine ⟨hd.congr_of_eventuallyEq ?_,hc,hn,hw,hle⟩
  filter_upwards [eventually_gt_nhds hH] with K hK
  have hk' := physical_energy S hE hk h7 hK (bond := bond) u
  exact hk'.2 (hk'.1.mpr ((layer_low_iff FS hK cls u).mpr ((layer_low_iff FS hH cls u).mp hu')))

end PhysicalLayer
end AdhesionContactLaw
