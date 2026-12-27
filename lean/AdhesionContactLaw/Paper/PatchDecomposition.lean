-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.TraceVariation

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

private theorem mean_trace {μ : Measure R2} [IsProbabilityMeasure μ] {Ω : Set R2}
    (hac : μ ≪ volume.restrict Ω) {h v : R2 → ℝ} {d : ℝ}
    (ht : ∀ᵐ x ∂volume.restrict Ω, v x = d - h x) (hv : Integrable v μ) :
    Integrable h μ ∧ (∫ x, v x ∂μ) = d - ∫ x, h x ∂μ := by
  have he : (fun x => d-v x) =ᵐ[μ] h := by
    filter_upwards [ht.filter_mono hac.ae_le] with x hx
    simp [hx]
  have hi := (integrable_const d).sub hv
  refine ⟨hi.congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub (integrable_const d) hv]
  simp

/-- Theorem 2(a) in the weak surface formulation. The external results
are the half-order Sobolev and extension theorems, planar equilibrium
potential theory and Coulomb duality. The mean is taken against the
equilibrium probability measure, and every finite-energy unit test gives
the same force as differentiation with respect to displacement. -/
theorem thm_2a_patch_decomposition {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    {Ω : Set R2} (hp : 0 < volume Ω) (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤) :
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let v := normalizedPotential μ
      let K := 2 * U_el E v
      let d₀ := ∫ x, h x ∂μ
      FiniteField v ∧ (∀ᵐ x ∂volume.restrict Ω, v x = 1) ∧
      0 < K ∧ K = Real.pi*E/(planarEnergy μ).toReal ∧
      K_varENN E Ω = ENNReal.ofReal K ∧ Integrable h μ ∧
      (∀ f, FiniteField f → B_el E v f = K * ∫ x, f x ∂μ) ∧
      ∃ u₀ : R2 → ℝ, FiniteField u₀ ∧ (∀ᵐ x ∂volume.restrict Ω, u₀ x = d₀ - h x) ∧
        U_elENN E u₀ = unrestrictedEnergy E Ω h ∧ B_el E u₀ v = 0 ∧
        ∀ d : ℝ, let u := fun x => u₀ x + (d-d₀)*v x
                 let F := K*(d₀-d)
                 FiniteField u ∧ (∀ᵐ x ∂volume.restrict Ω, u x = d - h x) ∧
                 IsLeast (traceValues E Ω h d) (U_el E u) ∧
                 (∀ z, FiniteField z → (∀ᵐ x ∂volume.restrict Ω, z x = d-h x) →
                   U_el E z ≤ U_el E u → z =ᵐ[volume] u) ∧
                 (∀ f, FiniteField f → (∀ᵐ x ∂volume.restrict Ω, f x = 1) → -B_el E u f = F) ∧
                 HasDerivAt (fun t => sInf (traceValues E Ω h t)) (-F) d ∧
                 d = d₀-F/K ∧ U_el E u = U_el E u₀ + F^2/(2*K) := by
  obtain ⟨μ,hμ,hac,he,hv,ht,hK,hKp,hcap,hw⟩ := equilibrium_reaction hE C P
  let v := normalizedPotential μ
  let K := 2 * U_el E v
  have hn : gagliardoEnergyENN Ω (fun x => -h x) = gagliardoEnergyENN Ω h := by
    unfold gagliardoEnergyENN
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro y
    rw [show (-h x - -h y)^2 = (h x - h y)^2 by ring]
  obtain ⟨w,hw',htw⟩ := X (fun x => -h x) h₂.neg (hn.trans_lt hg)
  obtain ⟨_,_,_,_,_,_,_,⟨d₀,u₀,h₁,h₂',h₃,htu,hbest,_,_⟩,_⟩ :=
    HdotHalf.door2c_thm_2a_and_5a_real D Ω h ⟨v,hv.1,hv.2.1,hv.2.2,ht⟩
      ⟨w,hw'.1,hw'.2.1,hw'.2.2,htw⟩ hp
  have hu : FiniteField u₀ := ⟨h₁,h₂',h₃⟩
  have ho : B_el E u₀ v = 0 := by
    apply orthogonal_of_line_min hE hu hv
    intro t
    have hf := hu.shift hv t
    refine hbest (d₀+t) _ hf.1 hf.2.1 hf.2.2 ?_
    filter_upwards [htu,ht] with x hx hy
    rw [hx,hy]
    ring
  have hmin : U_elENN E u₀ = unrestrictedEnergy E Ω h := by
    unfold unrestrictedEnergy
    refine le_antisymm ?_ (iInf_le_of_le d₀ (iInf_le_of_le u₀ (iInf_le_of_le hu (iInf_le _ htu))))
    refine le_iInf fun t => le_iInf fun z => le_iInf fun hz => le_iInf fun htz => ?_
    exact (ENNReal.toReal_le_toReal (Galin.finite_elastic hu E)
      (Galin.finite_elastic hz E)).mp (hbest t z hz.1 hz.2.1 hz.2.2 htz)
  obtain ⟨hi,hmean⟩ := mean_trace hac htu (hw u₀ hu).1
  have heq : d₀ = ∫ x, h x ∂μ := by
    have hpair := (hw u₀ hu).2
    rw [pairing_comm,ho,hmean] at hpair
    exact sub_eq_zero.mp ((mul_eq_zero.mp hpair.symm).resolve_left hK.ne')
  have hmono (f g : R2 → ℝ) (hf : FiniteField f) (hg' : FiniteField g)
      (hfg : f ≤ᵐ[volume.restrict Ω] g) : B_el E v f ≤ B_el E v g := by
    rw [(hw f hf).2,(hw g hg').2]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae (hw f hf).1 (hw g hg').1 (hfg.filter_mono hac.ae_le)) hK.le
  have hleast (t : ℝ) : IsLeast (traceValues E Ω h t) (U_el E u₀ + K/2*(t-d₀)^2) := by
    have hres := trace_minimum hE hu hv htu ht hmin ho hmono t
    rw [Galin.B_self hE hv] at hres
    exact hres
  refine ⟨μ,hμ,hac,he,hv,ht,hK,hKp,hcap,hi,fun _ hf => (hw _ hf).2,u₀,hu,?_⟩
  rw [← heq]
  refine ⟨htu,hmin,ho,?_⟩
  intro d u F
  have huf : FiniteField u := hu.shift hv _
  have hut : ∀ᵐ x ∂volume.restrict Ω, u x = d-h x := by
    filter_upwards [htu,ht] with x hx hy
    unfold u
    rw [hx,hy]
    ring
  have hval : U_el E u = U_el E u₀ + K/2*(d-d₀)^2 := by
    unfold u
    rw [hu.expand hE hv,ho]
    unfold K
    ring
  have hl : IsLeast (traceValues E Ω h d) (U_el E u) := hval.symm ▸ hleast d
  refine ⟨huf,hut,hl,fun _ hz hz' => trace_unique hE huf hut hl hz hz',?_,?_,?_,?_⟩
  · intro f hf htf
    rw [traction_independent hE huf hut hl hf hv (EventuallyEq.trans htf (EventuallyEq.symm ht)),
      pairing_comm,(hw u huf).2,(mean_trace hac hut (hw u huf).1).2,← heq]
    change -(K*(d-d₀)) = K*(d₀-d)
    ring
  · have hd := ((((hasDerivAt_id' d).sub_const d₀).pow 2).const_mul (K/2)).const_add (U_el E u₀)
    convert hd using 1
    · exact funext fun t => (hleast t).csInf_eq
    · change -(K*(d₀-d)) = _
      ring
  · change d = d₀-K*(d₀-d)/K
    have hk : 0 < K := hK
    field_simp
    ring
  · rw [hval]
    change _ = U_el E u₀ + (K*(d₀-d))^2/(2*K)
    have hk : 0 < K := hK
    field_simp
    ring

end AdhesionContactLaw.Paper
