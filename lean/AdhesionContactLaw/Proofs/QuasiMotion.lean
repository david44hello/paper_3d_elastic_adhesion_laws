-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.QuasiTrace
public import AdhesionContactLaw.Proofs.TraceVariation

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

structure Motion (T : R2 → R2) (r : ℝ) : Prop where
  pos : 0 < r
  cont : Continuous T
  nonsingular : QuasiMeasurePreserving T volume volume
  lp : ∀ f : R2 → ℝ, FiniteField f → MemLp (f ∘ T) 4 volume
  scale : ∀ f : R2 → ℝ, gagliardoEnergyENN univ (f ∘ T) =
    ENNReal.ofReal r * gagliardoEnergyENN univ f

theorem dilation_motion {t : ℝ} (ht : 0 < t) : Motion (fun x => t • x) t⁻¹ := by
  refine ⟨inv_pos.mpr ht,by fun_prop,Measure.quasiMeasurePreserving_smul volume ht.ne',
    fun _ hf => memLp_dilate ht hf.1 hf.2.1,?_⟩
  intro f
  have h := U_elENN_dilate (16*Real.pi) f ht
  change gagliardoEnergyENN univ (dilate t f) = _
  simpa [U_elENN,U_gagENN,div_self (by positivity : 16*Real.pi ≠ 0)] using h

theorem translation_motion (a : R2) : Motion (fun x => x+a) 1 := by
  have h := measurePreserving_add_right (volume : Measure R2) a
  refine ⟨zero_lt_one,by fun_prop,h.quasiMeasurePreserving,
    fun _ hf => hf.2.1.comp_measurePreserving h,?_⟩
  intro f
  change gagliardoEnergyENN univ (translate a f) = _
  simpa [U_elENN,U_gagENN,div_self (by positivity : 16*Real.pi ≠ 0)] using
    U_elENN_translate (16*Real.pi) f a

namespace Motion

variable {T : R2 → R2} {r : ℝ} {E : ℝ} {hE : 0 < E}

theorem finite (M : Motion T r) {f : R2 → ℝ} (hf : FiniteField f) : FiniteField (f ∘ T) :=
  ⟨hf.1.comp M.cont.measurable,M.lp f hf,by rw [M.scale]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2.2⟩

theorem capacity (M : Motion T r) (D : FractionalSobolevData E hE) (S : Set R2) :
    outerHalfCap (T ⁻¹' S) ≤ ((ENNReal.ofReal D.C_DL+1)*ENNReal.ofReal r)*outerHalfCap S := by
  let c := (ENNReal.ofReal D.C_DL+1)*ENNReal.ofReal r
  have hr := M.pos
  have hc : 0 < c := by unfold c; positivity
  have hf : c ≠ ⊤ := by unfold c; finiteness
  change _ ≤ c * outerHalfCap S
  conv_rhs => unfold outerHalfCap
  simp only [ENNReal.mul_iInf_of_ne hc.ne' hf]
  refine le_iInf fun O => le_iInf fun ho => le_iInf fun hs => le_iInf fun v =>
    le_iInf fun hv => le_iInf fun ht => ?_
  have ht' : ∀ᵐ x ∂volume.restrict (T ⁻¹' O), 1 ≤ (v ∘ T) x := by
    apply (ae_restrict_iff' (ho.preimage M.cont).measurableSet).mpr
    exact M.nonsingular.ae ((ae_restrict_iff' ho.measurableSet).mp ht)
  refine (graph_bound D (ho.preimage M.cont) (preimage_mono hs) (M.finite hv) ht').trans ?_
  rw [M.scale,← mul_assoc]
  exact mul_le_mul_right le_add_self _

theorem polar (M : Motion T r) (D : FractionalSobolevData E hE)
    {S : Set R2} (hs : outerHalfCap S = 0) : outerHalfCap (T ⁻¹' S) = 0 := by
  have h := M.capacity D S
  rw [hs,mul_zero] at h
  exact le_bot_iff.mp h

theorem quasi (M : Motion T r) (D : FractionalSobolevData E hE)
    {f : R2 → ℝ} (hf : HalfQuasiContinuous f) : HalfQuasiContinuous (f ∘ T) := by
  intro ε hε
  let c := (ENNReal.ofReal D.C_DL+1)*ENNReal.ofReal r
  have hr := M.pos
  have hc : 0 < c := by unfold c; positivity
  have hfin : c ≠ ⊤ := by unfold c; finiteness
  obtain ⟨O,ho,hcO,ht⟩ := hf (ε/c) (ENNReal.div_pos hε.ne' hfin)
  refine ⟨T ⁻¹' O,ho.preimage M.cont,lt_of_le_of_lt (M.capacity D O) ?_,
    ht.comp M.cont.continuousOn (fun _ h => h)⟩
  rw [mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hc.ne') (Or.inl hfin)).mp hcO

end Motion
end AdhesionContactLaw
