-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.PatchScaling
public import AdhesionContactLaw.Paper.Sphere
@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-- Love's nonadhesive cone solution, in Boussinesq potential form.
See Popov, Heß and Willert, Handbook of Contact Mechanics, §2.5.2,
(2.25)–(2.26). The pressure is supported on the disk, nonnegative,
integrable and in L^(4/3) (only a logarithmic singularity at the tip).
No adhesive energy, off-load trace minimization or pull-off is assumed. -/
def LoveCone : Prop :=
  ∀ E a t : ℝ, 0 < E → 0 < a → 0 < t →
    let d := Real.pi / 2 * a * t
    ∃ p : R2 → ℝ, Measurable p ∧ MemLp p (4/3) volume ∧ Integrable p volume ∧
      (∀ᵐ x ∂volume, 0 ≤ p x ∧ (x ∉ Metric.ball (0:R2) a → p x = 0)) ∧
      (∫ x, p x) = Real.pi/2 * E * a^2 * t ∧
      let w := fun x : R2 => (1/(Real.pi*E)) * ∫ y : R2, p y / ‖x-y‖
      (∀ᵐ x ∂volume, d - ‖x‖*t ≤ w x) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0:R2) a), w x = d - ‖x‖*t)

/-- A supporting pressure and positive homogeneity determine the energy
without differentiating the displacement or the pressure. -/
theorem cone_work {E a t d : ℝ} (hE : 0 < E) {p u : R2 → ℝ}
    (hu : FiniteField u) (hp : MemLp p (4/3) volume) (hi : Integrable p volume)
    (hs : ∀ᵐ x ∂volume, 0 ≤ p x ∧ (x ∉ Metric.ball (0:R2) a → p x = 0))
    (ho : ∀ᵐ x ∂volume, d - ‖x‖*t ≤ u x)
    (ht : ∀ᵐ x ∂volume.restrict (Metric.ball (0:R2) a), u x = d - ‖x‖*t)
    (hw : ∀ v : R2 → ℝ, FiniteField v → B_el E u v = ∫ x, p x * v x) :
    3 * U_el E u = d * ∫ x, p x := by
  have : ENNReal.HolderTriple (4/3) 4 1 := by
    apply ENNReal.HolderConjugate.of_toReal
    constructor <;> norm_num
  let U := U_el E u
  let P := ∫ x, p x
  have hm : IsLocalMin (fun s : ℝ => (1+s^3)*U - (s-1)*(d*P)) 1 := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with s hpos
    let v := fun x => s * dilate s⁻¹ u x
    have hu' : FiniteField (dilate s⁻¹ u) := (dilation_motion (inv_pos.mpr hpos)).finite hu
    obtain ⟨hv,hev⟩ := field_rescale hE hu' s
    have he : U_el E v = s^3 * U := by
      unfold v U
      rw [hev,U_el_dilate _ _ (inv_pos.mpr hpos),inv_inv]
      ring
    have hle : (fun x => p x * u x + p x * ((s-1)*d)) ≤ᵐ[volume] (fun x => p x * v x) := by
      filter_upwards [hs, (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp ht,
        (dilation_motion (inv_pos.mpr hpos)).nonsingular.ae ho] with x hx hux hox
      by_cases hb : x ∈ Metric.ball (0:R2) a
      · rw [← mul_add, hux hb]
        apply mul_le_mul_of_nonneg_left _ hx.1
        have h := mul_le_mul_of_nonneg_left hox hpos.le
        change s * (d - ‖s⁻¹ • x‖ * t) ≤ v x at h
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le] at h
        apply le_trans _ h
        apply le_of_eq
        field_simp
        ring
      · simp [hx.2 hb]
    have hint := integral_mono_ae ((hp.integrable_mul hu.2.1).add (hi.mul_const ((s-1)*d)))
      (hp.integrable_mul hv.2.1) hle
    change (∫ x, p x * u x + p x * ((s-1)*d)) ≤ ∫ x, p x * v x at hint
    have hiu : Integrable (fun x => p x * u x) volume := hp.integrable_mul hu.2.1
    rw [integral_add hiu (hi.mul_const _), integral_mul_const,
      ← hw u hu, ← hw v hv, Galin.B_self hE hu] at hint
    have hn : 0 ≤ U_el E (fun x => u x + (-1)*v x) := ENNReal.toReal_nonneg
    rw [hu.expand hE hv,he] at hn
    change (1+(1:ℝ)^3)*U - (1-1)*(d*P) ≤ _
    unfold U at hn ⊢
    unfold P
    linarith
  have hd := ((((hasDerivAt_pow 3 (1:ℝ)).const_add 1).mul_const U).sub
    (((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const (d*P)))
  have h0 := hm.hasDerivAt_eq_zero hd
  norm_num [U,P] at h0
  linarith

/-- Add the flat solution for the displacement change. Subtract it again
from any competitor. The cross term is fixed by the trace. -/
theorem cone_trace_energy (R : RieszHalfSpace) (L : LoveCone) {E a t : ℝ}
    (hE : 0 < E) (ha : 0 < a) (ht : 0 < t) (d : ℝ) :
    IsLeast (traceValues E (Metric.ball (0:R2) a) (fun x => ‖x‖*t) d)
      (Real.pi^2/48*E*a^3*t^2+(2*E*a)/2*(d-Real.pi/4*a*t)^2) := by
  let Ω := Metric.ball (0:R2) a
  let b := Real.pi/2 * a * t
  let c := d - b
  obtain ⟨p,hpm,hp,hi,hs,hF,ho,htp⟩ := L E a t hE ha ht
  obtain ⟨u,hu,he,hw⟩ := R E hE p hpm hp
  have htu : ∀ᵐ x ∂volume.restrict Ω, u x = b - ‖x‖*t := by
    filter_upwards [ae_restrict_of_ae he,htp] with x hx hy
    exact hx.trans hy
  have hU := cone_work hE hu hp hi hs (ho.and he |>.mono fun _ h => h.1.trans_eq h.2.symm) htu hw
  rw [hF] at hU
  obtain ⟨v,hv,htv,hk,hm⟩ := Galin.flat_solution R hE ha zero_lt_one le_rfl
  rw [disk_eq ha] at htv hm
  rw [one_pow,sub_self,ellipticK_zero,Galin.B_self hE hv] at hk
  have hV : U_el E v = E*a := by
    field_simp [Real.pi_ne_zero] at hk
    linarith
  have huv : B_el E u v = Real.pi/2 * E * a^2 * t := by
    rw [hw v hv,← hF]
    apply integral_congr_ae
    filter_upwards [hs,(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp htv] with x hx hvx
    by_cases h : x ∈ Ω
    · rw [hvx h,mul_one]
    · simp [hx.2 h]
  have heq : U_el E u + c * B_el E u v + c^2 * U_el E v =
      Real.pi^2/48*E*a^3*t^2+(2*E*a)/2*(d-Real.pi/4*a*t)^2 := by
    rw [huv,hV]
    unfold c b
    linarith
  rw [← heq]
  constructor
  · refine ⟨_,hu.shift hv c,?_,hu.expand hE hv c⟩
    filter_upwards [htu,htv] with x hx hy
    rw [hx,hy]
    unfold c
    ring
  · rintro _ ⟨f,hf,hft,rfl⟩
    let z := fun x => f x + (-c) * v x
    have hz : FiniteField z := hf.shift hv (-c)
    have htz : z =ᵐ[volume.restrict Ω] u := by
      filter_upwards [htu,htv,hft] with x hx hy hfx
      unfold z c
      rw [hx,hy,hfx]
      ring
    have hmin : U_el E u ≤ U_el E z := by
      apply ENNReal.toReal_mono (Galin.finite_elastic hz E)
      apply Galin.energy_ge_of_pairing hE hu hz
      rw [hw _ hu,hw _ hz]
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [hs,(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp htz] with x hx hzx
      by_cases h : x ∈ Ω
      · rw [hzx h]
      · simp [hx.2 h]
    have hzv : B_el E z v = B_el E u v := by
      rw [pairing_comm,pairing_comm E u v]
      exact le_antisymm (hm _ _ hz hu htz.le) (hm _ _ hu hz htz.symm.le)
    have hback : (fun x => z x + c * v x) = f := by funext x; unfold z; ring
    have hval := hz.expand hE hv c
    rw [hback,hzv] at hval
    linarith
end AdhesionContactLaw.Paper
