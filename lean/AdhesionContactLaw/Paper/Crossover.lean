-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.Sphere
public import AdhesionContactLaw.Paper.FiniteRange
public import AdhesionContactLaw.Proofs.Theorem4

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw.Paper

/-- The two radii with the actual disk stiffness, and the energy at
Kendall's load. The displacement is negative in tension. -/
theorem disk_crossover {E w σ a : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (hw : 0 < w) (hσ : 0 < σ) (ha : 0 < a) :
    let Ω := Metric.ball (0:R2) a
    let K := (K_varENN E Ω).toReal
    let A := volume.real Ω
    let F := F_Kendall E w a
    let B := √(2*w*K*A)
    K = 2*E*a ∧ A = Real.pi*a^2 ∧
    (σ*A = B ↔ a = 4*E*w/(Real.pi*σ^2)) ∧
    (σ*A = F ↔ a = 8*E*w/(Real.pi*σ^2)) ∧
    F = √2 * B ∧ F = F_EB w K A ∧
    IsLeast (traceValues E Ω 0 (-F/K)) (2*w*A) ∧
    patchPotential E w Ω 0 (-F/K) = w*A := by
  intro Ω K A F B
  have hk := Galin.flat_stiffness D hE ha zero_lt_one le_rfl
  obtain ⟨v,hv,ht,hb,hmono⟩ := Galin.flat_solution D hE ha zero_lt_one le_rfl
  have hvel : Real.pi*E*a/ellipticK (1-(1:ℝ)^2) = 2*E*a := by
    rw [one_pow,sub_self,ellipticK_zero]
    field_simp
  rw [disk_eq ha,hvel] at hk
  rw [disk_eq ha] at ht hmono
  rw [hvel] at hb
  have hK : K = 2*E*a := by unfold K Ω; rw [hk, ENNReal.toReal_ofReal (by positivity)]
  have hA : A = Real.pi*a^2 := by
    unfold A Ω
    rw [measureReal_def,volume_ball_R2 _ ha.le, ENNReal.toReal_ofReal (by positivity)]
  have hF : F^2 = 8*Real.pi*E*w*a^3 := Real.sq_sqrt (by positivity)
  have hlea : IsLeast (traceValues E Ω 0 (-F/K)) (2*w*A) := by
    have hz : FiniteField (0:R2 → ℝ) := by
      refine ⟨measurable_const,?_,?_⟩
      · rw [memLp_iff,inhmgELpNorm_eq_eLpNorm (by norm_num : (1:ENNReal) ≤ 4)]
        simp
      · simp [gagliardoEnergyENN]
    have ht0 : ∀ᵐ x ∂volume.restrict Ω, (0:R2 → ℝ) x = (0:ℝ)-(0:R2 → ℝ) x :=
      Eventually.of_forall fun _ => by simp
    have hzero : U_elENN E 0 = 0 := by simp [U_elENN,U_gagENN,gagliardoEnergyENN]
    have hmin : U_elENN E 0 = unrestrictedEnergy E Ω 0 := by
      refine le_antisymm (hzero ▸ bot_le) ?_
      exact iInf_le_of_le (0:ℝ) (iInf_le_of_le (0:R2 → ℝ) (iInf_le_of_le hz (iInf_le _ ht0)))
    have h := trace_minimum hE hz hv ht0 ht hmin (by simp [B_el]) hmono (-F/K)
    rw [show U_el E 0 = 0 from by change (U_elENN E 0).toReal = 0; rw [hzero,ENNReal.toReal_zero],
      hb,sub_zero,zero_add,div_pow,neg_sq,hF,hK] at h
    rw [hK,hA]
    convert h using 1
    field_simp
    ring
  refine ⟨hK,hA,?_,?_,?_,?_,hlea,?_⟩
  · unfold B
    rw [hK,hA,eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    constructor <;> intro h <;> nlinarith
  · unfold F F_Kendall
    rw [hA,eq_comm,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    constructor <;> intro h <;> nlinarith
  · unfold F B F_Kendall
    rw [← Real.sqrt_mul (by norm_num),hA,hK]
    congr 1
    ring
  · unfold F F_Kendall F_EB
    rw [hK,hA]
    congr 1
    ring
  · rw [patchPotential,hlea.csInf_eq]
    change 2*w*A - w*A = _
    ring

noncomputable def projectionCeiling {B : Type*} [MeasurableSpace B] (w K : ℝ)
    (μ : Measure B) (pos normal : B → R2) :=
  ⨅ x : R2, √(4*w*K*A_plus μ pos normal x)

theorem projection_scale {B : Type*} [MeasurableSpace B] (μ : Measure B)
    (pos normal : B → R2) {t : ℝ} (ht : 0 < t) (x : R2) :
    A_plus (ENNReal.ofReal t • μ) (fun s => t • pos s) normal (t • x) =
      t^2 * A_plus μ pos normal x := by
  unfold A_plus
  rw [integral_smul_measure,ENNReal.toReal_ofReal ht.le,smul_eq_mul]
  simp_rw [← smul_sub,real_inner_smul_left,
    show ∀ z : ℝ, max (t*z) 0 = t*max z 0 by
      intro z; rw [mul_max_of_nonneg _ _ ht.le,mul_zero],integral_const_mul]
  ring

/-- The strength and positive-projection ceilings for geometrically
similar punches cross at this unique scale if the reference ceiling
is positive. The formula still gives the equivalence when it vanishes. -/
theorem arbitrary_crossover {B : Type*} [MeasurableSpace B] (μ : Measure B)
    (pos normal : B → R2) {E w σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    {Ω : Set R2} (hA : 0 < volume.real Ω) :
    let C := projectionCeiling w (K_varENN E Ω).toReal μ pos normal
    let Ωt := (fun x : R2 => t • x) '' Ω
    let Ct := projectionCeiling w (K_varENN E Ωt).toReal (ENNReal.ofReal t • μ)
      (fun s => t • pos s) normal
    Ct = t*√t*C ∧ (σ*volume.real Ωt = Ct ↔ t = (C/(σ*volume.real Ω))^2) := by
  intro C Ωt Ct
  have ha : volume.real Ωt = t^2*volume.real Ω := by
    change (volume (t • Ω)).toReal = _
    rw [Measure.addHaar_smul_of_nonneg volume ht.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),show Module.finrank ℝ R2=2 by simp [R2]]
    rfl
  have hc : 0 ≤ C := le_ciInf fun _ => Real.sqrt_nonneg _
  have hscale : Ct = t*√t*C := by
    unfold Ct Ωt C projectionCeiling
    rw [K_varENN_scale _ _ ht, ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,
      Real.mul_iInf_of_nonneg (by positivity)]
    let e := (Homeomorph.smulOfNeZero t ht.ne' : R2 ≃ₜ R2).toEquiv
    rw [← e.iInf_comp]
    apply iInf_congr
    intro x
    change √(4*w*(t*(K_varENN E Ω).toReal)*
      A_plus _ _ _ (t • x)) = _
    rw [projection_scale μ pos normal ht, mul_assoc t (√t),← Real.sqrt_mul ht.le]
    conv_rhs => lhs; rw [← Real.sqrt_sq ht.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  refine ⟨hscale,?_⟩
  rw [ha,hscale]
  have hs := Real.sq_sqrt ht.le
  have hsp := Real.sqrt_pos.mpr ht
  have equiv : σ*(t^2*volume.real Ω) = t*√t*C ↔ √t = C/(σ*volume.real Ω) := by
    rw [eq_div_iff (by positivity)]
    constructor
    · intro h
      apply mul_left_cancel₀ (by positivity : t*√t ≠ 0)
      rw [← h]
      linear_combination t*σ*volume.real Ω * hs
    · intro h
      rw [← h]
      linear_combination -t*σ*volume.real Ω * hs
  rw [equiv,Real.sqrt_eq_iff_eq_sq ht.le (by positivity)]

/-- On a circular disk of radius $a > 0$, the positive-projection area $A_+(D_a; x_0)$
attains its global minimum $\pi a^2$ at the origin $x_0 = 0$, so the positive-projection
pinned ceiling `projectionCeiling` equals Kendall's exact pull-off force `F_Kendall E w a`. -/
theorem disk_projection_ceiling_eq_Kendall {E w a : ℝ} (D : RieszHalfSpace)
    (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) :
    let Ω := Metric.ball (0 : R2) a
    let K := (K_varENN E Ω).toReal
    let μ := ENNReal.ofReal a • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let pos : ℝ → R2 := fun θ => WithLp.toLp 2 ![a * Real.cos θ, a * Real.sin θ]
    let normal : ℝ → R2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    (∀ x : R2, Real.pi * a ^ 2 ≤ A_plus μ pos normal x) ∧
    A_plus μ pos normal 0 = Real.pi * a ^ 2 ∧
    projectionCeiling w K μ pos normal = F_Kendall E w a := by
  intro Ω K μ pos normal
  have hK : K = 2 * E * a := (disk_crossover D hE hw zero_lt_one ha).1
  have hinner : ∀ (x : R2) (θ : ℝ),
      inner ℝ (pos θ - x) (normal θ) = a - (x 0 * Real.cos θ + x 1 * Real.sin θ) := by
    intro x θ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply, pos, normal,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hA0 : A_plus μ pos normal 0 = Real.pi * a ^ 2 := by
    unfold A_plus
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    have heq : ∀ θ : ℝ, max (inner ℝ (pos θ - 0) (normal θ)) 0 = a := by
      intro θ
      rw [hinner 0 θ]
      simp [max_eq_left ha.le]
    simp_rw [heq, setIntegral_const, Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      sub_zero, smul_eq_mul]
    ring
  have hAle : ∀ x : R2, Real.pi * a ^ 2 ≤ A_plus μ pos normal x := by
    intro x
    unfold A_plus
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
    have hint_lin : IntegrableOn (fun θ => inner ℝ (pos θ - x) (normal θ))
        (Set.Ioc 0 (2 * Real.pi)) volume := by
      have hcont : Continuous (fun θ => inner ℝ (pos θ - x) (normal θ)) := by
        have : (fun θ => inner ℝ (pos θ - x) (normal θ)) =
            fun θ => a - (x 0 * Real.cos θ + x 1 * Real.sin θ) := funext (hinner x)
        rw [this]; fun_prop
      exact hcont.integrableOn_Ioc
    have hint_max : IntegrableOn (fun θ => max (inner ℝ (pos θ - x) (normal θ)) 0)
        (Set.Ioc 0 (2 * Real.pi)) volume := by
      have hcont : Continuous (fun θ => max (inner ℝ (pos θ - x) (normal θ)) 0) := by
        have : (fun θ => max (inner ℝ (pos θ - x) (normal θ)) 0) =
            fun θ => max (a - (x 0 * Real.cos θ + x 1 * Real.sin θ)) 0 :=
          funext fun θ => by rw [hinner x θ]
        rw [this]; fun_prop
      exact hcont.integrableOn_Ioc
    have hmono : ∫ θ in Set.Ioc 0 (2 * Real.pi), inner ℝ (pos θ - x) (normal θ) ≤
        ∫ θ in Set.Ioc 0 (2 * Real.pi), max (inner ℝ (pos θ - x) (normal θ)) 0 :=
      setIntegral_mono_on hint_lin hint_max measurableSet_Ioc fun θ _ => le_max_left _ _
    have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
      rw [integral_cos]; simp
    have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
      rw [integral_sin]; simp
    have heval : ∫ θ in Set.Ioc 0 (2 * Real.pi), inner ℝ (pos θ - x) (normal θ) = 2 * Real.pi * a := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [hinner x]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (((Real.continuous_cos.intervalIntegrable _ _).const_mul _).add
          ((Real.continuous_sin.intervalIntegrable _ _).const_mul _)),
        intervalIntegral.integral_add
          ((Real.continuous_cos.intervalIntegrable _ _).const_mul _)
          ((Real.continuous_sin.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hcos, hsin, mul_zero, mul_zero, add_zero, sub_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    nlinarith
  refine ⟨hAle, hA0, ?_⟩
  unfold projectionCeiling
  have hKpos : 0 < K := by rw [hK]; positivity
  apply le_antisymm
  · calc (⨅ x : R2, √(4 * w * K * A_plus μ pos normal x))
        ≤ √(4 * w * K * A_plus μ pos normal 0) :=
          ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact Real.sqrt_nonneg _⟩ 0
      _ = F_Kendall E w a := by
          rw [hA0, hK]; unfold F_Kendall; congr 1; ring
  · apply le_ciInf fun x => ?_
    calc F_Kendall E w a = √(4 * w * K * (Real.pi * a ^ 2)) := by
          rw [hK]; unfold F_Kendall; congr 1; ring
      _ ≤ √(4 * w * K * A_plus μ pos normal x) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hAle x) (by positivity))

/-- **Theorem 5(a) — Complete Strength–Fracture Flat-Punch Envelope & Crossover Scales:**
Unifies parts (i)–(iii) of Theorem 5(a):
1. Arbitrary regular flat punch: (i) $F_{\mathrm{pull}} \le \sigma_0 A$,
   (ii) thermodynamically bound ($\Pi \le 0$) $F_{\mathrm{pull}} \le \min(\sigma_0 A, \sqrt{2 w K A})$,
2. Circular disk $D_a$ (given `RieszHalfSpace`): actual stiffness $K = 2 E^* a$, thermodynamic
   crossover $a_c^{\mathrm{eq}} = 4 E^* w / (\pi \sigma_0^2)$, metastable Kendall pull-off
   $F_{\mathrm{Kendall}} = \sqrt{2}\sqrt{2 w K A} = \mathrm{projectionCeiling}$ at $\Pi = +w A$,
   and exact Gao–Yao transition radius $a_c = 8 E^* w / (\pi \sigma_0^2)$.
See `arbitrary_crossover` above for the scaling $C(t\Omega) = t^{3/2} C(\Omega)$ and crossover
scale $t_* = (C / (\sigma_0 A))^2$ on arbitrary geometrically similar punches. -/
theorem thm_5a_complete {E w σ a : ℝ} (hE : 0 < E) (hw : 0 < w) (hσ : 0 < σ) (ha : 0 < a)
    (D : RieszHalfSpace) (C : CoulombDualEstimate)
    {Ω : Set R2} (P : PatchInput Ω) (hm : MeasurableSet Ω) (hf : volume Ω ≠ ⊤)
    {p u : R2 → ℝ} (hu : FiniteField u) (hp : IntegrableOn p Ω volume)
    (hσp : ∀ x ∈ Ω, -p x ≤ σ)
    (hd : WeakTest.SmoothDensity) (hsmooth : WeakTest.SmoothBalance Ω p (B_el E u)) :
    let A := volume.real Ω
    let K := (K_varENN E Ω).toReal
    let F := -(∫ x in Ω, p x)
    let Da := Metric.ball (0 : R2) a
    let Ka := (K_varENN E Da).toReal
    let Aa := volume.real Da
    let μa := ENNReal.ofReal a • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let posa : ℝ → R2 := fun θ => WithLp.toLp 2 ![a * Real.cos θ, a * Real.sin θ]
    let norma : ℝ → R2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
    F ≤ σ * A ∧
    (∀ Φ : R2 → ℝ, IntegrableOn Φ Ω volume → (∀ᵐ x ∂volume.restrict Ω, -w ≤ Φ x) →
      U_el E u + (∫ x in Ω, Φ x) ≤ 0 → F ≤ min (σ * A) (√(2 * w * K * A))) ∧
    Ka = 2 * E * a ∧ Aa = Real.pi * a ^ 2 ∧
    (σ * Aa = √(2 * w * Ka * Aa) ↔ a = 4 * E * w / (Real.pi * σ ^ 2)) ∧
    (σ * Aa = F_Kendall E w a ↔ a = 8 * E * w / (Real.pi * σ ^ 2)) ∧
    F_Kendall E w a = √2 * √(2 * w * Ka * Aa) ∧
    projectionCeiling w Ka μa posa norma = F_Kendall E w a ∧
    patchPotential E w Da 0 (-(F_Kendall E w a) / Ka) = w * Aa := by
  have h5a := thm_5a_strength hE hw hσ C P hm hf hu hp hσp hd hsmooth
  have hdisk := disk_crossover D hE hw hσ ha
  have hproj := disk_projection_ceiling_eq_Kendall D hE hw ha
  exact ⟨h5a.1, h5a.2.1, hdisk.1, hdisk.2.1, hdisk.2.2.1, hdisk.2.2.2.1,
    hdisk.2.2.2.2.1, hproj.2.2, hdisk.2.2.2.2.2.2.2⟩

end AdhesionContactLaw.Paper
