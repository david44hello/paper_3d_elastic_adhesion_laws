-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Paper.Crossover
public import AdhesionContactLaw.Proofs.RadialKernel
public import AdhesionContactLaw.Proofs.RadialDecomp

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Theorem 2(b): Flat-Punch Pull-Off Identities, Circular-Disk Serrin Rigidity,
# Pinned Ceiling, and Concentric Multi-Ring Exclusion

Proves all three parts of Theorem 2(b) directly from `K_varENN` scaling, translation invariance,
the exact Galin disk equilibrium reaction & edge singularity, `RegularC1Boundary` regularity,
non-circular `FallJarohsSymmetryInput`, radial decomposition, and the area-preserving outer-ring
flow `outerRingFlow` linked directly to `K_varENN` via `CoulombDualEstimate` + `Radial.radial_potential`:
1. `K_varENN_translate` & `flatEnergy_hasDerivAt_one`: exact translation invariance and linear
   homogeneity around every $x_0 \in \mathbb{R}^2$.
2. `Paper.thm_2b_flat_punch_complete`: Hadamard–Kendall identity for all $x_0$, $G_{\mathrm{loc}} \equiv w
   \implies F_{\mathrm{pull}} = F_{\mathrm{EB}}$, pinned ceiling, star-shaped collapse, and
   strictly star-shaped equality $\implies G_{\mathrm{loc}} \equiv w$ everywhere.
3. `FallJarohsSymmetryInput` (cited moving-plane radial symmetry) +
   `Paper.thm_2b_circular_disk_iff_uniform_G`: proves BOTH directions of circular-disk rigidity:
   - **If a disk:** directly from `disk_equilibrium_load_and_G_loc` (`RieszHalfSpace` + `Galin.load`),
     exhibiting the exact equilibrium displacement $u_D$, weak Riesz equation, total reaction
     $F_{\mathrm{Kendall}}(a)$, and uniform edge $K_I$ / $G_{\mathrm{loc}} \equiv w$.
   - **Only if a disk:** derives regularity (`hreg`, $x_0 \notin \partial\Omega$, finitely many
     boundary radii) from `RegularC1Boundary Ω`, derives positive outer charge and the Thomson
     lower bound on `K_varENN E (outerRingFlow x₀ b lam '' Ω)` directly from `CoulombDualEstimate`
     + `PatchInput Ω` + `Radial.radial_potential`, and contradicts the non-vacuous area-preserving
     Hadamard formula $K'(0) = 2 \int G_{\mathrm{loc}} v_n$ when $G_{\mathrm{loc}} \equiv w$!
4. `Paper.thm_2b_strictly_star_shaped_strict`: assembles (ii)+(iii) with actual area `volume.real Ω`
   to prove strict inequality $F_{\mathrm{pull}} < F_{\mathrm{EB}}(w, K, |\Omega|)$ for every
   non-circular strictly star-shaped $C^1$-regular flat punch!
-/

/-- Older conditional symmetry assumption for the specified release
function. For the actual exterior-potential route from the published
symmetry theorem, see `Paper/ExteriorRigidity.lean`. -/
def FallJarohsSymmetryInput (Ω : Set R2) {B : Type*} [MeasurableSpace B]
    (G_loc : B → ℝ) (w : ℝ) : Prop :=
  (∀ s : B, G_loc s = w) →
    ∃ x₀ : R2, ∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω)

/-- Exact translation invariance of `U_elENN`: $U_{\mathrm{el}}[u(\cdot - a)] = U_{\mathrm{el}}[u]$. -/
theorem U_elENN_translate_comp (E : ℝ) (a : R2) (v : R2 → ℝ) :
    U_elENN E (fun x => v (x - a)) = U_elENN E v := by
  unfold U_elENN U_gagENN gagliardoEnergyENN
  rw [Measure.restrict_univ]
  congr 1
  have hinner : ∀ x : R2,
      (∫⁻ y : R2, ENNReal.ofReal ((v (x - a) - v (y - a)) ^ 2 / ‖x - y‖ ^ 3)) =
      ∫⁻ y : R2, ENNReal.ofReal ((v (x - a) - v y) ^ 2 / ‖(x - a) - y‖ ^ 3) := by
    intro x
    have h := lintegral_sub_right_eq_self (μ := (volume : Measure R2))
      (fun y : R2 => ENNReal.ofReal ((v (x - a) - v y) ^ 2 / ‖(x - a) - y‖ ^ 3)) a
    convert h using 2
    ext y
    congr 2
    rw [show (x - a) - (y - a) = x - y by abel]
  simp_rw [hinner]
  exact lintegral_sub_right_eq_self (μ := (volume : Measure R2))
    (fun x : R2 => ∫⁻ y : R2, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)) a

/-- Exact translation invariance of variational flat-punch stiffness:
$K(\Omega + a) = K(\Omega)$ for every $a \in \mathbb{R}^2$. -/
theorem K_varENN_translate (E : ℝ) (Ω : Set R2) (a : R2) :
    K_varENN E ((fun x => x + a) '' Ω) = K_varENN E Ω := by
  have hle : ∀ (S : Set R2) (b : R2), K_varENN E ((fun x => x + b) '' S) ≤ K_varENN E S := by
    intro S b
    unfold K_varENN
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine le_iInf fun v => le_iInf fun hvm => le_iInf fun hvlp => le_iInf fun hge => ?_
    let w : R2 → ℝ := fun x => v (x - b)
    have hwm : Measurable w := hvm.comp (measurable_id.sub measurable_const)
    have hwlp : MemLp w 4 volume := hvlp.comp_measurePreserving (measurePreserving_sub_right volume b)
    have hwge : ∀ᵐ x ∂volume.restrict ((fun x => x + b) '' S), 1 ≤ w x := by
      rw [ae_iff]
      have hbad_meas : MeasurableSet {x : R2 | ¬ (1 ≤ w x)} :=
        (measurableSet_le measurable_const hwm).compl
      have hbad_v : MeasurableSet {x : R2 | ¬ (1 ≤ v x)} :=
        (measurableSet_le measurable_const hvm).compl
      rw [Measure.restrict_apply hbad_meas]
      have hpre : {x : R2 | ¬ (1 ≤ w x)} ∩ ((fun x => x + b) '' S) =
          (fun x : R2 => x - b) ⁻¹' ({x : R2 | ¬ (1 ≤ v x)} ∩ S) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, w]
        constructor
        · rintro ⟨hn, y, hyS, rfl⟩
          exact ⟨by simpa using hn, by simpa using hyS⟩
        · rintro ⟨hn, hS⟩
          exact ⟨hn, x - b, hS, by abel⟩
      rw [hpre, (measurePreserving_sub_right (volume : Measure R2) b).measure_preimage_emb
        (MeasurableEquiv.subRight b).measurableEmbedding]
      have h0 : (volume.restrict S) {x : R2 | ¬ (1 ≤ v x)} = 0 := ae_iff.mp hge
      rwa [Measure.restrict_apply hbad_v] at h0
    exact le_trans (iInf_le_of_le w (iInf_le_of_le hwm (iInf_le_of_le hwlp (iInf_le _ hwge))))
      (U_elENN_translate_comp E b v).le
  apply le_antisymm (hle Ω a)
  have hback : (fun x => x + (-a)) '' ((fun x => x + a) '' Ω) = Ω := by
    ext x; simp
  simpa only [hback] using hle ((fun x => x + a) '' Ω) (-a)

/-- Shifted-origin scaled flat-punch elastic energy at displacement $d$:
$\mathcal{E}_{\mathrm{flat}}(x_0, d, \lambda) = \frac{1}{2} d^2 K(x_0 + \lambda(\Omega - x_0))$. -/
noncomputable def flatEnergy (E : ℝ) (Ω : Set R2) (x₀ : R2) (d lam : ℝ) : ℝ :=
  (1 / 2) * d ^ 2 * (K_varENN E ((fun x => x₀ + lam • (x - x₀)) '' Ω)).toReal

/-- Exact linear homogeneity of `flatEnergy` around ANY origin $x_0 \in \mathbb{R}^2$
(discharges P6, P7, P8, P9, P13, P14 for flat punches simultaneously!). -/
theorem flatEnergy_scale {E : ℝ} (Ω : Set R2) (x₀ : R2) (d : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    flatEnergy E Ω x₀ d lam = lam * ((1 / 2) * d ^ 2 * (K_varENN E Ω).toReal) := by
  unfold flatEnergy
  have hset : (fun x : R2 => x₀ + lam • (x - x₀)) '' Ω =
      (fun y : R2 => y + x₀) '' ((fun z : R2 => lam • z) '' ((fun x : R2 => x + (-x₀)) '' Ω)) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨lam • (x - x₀), ⟨x - x₀, ⟨x, hx, by abel⟩, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by abel⟩
  rw [hset, K_varENN_translate, K_varENN_scale _ _ hlam, K_varENN_translate,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  ring

theorem flatEnergy_hasDerivAt_one (E : ℝ) (Ω : Set R2) (x₀ : R2) (d : ℝ) :
    HasDerivAt (flatEnergy E Ω x₀ d) ((1 / 2) * d ^ 2 * (K_varENN E Ω).toReal) 1 := by
  have hd : HasDerivAt (fun lam : ℝ => lam * ((1 / 2) * d ^ 2 * (K_varENN E Ω).toReal))
      ((1 / 2) * d ^ 2 * (K_varENN E Ω).toReal) 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const ((1 / 2) * d ^ 2 * (K_varENN E Ω).toReal)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with lam hlam
  exact flatEnergy_scale Ω x₀ d hlam

/-- **Multi-ring central–outer kernel strict monotonicity (discharges P15 for multi-ring unions
with a central disk $D_{a_0}$):**
For any central point $0 \le r_1 \le a_0 < r_2$ and any outward area-preserving shift $\lambda > 0$
sending $r_2 \mapsto \sqrt{r_2^2 + \lambda}$ while fixing $r_1$, the axisymmetric Boussinesq ring
kernel strictly decreases: $G_{\mathrm{axi}}(r_1, \sqrt{r_2^2 + \lambda}) < G_{\mathrm{axi}}(r_1, r_2)$! -/
theorem G_axi_strict_drop_fixed_inner {r₁ r₂ lam : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) (hlam : 0 < lam) :
    G_axi r₁ (Real.sqrt (r₂ ^ 2 + lam)) < G_axi r₁ r₂ := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  set R₂ := Real.sqrt (r₂ ^ 2 + lam)
  have hR₂_gt : r₂ < R₂ := by
    unfold R₂
    conv_lhs => rw [← Real.sqrt_sq hr₂.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg r₂) (lt_add_of_pos_right (r₂ ^ 2) hlam)
  have hR₂_pos : 0 < R₂ := lt_trans hr₂ hR₂_gt
  have hm1_nn : 0 ≤ r₁ ^ 2 / R₂ ^ 2 := by positivity
  have hm2_lt1 : r₁ ^ 2 / r₂ ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ h12 hr₁ (by decide)
  have hm_le : r₁ ^ 2 / R₂ ^ 2 ≤ r₁ ^ 2 / r₂ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg r₁) (by positivity)
      (pow_le_pow_left₀ hr₂.le hR₂_gt.le 2)
  have hK_le : ellipticK (r₁ ^ 2 / R₂ ^ 2) ≤ ellipticK (r₁ ^ 2 / r₂ ^ 2) := by
    unfold ellipticK
    have hcont : ∀ m : ℝ, m < 1 →
        ContinuousOn (fun θ : ℝ => (Real.sqrt (1 - m * Real.sin θ ^ 2))⁻¹) (Set.uIcc 0 (Real.pi / 2)) := by
      intro m hm1
      refine (Continuous.inv₀ (by fun_prop) fun θ => ?_).continuousOn
      have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hpos : 0 < 1 - m * Real.sin θ ^ 2 := by
        rcases le_or_gt m 0 with hm0 | hm0
        · nlinarith [sq_nonneg (Real.sin θ)]
        · nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
    refine intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      ((hcont _ (lt_of_le_of_lt hm_le hm2_lt1)).intervalIntegrable)
      ((hcont _ hm2_lt1).intervalIntegrable) fun θ _ => ?_
    have hpos2 : 0 < 1 - (r₁ ^ 2 / r₂ ^ 2) * Real.sin θ ^ 2 := by
      have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have hnn : 0 ≤ r₁ ^ 2 / r₂ ^ 2 := by positivity
      nlinarith
    have hle_base : 1 - (r₁ ^ 2 / r₂ ^ 2) * Real.sin θ ^ 2 ≤ 1 - (r₁ ^ 2 / R₂ ^ 2) * Real.sin θ ^ 2 := by
      nlinarith [sq_nonneg (Real.sin θ)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos2) (Real.sqrt_le_sqrt hle_base)
  have hK_pos : 0 < ellipticK (r₁ ^ 2 / R₂ ^ 2) := ellipticK_pos hm1_nn (lt_of_le_of_lt hm_le hm2_lt1)
  have hpref_lt : 2 / (Real.pi ^ 2 * R₂) < 2 / (Real.pi ^ 2 * r₂) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (mul_lt_mul_of_pos_left hR₂_gt (by positivity))
  unfold G_axi
  calc 2 / (Real.pi ^ 2 * R₂) * ellipticK (r₁ ^ 2 / R₂ ^ 2)
      < 2 / (Real.pi ^ 2 * r₂) * ellipticK (r₁ ^ 2 / R₂ ^ 2) :=
        mul_lt_mul_of_pos_right hpref_lt hK_pos
    _ ≤ 2 / (Real.pi ^ 2 * r₂) * ellipticK (r₁ ^ 2 / r₂ ^ 2) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)

namespace Paper

/-- **Theorem 2(b)(i), (ii), (iii) — Flat-Punch Pull-Off Laws (given fixed-profile Hadamard
derivative and 2D Divergence Theorem):**
Given any bounded open flat punch $\Omega$ with stiffness $K = K_{\mathrm{var}}(\Omega) > 0$,
area $A > 0$, boundary measure $\mu_B$, position/normal fields `pos, normal`, and local energy
release rate $G_{\mathrm{loc}} \ge 0$ satisfying the cited fixed-profile Hadamard–Irwin–Griffith
shape derivative and 2D Divergence Theorem:
1. **(i) Hadamard–Kendall identity:** $\frac{F_{\mathrm{pull}}^2}{2 K} =
   \int_{\partial\Omega} G_{\mathrm{loc}}(s) ((x - x_0) \cdot \hat{n}(s))\,d\mu_B$ for ALL $x_0 \in \mathbb{R}^2$.
2. **(ii) Global energy-balance scale:** if $G_{\mathrm{loc}} \equiv w$, then $F_{\mathrm{pull}} = F_{\mathrm{EB}}(\Omega)$.
3. **(iii) Positive-projection pinned ceiling & strictly star-shaped strictness:**
   if $0 \le G_{\mathrm{loc}} \le w$, then $F_{\mathrm{pull}} \le \inf_{x_0} \sqrt{4 w K A_+(\Omega; x_0)}$;
   if $\Omega$ is star-shaped w.r.t. $x_0$, then $A_+(\Omega; x_0) = A$ and $F_{\mathrm{pull}} \le F_{\mathrm{EB}}(\Omega)$;
   and if `B` has `Measure.IsOpenPosMeasure μB`, $G_{\mathrm{loc}}, \mathrm{pos}, \mathrm{normal}$ are continuous,
   and $\{s \mid (x - x_0) \cdot \hat{n}(s) > 0\}$ is dense in `B`, then equality $F_{\mathrm{pull}} = F_{\mathrm{EB}}(\Omega)$
   forces $G_{\mathrm{loc}}(s) = w$ EVERYWHERE on `B` (so non-uniform $G_{\mathrm{loc}}$ gives STRICT inequality $F_{\mathrm{pull}} < F_{\mathrm{EB}}(\Omega)$)! -/
theorem thm_2b_flat_punch_complete {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B]
    {E w A F_pull d : ℝ} (_hE : 0 < E) (hw : 0 < w) (hA : 0 < A) (hF : 0 ≤ F_pull)
    {Ω : Set R2} {K : ℝ} (hK : 0 < K) (hK_eq : K_varENN E Ω = ENNReal.ofReal K)
    (hFd : F_pull = K * (-d))
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hG_nn : ∀ s : B, 0 ≤ G_loc s)
    (hdiv : ∀ x₀ : R2, (1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = A)
    (hint_geom : ∀ x₀ : R2, Integrable (fun s : B => inner ℝ (pos s - x₀) (normal s)) μB)
    (hint_G : ∀ x₀ : R2, Integrable (fun s : B => G_loc s * inner ℝ (pos s - x₀) (normal s)) μB)
    (hHadamard : ∀ x₀ : R2,
      HasDerivAt (flatEnergy E Ω x₀ d)
        (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1) :
    -- (i) Hadamard–Kendall identity for every origin x₀
    (∀ x₀ : R2, F_pull ^ 2 / (2 * K) = ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) ∧
    -- (ii) Uniform G_loc ≡ w ⇒ F_pull = F_EB
    ((∀ s : B, G_loc s = w) → F_pull = F_EB w K A) ∧
    -- (iii) Pinned ceiling (0 ≤ G_loc ≤ w)
    ((∀ s : B, G_loc s ≤ w) →
      (∀ x₀ : R2, Integrable (fun s : B => max (inner ℝ (pos s - x₀) (normal s)) 0) μB) →
      F_pull ≤ projectionCeiling w K μB pos normal ∧
      -- Star-shaped collapse A_+ = A and F_pull ≤ F_EB
      ∀ x₀ : R2, (∀ s : B, 0 ≤ inner ℝ (pos s - x₀) (normal s)) →
        A_plus μB pos normal x₀ = A ∧
        F_pull ≤ F_EB w K A ∧
        -- Strictly star-shaped equality forces uniform G_loc ≡ w everywhere!
        ([Measure.IsOpenPosMeasure μB] →
          Continuous G_loc → Continuous pos → Continuous normal →
          Dense {s : B | 0 < inner ℝ (pos s - x₀) (normal s)} →
          F_pull = F_EB w K A → ∀ s : B, G_loc s = w)) := by
  -- Step 1: (i) Hadamard–Kendall identity from flatEnergy_hasDerivAt_one + hHadamard
  have hHK : ∀ x₀ : R2, F_pull ^ 2 / (2 * K) =
      ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB := by
    intro x₀
    have h1 := flatEnergy_hasDerivAt_one E Ω x₀ d
    rw [hK_eq, ENNReal.toReal_ofReal hK.le] at h1
    have heq := h1.unique (hHadamard x₀)
    have hF_sq : F_pull ^ 2 / (2 * K) = (1 / 2) * d ^ 2 * K := by
      rw [hFd]; field_simp [hK.ne']
    linarith
  refine ⟨hHK, ?_, ?_⟩
  · -- (ii) Uniform G_loc ≡ w ⇒ F_pull = F_EB w K A
    intro hGw
    have h1 := hHK 0
    simp_rw [hGw, integral_const_mul] at h1
    have h2 : ∫ s : B, inner ℝ (pos s - 0) (normal s) ∂μB = 2 * A := by linarith [hdiv 0]
    rw [h2] at h1
    have hsq : F_pull ^ 2 = 4 * w * K * A := by
      have := congrArg (fun z => 2 * K * z) h1
      field_simp [hK.ne'] at this
      linarith
    unfold F_EB
    rw [← hsq, Real.sqrt_sq hF]
  · -- (iii) Pinned ceiling & star-shaped collapse & strictly star-shaped rigidity
    intro hGw_le hint_pos
    have hle_each : ∀ x₀ : R2, F_pull ≤ √(4 * w * K * A_plus μB pos normal x₀) := by
      intro x₀
      have h1 := hHK x₀
      have hle_int : ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB ≤
          w * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB := by
        rw [← integral_const_mul]
        refine integral_mono (hint_G x₀) ((hint_pos x₀).const_mul w) fun s => ?_
        have h1' : inner ℝ (pos s - x₀) (normal s) ≤ max (inner ℝ (pos s - x₀) (normal s)) 0 :=
          le_max_left _ _
        have h2' : G_loc s * inner ℝ (pos s - x₀) (normal s) ≤
            G_loc s * max (inner ℝ (pos s - x₀) (normal s)) 0 :=
          mul_le_mul_of_nonneg_left h1' (hG_nn s)
        have h3' : G_loc s * max (inner ℝ (pos s - x₀) (normal s)) 0 ≤
            w * max (inner ℝ (pos s - x₀) (normal s)) 0 :=
          mul_le_mul_of_nonneg_right (hGw_le s) (le_max_right _ _)
        exact h2'.trans h3'
      have hsq : F_pull ^ 2 ≤ 4 * w * K * A_plus μB pos normal x₀ := by
        unfold A_plus
        have h2 : F_pull ^ 2 / (2 * K) ≤ 2 * w * ((1 / 2) * ∫ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 ∂μB) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
        have hcancel : 2 * K * (F_pull ^ 2 / (2 * K)) = F_pull ^ 2 := by field_simp [hK.ne']
        linarith
      exact (Real.le_sqrt hF (by
        have hAp_nn : 0 ≤ A_plus μB pos normal x₀ :=
          mul_nonneg (by norm_num) (integral_nonneg fun s => le_max_right _ _)
        positivity)).mpr hsq
    refine ⟨le_ciInf hle_each, fun x₀ hstar => ?_⟩
    have hAplus_eq : A_plus μB pos normal x₀ = A := by
      unfold A_plus
      have hmax : ∀ s : B, max (inner ℝ (pos s - x₀) (normal s)) 0 = inner ℝ (pos s - x₀) (normal s) :=
        fun s => max_eq_left (hstar s)
      simp_rw [hmax]
      exact hdiv x₀
    have hF_le_EB : F_pull ≤ F_EB w K A := by
      have h := hle_each x₀
      rwa [hAplus_eq] at h
    refine ⟨hAplus_eq, hF_le_EB, fun hGc hpc hnc hdense hFeq => ?_⟩
    -- Equality forces ∫ (w - G_loc s) * (pos s - x₀) · normal s = 0
    have hdef_zero : ∫ s : B, (w - G_loc s) * inner ℝ (pos s - x₀) (normal s) ∂μB = 0 := by
      have h1 := hHK x₀
      have hsq : F_pull ^ 2 = 4 * w * K * A := by
        rw [hFeq]; unfold F_EB; exact Real.sq_sqrt (by positivity)
      have h2 : ∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w * A := by
        rw [← h1, hsq]; field_simp [hK.ne']; ring
      have h3 : ∫ s : B, w * inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * w * A := by
        have hA2 : ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = 2 * A := by linarith [hdiv x₀]
        rw [integral_const_mul, hA2]; ring
      have hsub : (fun s : B => (w - G_loc s) * inner ℝ (pos s - x₀) (normal s)) =
          fun s => w * inner ℝ (pos s - x₀) (normal s) - G_loc s * inner ℝ (pos s - x₀) (normal s) := by
        ext s; ring
      rw [hsub, integral_sub ((hint_geom x₀).const_mul w) (hint_G x₀), h3, h2, sub_self]
    -- Continuous nonnegative integrand with zero integral vanishes everywhere on OpenPosMeasure!
    let ψ : B → ℝ := fun s => (w - G_loc s) * inner ℝ (pos s - x₀) (normal s)
    have hψ_cont : Continuous ψ :=
      (continuous_const.sub hGc).mul ((hpc.sub continuous_const).inner hnc)
    have hψ_nn : ∀ s : B, 0 ≤ ψ s := fun s =>
      mul_nonneg (sub_nonneg.mpr (hGw_le s)) (hstar s)
    have hψ_int : Integrable ψ μB := by
      have hsub : ψ = fun s => w * inner ℝ (pos s - x₀) (normal s) -
          G_loc s * inner ℝ (pos s - x₀) (normal s) := by ext s; unfold ψ; ring
      rw [hsub]
      exact ((hint_geom x₀).const_mul w).sub (hint_G x₀)
    have hψ_ae : ψ =ᵐ[μB] 0 :=
      (integral_eq_zero_iff_of_nonneg hψ_nn hψ_int).mp hdef_zero
    have hψ_zero : ∀ s : B, ψ s = 0 := fun s => by
      by_contra hne
      have hpos : 0 < ψ s := lt_of_le_of_ne (hψ_nn s) (Ne.symm hne)
      let U : Set B := {t : B | 0 < ψ t}
      have hU_open : IsOpen U := isOpen_lt continuous_const hψ_cont
      have hU_pos : 0 < μB U := hU_open.measure_pos μB ⟨s, hpos⟩
      have hU_zero : μB U = 0 := by
        have hsub : U ⊆ {t : B | ψ t ≠ 0} := fun t ht => ne_of_gt ht
        exact measure_mono_null hsub (ae_iff.mp hψ_ae)
      exact hU_pos.ne' hU_zero
    -- On the dense set {s | 0 < (pos s - x₀)·normal s}, G_loc s = w; extend by continuity!
    have hG_dense : ∀ s ∈ {t : B | 0 < inner ℝ (pos t - x₀) (normal t)}, G_loc s = w := by
      intro s hs
      have h0 := hψ_zero s
      have hsub0 : w - G_loc s = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hs)
      linarith
    intro s
    have hclosed : IsClosed {t : B | G_loc t = w} := isClosed_eq hGc continuous_const
    have hsub : closure {t : B | 0 < inner ℝ (pos t - x₀) (normal t)} ⊆ {t : B | G_loc t = w} :=
      hclosed.closure_subset_iff.mpr hG_dense
    exact hsub (hdense.closure_eq ▸ Set.mem_univ s)

/-- Axisymmetric electrostatic energy of a concentric multi-ring punch (optional central disk
in $[0, a_0]$ with radial charge $\mu_{\mathrm{in}}$, plus outer rings in $[b, a]$ with radial
charge $\mu_{\mathrm{out}}$) under the area-preserving outward flow $r \mapsto \sqrt{r^2 + \lambda}$
on the outer rings while keeping the central disk fixed. -/
noncomputable def multiRingEnergy (a₀ b a : ℝ) (μ_in μ_out : Measure ℝ) (lam : ℝ) : ENNReal :=
  (∫⁻ r₁ in Set.Icc 0 a₀, ∫⁻ r₂ in Set.Icc 0 a₀, G_axiENN r₁ r₂ ∂μ_in ∂μ_in) +
  (∫⁻ r₁ in Set.Icc 0 a₀, ∫⁻ r₂ in Set.Icc b a,
    G_axiENN r₁ (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_in) +
  (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc 0 a₀,
    G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) r₂ ∂μ_in ∂μ_out) +
  (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc b a,
    G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_out)

/-- **Theorem 2(b) — Concentric Multi-Ring Area-Preserving Energy Drop:**
For any concentric multi-ring union $\Omega = D_{a_0} \cup \Omega_{\mathrm{out}}$ with
optional central disk $D_{a_0}$ ($0 \le a_0 < b$) and outer rings $\Omega_{\mathrm{out}} \subseteq [b, a]$
($0 < b < a$) carrying positive finite radial charge $\mu_{\mathrm{out}}([b, a]) > 0$ (for the
stiffness part $K = E^*/I$, normalized to unit total mass $\mu_{\mathrm{in}}([0,a_0]) + \mu_{\mathrm{out}}([b,a]) = 1$)
and finite initial axisymmetric energy $I(0) < \infty$:
1. Shifting the outer rings outward by the area-preserving map $r \mapsto \sqrt{r^2 + \lambda}$
   while fixing $D_{a_0}$ strictly lowers the axisymmetric energy at a uniform positive linear rate:
   $I(\lambda) + \lambda c_0 \le I(0)$ and $I(\lambda) < I(0)$ for all $\lambda \in (0, 1]$.
2. Consequently, any differentiable stiffness curve $K(\lambda)$ satisfying the package's
   ring-capacity normalization $K(0) = E^* / I_{\mathbb{R}}(0)$ (since `G_axi` already incorporates
   the $1/\pi$ factor, matching `K_ring = E* / I`) and the Thomson variational lower bound
   $K(\lambda) \ge E^* / I_{\mathbb{R}}(\lambda)$ on $(0, 1]$ has strictly positive
   derivative $K'(0) > 0$ (hence $\neg \mathrm{HasDerivAt}\ K\ 0\ 0$). -/
theorem thm_2b_multi_ring_energy_drop {a₀ b a E : ℝ}
    (ha₀ : 0 ≤ a₀) (hab : a₀ < b) (hba : b < a) (hE : 0 < E)
    (μ_in μ_out : Measure ℝ)
    (hm_pos : 0 < μ_out (Set.Icc b a)) (hm_fin : μ_out (Set.Icc b a) ≠ ⊤)
    (hI0_fin : multiRingEnergy a₀ b a μ_in μ_out 0 < ⊤) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ 1 →
        multiRingEnergy a₀ b a μ_in μ_out lam + ENNReal.ofReal (lam * c₀) ≤
          multiRingEnergy a₀ b a μ_in μ_out 0 ∧
        multiRingEnergy a₀ b a μ_in μ_out lam < multiRingEnergy a₀ b a μ_in μ_out 0) ∧
      (∀ (K : ℝ → ℝ) (K' : ℝ),
        0 < (multiRingEnergy a₀ b a μ_in μ_out 0).toReal →
        K 0 = E / (multiRingEnergy a₀ b a μ_in μ_out 0).toReal →
        (∀ lam : ℝ, 0 < lam → lam ≤ 1 →
          0 < (multiRingEnergy a₀ b a μ_in μ_out lam).toReal ∧
          E / (multiRingEnergy a₀ b a μ_in μ_out lam).toReal ≤ K lam) →
        HasDerivAt K K' 0 →
        0 < K' ∧ ¬ HasDerivAt K 0 0) := by
  have hb : 0 < b := lt_of_le_of_lt ha₀ hab
  have ha : 0 < a := lt_trans hb hba
  have hm_r_pos : 0 < b ^ 2 / a ^ 2 := by positivity
  have hm_r_lt1 : b ^ 2 / a ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos ha)]; nlinarith
  have hKE_pos : 0 < ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2) :=
    sub_pos.mpr (ellipticE_lt_ellipticK hm_r_pos hm_r_lt1)
  set α : ℝ := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
      (Real.pi ^ 2 * (a ^ 2 + 1) * Real.sqrt (a ^ 2 + 1))
  have hα : 0 < α := by unfold α; positivity
  set m : ℝ := (μ_out (Set.Icc b a)).toReal
  have hm : 0 < m := ENNReal.toReal_pos hm_pos.ne' hm_fin
  set c₀ : ℝ := α * m ^ 2
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  -- Helper: G_axiENN r₁ (√(r₂² + lam)) ≤ G_axiENN r₁ r₂ for 0 ≤ r₁ < r₂ and lam > 0
  have hIO_le : ∀ r₁ r₂ lam : ℝ, 0 ≤ r₁ → r₁ < r₂ → 0 < lam →
      G_axiENN r₁ (Real.sqrt (r₂ ^ 2 + lam)) ≤ G_axiENN r₁ r₂ := by
    intro r₁ r₂ lam hr₁ h12 hlam
    have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ h12
    have hR₂_gt : r₂ < Real.sqrt (r₂ ^ 2 + lam) := by
      conv_lhs => rw [← Real.sqrt_sq hr₂.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg r₂) (lt_add_of_pos_right _ hlam)
    have hlt' : r₁ < Real.sqrt (r₂ ^ 2 + lam) := lt_trans h12 hR₂_gt
    unfold G_axiENN
    rw [ite_eq_right hlt'.ne, ite_eq_right h12.ne, min_eq_left hlt'.le, min_eq_left h12.le,
      max_eq_right hlt'.le, max_eq_right h12.le]
    by_cases hr₁_pos : 0 < r₁
    · rw [ite_eq_left hr₁_pos, ite_eq_left hr₁_pos]
      exact ENNReal.ofReal_le_ofReal (G_axi_strict_drop_fixed_inner hr₁ h12 hlam).le
    · rw [ite_eq_right hr₁_pos, ite_eq_right hr₁_pos]
  have hG_symm : ∀ x y : ℝ, G_axiENN x y = G_axiENN y x := fun x y => by
    unfold G_axiENN
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), min_comm, max_comm]
  have hdrop_all : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      multiRingEnergy a₀ b a μ_in μ_out lam + ENNReal.ofReal (lam * c₀) ≤
        multiRingEnergy a₀ b a μ_in μ_out 0 ∧
      multiRingEnergy a₀ b a μ_in μ_out lam < multiRingEnergy a₀ b a μ_in μ_out 0 := by
    intro lam hlam hlam1
    -- Block 2 (inner-outer) drops
    have hB2 : (∫⁻ r₁ in Set.Icc 0 a₀, ∫⁻ r₂ in Set.Icc b a,
          G_axiENN r₁ (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_in) ≤
        (∫⁻ r₁ in Set.Icc 0 a₀, ∫⁻ r₂ in Set.Icc b a,
          G_axiENN r₁ (Real.sqrt (r₂ ^ 2 + 0)) ∂μ_out ∂μ_in) := by
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₁ hr₁ => ?_)
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₂ hr₂ => ?_)
      rw [add_zero, Real.sqrt_sq (lt_of_lt_of_le hb hr₂.1).le]
      exact hIO_le r₁ r₂ lam hr₁.1 (lt_of_le_of_lt hr₁.2 (lt_of_lt_of_le hab hr₂.1)) hlam
    -- Block 3 (outer-inner) drops by symmetry
    have hB3 : (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc 0 a₀,
          G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) r₂ ∂μ_in ∂μ_out) ≤
        (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc 0 a₀,
          G_axiENN (Real.sqrt (r₁ ^ 2 + 0)) r₂ ∂μ_in ∂μ_out) := by
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₁ hr₁ => ?_)
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₂ hr₂ => ?_)
      rw [add_zero, Real.sqrt_sq (lt_of_lt_of_le hb hr₁.1).le, hG_symm, hG_symm r₁ r₂]
      exact hIO_le r₂ r₁ lam hr₂.1 (lt_of_le_of_lt hr₂.2 (lt_of_lt_of_le hab hr₁.1)) hlam
    -- Block 4 (outer-outer) drops by at least lam * c₀ via G_axiENN_flow_uniform_decrease!
    have hB4 : (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc b a,
          G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_out) +
          ENNReal.ofReal (lam * c₀) ≤
        (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc b a,
          G_axiENN (Real.sqrt (r₁ ^ 2 + 0)) (Real.sqrt (r₂ ^ 2 + 0)) ∂μ_out ∂μ_out) := by
      have hconst_outer :
          (∫⁻ _r₁ in Set.Icc b a, (ENNReal.ofReal (lam * α) * μ_out (Set.Icc b a)) ∂μ_out) =
          ENNReal.ofReal (lam * c₀) := by
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal hm_fin,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold c₀ m; ring
      rw [← hconst_outer, ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₁ hr₁ => ?_)
      rw [← setLIntegral_const (μ := μ_out) (s := Set.Icc b a),
        ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₂ hr₂ => ?_)
      simp only [add_zero]
      rw [Real.sqrt_sq (lt_of_lt_of_le hb hr₁.1).le,
        Real.sqrt_sq (lt_of_lt_of_le hb hr₂.1).le]
      have hdec := G_axiENN_flow_uniform_decrease hb hba hlam hr₁ hr₂
      have hα_le : α ≤ (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
          (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam)) := by
        unfold α
        apply div_le_div_of_nonneg_left hKE_pos.le (by positivity)
        have h1 : a ^ 2 + lam ≤ a ^ 2 + 1 := by linarith
        have h2 : Real.sqrt (a ^ 2 + lam) ≤ Real.sqrt (a ^ 2 + 1) := Real.sqrt_le_sqrt h1
        have h3 : (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam) ≤ (a ^ 2 + 1) * Real.sqrt (a ^ 2 + 1) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        nlinarith [sq_nonneg Real.pi]
      refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hα_le hlam.le))) hdec
    have hsum : multiRingEnergy a₀ b a μ_in μ_out lam + ENNReal.ofReal (lam * c₀) ≤
        multiRingEnergy a₀ b a μ_in μ_out 0 := by
      unfold multiRingEnergy
      rw [add_assoc (a := _ + _ + _)]
      exact add_le_add (add_le_add (add_le_add le_rfl hB2) hB3) hB4
    have hstrict : multiRingEnergy a₀ b a μ_in μ_out lam < multiRingEnergy a₀ b a μ_in μ_out 0 := by
      have hpos_lc : 0 < ENNReal.ofReal (lam * c₀) := ENNReal.ofReal_pos.mpr (mul_pos hlam hc₀)
      have hlam_ne : multiRingEnergy a₀ b a μ_in μ_out lam ≠ ⊤ :=
        ne_top_of_le_ne_top hI0_fin.ne (le_trans le_self_add hsum)
      exact lt_of_lt_of_le (ENNReal.lt_add_right hlam_ne hpos_lc.ne') hsum
    exact ⟨hsum, hstrict⟩
  refine ⟨c₀, hc₀, hdrop_all, ?_⟩
  intro K K' hI0_pos hK0 hKlam hderiv
  set I0 : ℝ := (multiRingEnergy a₀ b a μ_in μ_out 0).toReal
  have hslope_ge : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      E * c₀ / I0 ^ 2 ≤ (K lam - K 0) / lam := by
    intro lam ⟨hlam, hlam1⟩
    obtain ⟨hsum_drop, _⟩ := hdrop_all lam hlam hlam1.le
    obtain ⟨hIl_pos, hKl_ge⟩ := hKlam lam hlam hlam1.le
    set Il : ℝ := (multiRingEnergy a₀ b a μ_in μ_out lam).toReal
    have hl_ne : multiRingEnergy a₀ b a μ_in μ_out lam ≠ ⊤ :=
      ne_top_of_le_ne_top hI0_fin.ne (le_trans le_self_add hsum_drop)
    have hIl_add : Il + lam * c₀ ≤ I0 := by
      have h1 := ENNReal.toReal_mono hI0_fin.ne hsum_drop
      rw [ENNReal.toReal_add hl_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_pos hlam hc₀).le] at h1
      exact h1
    have hIl_le_I0 : Il ≤ I0 := by linarith [mul_pos hlam hc₀]
    have hdiff_ge : E * (lam * c₀) / (Il * I0) ≤ K lam - K 0 := by
      have h1 : E / Il - E / I0 ≤ K lam - K 0 := by linarith
      have h2 : E / Il - E / I0 = E * (I0 - Il) / (Il * I0) := by
        field_simp [hIl_pos.ne', hI0_pos.ne']
      have h3 : E * (lam * c₀) / (Il * I0) ≤ E * (I0 - Il) / (Il * I0) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hdiv_l : E * c₀ / (Il * I0) ≤ (K lam - K 0) / lam := by
      have h1 := div_le_div_of_nonneg_right hdiff_ge hlam.le
      have h2 : E * (lam * c₀) / (Il * I0) / lam = E * c₀ / (Il * I0) := by
        field_simp [hlam.ne', hIl_pos.ne', hI0_pos.ne']
      linarith
    have hden_le : Il * I0 ≤ I0 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hIl_le_I0 hI0_pos.le
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le) hdiv_l
  have htend : Tendsto (fun lam : ℝ => (K lam - K 0) / lam) (𝓝[>] (0 : ℝ)) (𝓝 K') := by
    have h1 := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using h1
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hge : E * c₀ / I0 ^ 2 ≤ K' :=
    ge_of_tendsto htend (Filter.mem_of_superset hmem hslope_ge)
  have hK'_pos : 0 < K' := lt_of_lt_of_le (by positivity) hge
  exact ⟨hK'_pos, fun h0 => hK'_pos.ne' (hderiv.unique h0)⟩

/-- **Unconditional Thomson Lower Bound & Positive Outer-Ring Charge for the Actual Flow
`outerRingFlow x₀ b lam '' Ω` (ZERO assumed Thomson bound, ZERO assumed outer mass!):**
For any bounded open radially symmetric set $\Omega$ about $x_0$ with outer-ring decomposition
$0 \le a_0 < b < a$, derives from `CoulombDualEstimate`, `FractionalSobolevData`, `RieszHalfSpace`,
`PatchInput Ω`, and uniqueness of the equilibrium measure on `closure Ω`:
1. Strict positivity of outer charge `0 < μ_out (Set.Icc b a)`;
2. Exact initial identity `(K_varENN E (outerRingFlow x₀ b 0 '' Ω)).toReal = E / (multiRingEnergy ... 0).toReal`;
3. Thomson lower bound `E / (multiRingEnergy ... lam).toReal ≤ (K_varENN E (outerRingFlow x₀ b lam '' Ω)).toReal`
   for EVERY $\lambda \in (0, 1]$! -/
theorem outerRingFlow_thomson_and_mass {E : ℝ} {hE : 0 < E}
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (C : CoulombDualEstimate)
    {Ω : Set R2} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (P : PatchInput Ω)
    (huniq : ∀ μ₁ μ₂ : Measure R2,
      IsProbabilityMeasure μ₁ → μ₁ (closure Ω)ᶜ = 0 → planarEnergy μ₁ = planarInf (closure Ω) →
      IsProbabilityMeasure μ₂ → μ₂ (closure Ω)ᶜ = 0 → planarEnergy μ₂ = planarInf (closure Ω) →
      μ₁ = μ₂)
    {x₀ : R2} (hrad : ∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω))
    {a₀ b a : ℝ} (ha₀ : 0 ≤ a₀) (hab : a₀ < b) (hba : b < a)
    (hcent : a₀ = 0 ∨ Metric.ball x₀ a₀ ⊆ Ω)
    (hsub : Ω ⊆ Metric.ball x₀ a₀ ∪ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a})
    (houter_ne : (Ω ∩ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a}).Nonempty) :
    ∃ (μ_in μ_out : Measure ℝ),
      0 < μ_out (Set.Icc b a) ∧ μ_out (Set.Icc b a) ≠ ⊤ ∧
      multiRingEnergy a₀ b a μ_in μ_out 0 < ⊤ ∧
      0 < (multiRingEnergy a₀ b a μ_in μ_out 0).toReal ∧
      (K_varENN E (outerRingFlow x₀ b 0 '' Ω)).toReal =
        E / (multiRingEnergy a₀ b a μ_in μ_out 0).toReal ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ 1 →
        0 < (multiRingEnergy a₀ b a μ_in μ_out lam).toReal ∧
        E / (multiRingEnergy a₀ b a μ_in μ_out lam).toReal ≤
          (K_varENN E (outerRingFlow x₀ b lam '' Ω)).toReal) := by
  have hb : 0 < b := lt_of_le_of_lt ha₀ hab
  have ha : 0 < a := lt_trans hb hba
  obtain ⟨μ, hμ_prob, hμ_abs, hμ_inf, _, _, hK0_pos, hK0_eq, hK0_var, _⟩ :=
    equilibrium_reaction hE C P
  have hμ_vol : μ ≪ volume :=
    hμ_abs.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hI0_pos : 0 < (planarEnergy μ).toReal := by
    by_contra hle; push Not at hle
    have h0 : (planarEnergy μ).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, div_zero] at hK0_eq; linarith
  have hI0_fin : planarEnergy μ < ⊤ := (ENNReal.toReal_pos_iff.mp hI0_pos).2
  -- Center everything at 0: Ω₀ := (· - x₀) '' Ω, μ₀ := μ.map (· - x₀)
  let Ω₀ : Set R2 := (fun x : R2 => x - x₀) '' Ω
  let μ₀ : Measure R2 := μ.map (fun x : R2 => x - x₀)
  have hm_sub : Measurable (fun x : R2 => x - x₀) := measurable_id.sub measurable_const
  have hm_add : Measurable (fun y : R2 => y + x₀) := measurable_id.add measurable_const
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by unfold μ₀; rw [Measure.map_apply hm_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ₀_vol : μ₀ ≪ volume := by
    intro s hs
    have hts := toMeasurable volume s
    have h1 : volume (toMeasurable volume s) = 0 := by rwa [measure_toMeasurable]
    apply le_bot_iff.mp
    calc μ₀ s ≤ μ₀ (toMeasurable volume s) := measure_mono (subset_toMeasurable volume s)
      _ = μ ((fun x : R2 => x - x₀) ⁻¹' toMeasurable volume s) :=
          Measure.map_apply hm_sub (measurableSet_toMeasurable volume s)
      _ = 0 := hμ_vol (by
          rw [(measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
            (MeasurableEquiv.subRight x₀).measurableEmbedding]
          exact h1)
  have hμ₀_abs : μ₀ ≪ volume.restrict Ω₀ := by
    intro s hs
    set ts := toMeasurable (volume.restrict Ω₀) s
    have hts_m : MeasurableSet ts := measurableSet_toMeasurable _ _
    have hvol0 : volume (ts ∩ Ω₀) = 0 := by
      have h1 : (volume.restrict Ω₀) ts = 0 := by rw [measure_toMeasurable]; exact hs
      rwa [Measure.restrict_apply hts_m] at h1
    apply le_bot_iff.mp
    calc μ₀ s ≤ μ₀ ts := measure_mono (subset_toMeasurable _ _)
      _ = μ ((fun x : R2 => x - x₀) ⁻¹' ts) := Measure.map_apply hm_sub hts_m
      _ = 0 := by
          apply hμ_abs
          rw [Measure.restrict_apply (hm_sub hts_m)]
          have hpre : ((fun x : R2 => x - x₀) ⁻¹' ts) ∩ Ω =
              (fun x : R2 => x - x₀) ⁻¹' (ts ∩ Ω₀) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Ω₀, Set.mem_image]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ⟨x, h2, rfl⟩⟩,
                   fun ⟨h1, y, hy, hyx⟩ => ⟨h1, (sub_left_inj.mp hyx) ▸ hy⟩⟩
          rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
            (MeasurableEquiv.subRight x₀).measurableEmbedding]
          exact hvol0
  have hμ₀_energy : planarEnergy μ₀ = planarEnergy μ := by
    unfold planarEnergy μ₀
    rw [lintegral_map (Radial.potential_meas _) hm_sub]
    refine lintegral_congr fun x => ?_
    rw [lintegral_map (Radial.kernel_at _) hm_sub]
    refine lintegral_congr fun y => ?_
    simp only [planarKernel, show (x - x₀) - (y - x₀) = x - y by abel]
  -- Rotation invariance of μ₀ from uniqueness of the equilibrium measure on closure Ω!
  have hμ₀_rot : ∀ θ : ℝ, μ₀.map (rot2Equiv θ) = μ₀ := by
    intro θ
    let Tθ : R2 → R2 := fun x => x₀ + rot2Equiv θ (x - x₀)
    have hm_Tθ : Measurable Tθ := measurable_const.add ((rot2Equiv θ).continuous.measurable.comp hm_sub)
    let μ_rot : Measure R2 := μ.map Tθ
    have hμrot_prob : IsProbabilityMeasure μ_rot :=
      ⟨by unfold μ_rot; rw [Measure.map_apply hm_Tθ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hTθ_cl : Tθ ⁻¹' (closure Ω)ᶜ = (closure Ω)ᶜ := by
      let H : R2 ≃ₜ R2 :=
        ((Homeomorph.subRight x₀).trans (rot2Equiv θ).toHomeomorph).trans (Homeomorph.addRight x₀)
      have hH_eq : ∀ x, H x = Tθ x := fun x => by simp [H, Tθ, add_comm]
      have hH_Ω : H ⁻¹' Ω = Ω := by
        ext x; simp only [Set.mem_preimage, hH_eq]
        refine hrad (x₀ + rot2Equiv θ (x - x₀)) x ?_
        rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
      have hcl_pre : H ⁻¹' closure Ω = closure Ω := by rw [H.preimage_closure, hH_Ω]
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff]
      rw [← hH_eq x]; exact not_congr (Set.ext_iff.mp hcl_pre x)
    have hμ_cl0 : μ (closure Ω)ᶜ = 0 := by
      apply hμ_abs
      rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet]
      have hsub_e : (closure Ω)ᶜ ∩ Ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (subset_closure h.2)
      rw [hsub_e, measure_empty]
    have hμrot_cl0 : μ_rot (closure Ω)ᶜ = 0 := by
      unfold μ_rot; rw [Measure.map_apply hm_Tθ isClosed_closure.isOpen_compl.measurableSet, hTθ_cl, hμ_cl0]
    have hμrot_en : planarEnergy μ_rot = planarInf (closure Ω) := by
      rw [← hμ_inf]
      unfold planarEnergy μ_rot
      rw [lintegral_map (Radial.potential_meas _) hm_Tθ]
      refine lintegral_congr fun x => ?_
      rw [lintegral_map (Radial.kernel_at _) hm_Tθ]
      refine lintegral_congr fun y => ?_
      unfold planarKernel Tθ
      have hsub_eq : (x₀ + rot2Equiv θ (x - x₀)) - (x₀ + rot2Equiv θ (y - x₀)) =
          rot2Equiv θ (x - y) := by
        rw [add_sub_add_left_eq_sub, ← map_sub, show (x - x₀) - (y - x₀) = x - y by abel]
      rw [hsub_eq, LinearIsometryEquiv.norm_map]
    have heq_μ : μ_rot = μ := huniq μ_rot μ hμrot_prob hμrot_cl0 hμrot_en hμ_prob hμ_cl0 hμ_inf
    have hcomp : μ₀.map (rot2Equiv θ) = μ_rot.map (fun x : R2 => x - x₀) := by
      unfold μ₀ μ_rot
      rw [Measure.map_map (rot2Equiv θ).continuous.measurable hm_sub,
        Measure.map_map hm_sub hm_Tθ]
      congr 1; ext x; simp [Tθ]
    rw [hcomp, heq_μ]
  -- Define radial pushforward ν := μ₀.map (‖·‖), μ_in := ν.restrict [0, a₀], μ_out := ν.restrict [b, a]!
  let ν : Measure ℝ := μ₀.map (fun x : R2 => ‖x‖)
  let μ_in : Measure ℝ := ν.restrict (Set.Icc 0 a₀)
  let μ_out : Measure ℝ := ν.restrict (Set.Icc b a)
  have hΩ₀_sub : Ω₀ ⊆ Metric.ball (0 : R2) a₀ ∪ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} := by
    rintro y ⟨x, hxΩ, rfl⟩
    rcases hsub hxΩ with h1 | h2
    · exact Or.inl (by simpa [Metric.mem_ball, dist_eq_norm] using h1)
    · exact Or.inr h2
  have hΩ₀_open : IsOpen Ω₀ := (Homeomorph.subRight x₀).isOpenMap Ω hopen
  have hμ₀_supp : ∀ᵐ y ∂μ₀, y ∈ Metric.ball (0 : R2) a₀ ∪ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} :=
    ((ae_restrict_mem hΩ₀_open.measurableSet).mono
      fun _ hy => hΩ₀_sub hy).filter_mono hμ₀_abs.ae_le
  -- Prove 0 < μ_out (Set.Icc b a) UNCONDITIONALLY via disk_potential_unique_and_kelvin!
  have hm_out_pos : 0 < μ_out (Set.Icc b a) := by
    by_contra hle; push Not at hle
    have h0 : μ_out (Set.Icc b a) = 0 := le_antisymm hle bot_le
    have hμ₀_out0 : μ₀ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} = 0 := by
      have hm_out : MeasurableSet {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const)
      have hsub_pre : {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} ⊆ (fun y : R2 => ‖y‖) ⁻¹' Set.Icc b a :=
        fun y ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
      have hν0 : ν (Set.Icc b a) = 0 := by
        simpa [μ_out, Measure.restrict_apply measurableSet_Icc] using h0
      rw [Measure.map_apply continuous_norm.measurable measurableSet_Icc] at hν0
      exact measure_mono_null hsub_pre hν0
    -- Therefore μ is supported on Metric.ball x₀ a₀!
    have hμ_in_ball : μ (Metric.ball x₀ a₀)ᶜ = 0 := by
      have hμ₀_ball : μ₀ (Metric.ball (0 : R2) a₀)ᶜ = 0 := by
        have hsub_c : (Metric.ball (0 : R2) a₀)ᶜ ⊆
            (Metric.ball (0 : R2) a₀ ∪ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a})ᶜ ∪ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a} := by
          intro y hy; by_cases h2 : y ∈ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a}
          · exact Or.inr h2
          · exact Or.inl fun h => h.elim hy h2
        exact measure_mono_null hsub_c (measure_union_null (ae_iff.mp hμ₀_supp) hμ₀_out0)
      have hpre : (fun x : R2 => x - x₀) ⁻¹' (Metric.ball (0 : R2) a₀)ᶜ = (Metric.ball x₀ a₀)ᶜ := by
        ext x; simp [Metric.mem_ball, dist_eq_norm]
      have := Measure.map_apply (μ := μ) hm_sub (s := (Metric.ball (0 : R2) a₀)ᶜ)
        Metric.isOpen_ball.isClosed_compl.measurableSet
      rw [hpre] at this
      exact this.symm.trans hμ₀_ball
    rcases hcent with rfl | hball_sub
    · -- a₀ = 0: ball x₀ 0 = ∅, contradicting IsProbabilityMeasure μ!
      simp only [Metric.ball_zero, Set.compl_empty, measure_univ] at hμ_in_ball
      exact one_ne_zero hμ_in_ball
    · -- 0 < a₀ and ball x₀ a₀ ⊆ Ω: Thomson gives K_varENN E Ω ≤ 2 E a₀, contradicting Kelvin on outer part!
      have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀ (fun h0 => by
        rw [← h0, Metric.ball_zero, Set.compl_empty, measure_univ] at hμ_in_ball
        exact one_ne_zero hμ_in_ball)
      have hμ_ball_abs : μ ≪ volume.restrict (Metric.ball x₀ a₀) := by
        intro s hs
        set ts := toMeasurable (volume.restrict (Metric.ball x₀ a₀)) s
        have hts_m : MeasurableSet ts := measurableSet_toMeasurable _ _
        have hvol0 : volume (ts ∩ Metric.ball x₀ a₀) = 0 := by
          have h1 : (volume.restrict (Metric.ball x₀ a₀)) ts = 0 := by rw [measure_toMeasurable]; exact hs
          rwa [Measure.restrict_apply hts_m] at h1
        have hsplit : s ⊆ (ts ∩ Metric.ball x₀ a₀) ∪ (Metric.ball x₀ a₀)ᶜ := fun x hx => by
          by_cases hb : x ∈ Metric.ball x₀ a₀
          · exact Or.inl ⟨subset_toMeasurable _ _ hx, hb⟩
          · exact Or.inr hb
        exact measure_mono_null hsplit (measure_union_null (hμ_vol hvol0) hμ_in_ball)
      have hthom := thomson_lower_bound_K_varENN hE C hμ_ball_abs hI0_fin hI0_pos
      have hK_disk : K_varENN E (Metric.ball x₀ a₀) = ENNReal.ofReal (2 * E * a₀) := by
        have htr : Metric.ball x₀ a₀ = (fun y => y + x₀) '' Metric.ball (0 : R2) a₀ := by
          ext x; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
          exact ⟨fun h => ⟨x - x₀, by simpa using h, by abel⟩,
                 fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
        rw [htr, K_varENN_translate, (disk_solution R hE ha₀_pos 1).1]
      rw [hK_disk, ← hK0_eq, ← hK0_var] at hthom
      have hK_ge : K_varENN E (Metric.ball x₀ a₀) ≤ K_varENN E Ω := by
        unfold K_varENN; apply mul_le_mul_of_nonneg_left _ bot_le
        refine le_iInf fun f => le_iInf fun hfm => le_iInf fun hflp => le_iInf fun hge => ?_
        exact iInf_le_of_le f (iInf_le_of_le hfm (iInf_le_of_le hflp (iInf_le _
          (ae_restrict_of_ae_restrict_of_subset hball_sub hge))))
      have hK_eq_disk : K_varENN E Ω = ENNReal.ofReal (2 * E * a₀) :=
        le_antisymm hthom (hK_disk ▸ hK_ge)
      obtain ⟨w, hwm, hwlp, hw01, hw1, hweq⟩ := capacity_attained_nonneg_le_one D hbdd
      obtain ⟨v_D, _, _, _, hkelvin, huniq_D⟩ := disk_potential_unique_and_kelvin hE ha₀_pos R
      let w₀ : R2 → ℝ := fun y => w (y + x₀)
      have hw₀_fin : FiniteField w₀ := by
        have hw_fin : FiniteField w := by
          refine ⟨hwm, hwlp, ?_⟩
          have hlt : U_elENN E w < ⊤ := by
            have : 2 * U_elENN E w < ⊤ := by rw [hweq, hK_eq_disk]; exact ENNReal.ofReal_lt_top
            by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top (by norm_num)] at this
            exact lt_irrefl ⊤ this
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [U_elENN, U_gagENN, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlt
          exact lt_irrefl ⊤ hlt
        exact (translation_motion x₀).finite hw_fin
      have hw₀_ge_ball : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : R2) a₀), 1 ≤ w₀ y := by
        apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        filter_upwards [(measurePreserving_add_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
          ((ae_restrict_iff' hopen.measurableSet).mp (hw1.mono fun _ h => h.ge))] with y hy hyb
        exact hy (hball_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hyb))
      have hw₀_en : 2 * U_elENN E w₀ = ENNReal.ofReal (2 * E * a₀) := by
        have hrew : w₀ = fun y => w (y - (-x₀)) := by ext y; simp [w₀, sub_neg_eq_add]
        rw [hrew, U_elENN_translate_comp, hweq, hK_eq_disk]
      have hw₀_eq_vD : w₀ =ᵐ[volume] v_D := huniq_D w₀ hw₀_fin hw₀_ge_ball hw₀_en
      -- Contradiction on the nonempty open outer set U_out := Ω₀ ∩ {b < ‖y‖ < a} ⊆ (closedBall 0 a₀)ᶜ!
      let U_out : Set R2 := Ω₀ ∩ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a}
      have hUout_open : IsOpen U_out :=
        ((Homeomorph.subRight x₀).isOpenMap Ω hopen).inter
          ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      have hUout_ne : U_out.Nonempty := by
        obtain ⟨x, hxΩ, hx1, hx2⟩ := houter_ne
        exact ⟨x - x₀, ⟨x, hxΩ, rfl⟩, hx1, hx2⟩
      have hUout_sub_ext : U_out ⊆ (Metric.closedBall (0 : R2) a₀)ᶜ := fun y hy => by
        simpa [Metric.mem_closedBall, dist_zero_right] using lt_trans hab hy.2.1
      have hw₀_eq1_out : ∀ᵐ y ∂volume.restrict U_out, w₀ y = 1 := by
        apply (ae_restrict_iff' hUout_open.measurableSet).mpr
        filter_upwards [(measurePreserving_add_right (volume : Measure R2) x₀).quasiMeasurePreserving.ae
          ((ae_restrict_iff' hopen.measurableSet).mp hw1)] with y hy hyU
        obtain ⟨x, hxΩ, hxy⟩ := hyU.1
        have : y + x₀ = x := by rw [← hxy, sub_add_cancel]
        exact hy (this ▸ hxΩ)
      have hw₀_lt1_out : ∀ᵐ y ∂volume.restrict U_out, w₀ y < 1 := by
        filter_upwards [ae_restrict_of_ae hw₀_eq_vD,
          ae_restrict_of_ae_restrict_of_subset hUout_sub_ext hkelvin] with y hy1 hy2
        rw [hy1]; exact hy2.2
      have hfalse : ∀ᵐ y ∂volume.restrict U_out, False := by
        filter_upwards [hw₀_eq1_out, hw₀_lt1_out] with y h1 h2; linarith
      have hvol0 : volume U_out = 0 := by
        have h0 := ae_iff.mp hfalse; simpa [Measure.restrict_apply_univ] using h0
      exact (hUout_open.measure_pos volume hUout_ne).ne' hvol0
  have hm_out_fin : μ_out (Set.Icc b a) ≠ ⊤ := measure_ne_top _ _
  -- Compute planarEnergy (μ₀.map (outerRingFlow 0 b lam)) = π * multiRingEnergy a₀ b a μ_in μ_out lam for ALL lam ≥ 0!
  have hE_flow : ∀ lam : ℝ, 0 ≤ lam →
      let μ_lam : Measure R2 := μ₀.map (outerRingFlow 0 b lam)
      IsProbabilityMeasure μ_lam ∧
      μ_lam ≪ volume.restrict (outerRingFlow 0 b lam '' Ω₀) ∧
      planarEnergy μ_lam = ENNReal.ofReal Real.pi * multiRingEnergy a₀ b a μ_in μ_out lam := by
    intro lam hlam μ_lam
    have hm_F : Measurable (outerRingFlow 0 b lam) := outerRingFlow_measurable 0 b lam
    have hprob_lam : IsProbabilityMeasure μ_lam :=
      ⟨by unfold μ_lam; rw [Measure.map_apply hm_F MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hvol_lam : μ_lam ≪ volume := by
      intro s hs
      set ts := toMeasurable volume s
      have hvol0 : volume ts = 0 := by rw [measure_toMeasurable]; exact hs
      apply le_bot_iff.mp
      calc μ_lam s ≤ μ_lam ts := measure_mono (subset_toMeasurable volume s)
        _ = μ₀ (outerRingFlow 0 b lam ⁻¹' ts) := Measure.map_apply hm_F (measurableSet_toMeasurable volume s)
        _ = 0 := hμ₀_vol (outerRingFlow_zero_preimage_null hb hlam hvol0)
    have habs_lam : μ_lam ≪ volume.restrict (outerRingFlow 0 b lam '' Ω₀) := by
      intro s hs
      set ts := toMeasurable (volume.restrict (outerRingFlow 0 b lam '' Ω₀)) s
      have hts_m : MeasurableSet ts := measurableSet_toMeasurable _ _
      have hvol0 : volume (ts ∩ (outerRingFlow 0 b lam '' Ω₀)) = 0 := by
        have h1 : (volume.restrict (outerRingFlow 0 b lam '' Ω₀)) ts = 0 := by
          rw [measure_toMeasurable]; exact hs
        rwa [Measure.restrict_apply hts_m] at h1
      apply le_bot_iff.mp
      calc μ_lam s ≤ μ_lam ts := measure_mono (subset_toMeasurable _ _)
        _ = μ₀ (outerRingFlow 0 b lam ⁻¹' ts) := Measure.map_apply hm_F hts_m
        _ = 0 := by
            apply hμ₀_abs
            rw [Measure.restrict_apply (hm_F hts_m)]
            have hsub_pre : (outerRingFlow 0 b lam ⁻¹' ts) ∩ Ω₀ ⊆
                outerRingFlow 0 b lam ⁻¹' (ts ∩ (outerRingFlow 0 b lam '' Ω₀)) :=
              fun x ⟨hx1, hx2⟩ => ⟨hx1, ⟨x, hx2, rfl⟩⟩
            exact measure_mono_null hsub_pre (outerRingFlow_zero_preimage_null hb hlam hvol0)
    -- Rotation invariance of μ_lam!
    have hrot_lam : ∀ θ : ℝ, μ_lam.map (rot2Equiv θ) = μ_lam := fun θ => by
      unfold μ_lam
      rw [Measure.map_map (rot2Equiv θ).continuous.measurable hm_F]
      have hcomm : (rot2Equiv θ ∘ outerRingFlow 0 b lam) = (outerRingFlow 0 b lam ∘ rot2Equiv θ) :=
        funext fun x => (outerRingFlow_zero_rot b lam θ x).symm
      rw [hcomm, ← Measure.map_map hm_F (rot2Equiv θ).continuous.measurable, hμ₀_rot θ]
    have hpos_lam : ∀ᵐ x ∂μ_lam, 0 < ‖x‖ := by
      rw [ae_iff]
      have h0 : {x : R2 | ¬ (0 < ‖x‖)} = {0} := by ext x; simp
      rw [h0]; exact hvol_lam (measure_singleton 0)
    -- Apply Radial.radial_potential to compute planarEnergy μ_lam = π * ringEnergyENN (μ_lam.map ‖·‖)!
    have hpot_eq : planarEnergy μ_lam = ENNReal.ofReal Real.pi * ringEnergyENN (μ_lam.map (fun y : R2 => ‖y‖)) := by
      unfold planarEnergy ringEnergyENN
      have hpot_m : Measurable (fun r : ℝ => ∫⁻ s : ℝ, G_axiENN r s ∂(μ_lam.map (fun y : R2 => ‖y‖))) :=
        measurable_G_axiENN.lintegral_prod_right'
      have hm_mul : Measurable (fun r : ℝ => ENNReal.ofReal Real.pi * ∫⁻ s : ℝ, G_axiENN r s ∂(μ_lam.map (fun y : R2 => ‖y‖))) :=
        measurable_const.mul hpot_m
      rw [← lintegral_const_mul _ hpot_m, lintegral_map hm_mul continuous_norm.measurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hpos_lam] with x hx
      exact Radial.radial_potential hpos_lam hvol_lam hrot_lam hx
    -- Identify ringEnergyENN (μ_lam.map ‖·‖) = multiRingEnergy a₀ b a μ_in μ_out lam!
    have hring_eq : ringEnergyENN (μ_lam.map (fun y : R2 => ‖y‖)) =
        multiRingEnergy a₀ b a μ_in μ_out lam := by
      let φ_r : ℝ → ℝ := fun r => if b < r then Real.sqrt (r ^ 2 + lam) else r
      have hm_φ : Measurable φ_r :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (((measurable_id.pow_const 2).add measurable_const).sqrt) measurable_id
      have hnorm_map : μ_lam.map (fun y : R2 => ‖y‖) = ν.map φ_r := by
        unfold μ_lam ν
        rw [Measure.map_map continuous_norm.measurable hm_F,
          Measure.map_map hm_φ continuous_norm.measurable]
        congr 1; ext x; dsimp only [Function.comp_def, outerRingFlow, φ_r]
        simp only [sub_zero, zero_add]
        split_ifs with h
        · have hx_pos : 0 < ‖x‖ := lt_trans hb h
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']
        · rfl
      have hν_decomp : ν = μ_in + μ_out := by
        have hdisj : Disjoint (Set.Icc 0 a₀) (Set.Icc b a) :=
          Set.disjoint_left.mpr fun r h1 h2 => not_lt_of_ge h1.2 (lt_of_lt_of_le hab h2.1)
        have h1 := (Measure.restrict_union hdisj measurableSet_Icc (μ := ν)).symm
        have h2 : ν.restrict (Set.Icc 0 a₀ ∪ Set.Icc b a) = ν := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          rw [ae_iff]
          change ν (Set.Icc 0 a₀ ∪ Set.Icc b a)ᶜ = 0
          unfold ν
          rw [Measure.map_apply continuous_norm.measurable
            (measurableSet_Icc.union measurableSet_Icc).compl]
          have hsub_c : ((fun y : R2 => ‖y‖) ⁻¹' (Set.Icc 0 a₀ ∪ Set.Icc b a)ᶜ) ⊆
              (Metric.ball (0 : R2) a₀ ∪ {y : R2 | b < ‖y‖ ∧ ‖y‖ < a})ᶜ := by
            intro y hy hmem; apply hy
            rcases hmem with h1 | h2
            · exact Or.inl ⟨norm_nonneg _, (by simpa [Metric.mem_ball, dist_zero_right] using h1 : ‖y‖ < a₀).le⟩
            · exact Or.inr ⟨h2.1.le, h2.2.le⟩
          exact measure_mono_null hsub_c (ae_iff.mp hμ₀_supp)
        rw [← h2, h1]
      have hmap_sum : ν.map φ_r = μ_in.map φ_r + μ_out.map φ_r := by
        rw [hν_decomp, Measure.map_add _ _ hm_φ]
      have hφ_in : μ_in.map φ_r = μ_in := by
        have hae_id : φ_r =ᵐ[μ_in] id := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          simp [φ_r, ite_eq_right (not_lt.mpr (hr.2.trans hab.le))]
        rw [Measure.map_congr hae_id, Measure.map_id]
      have hφ_out : μ_out.map φ_r = μ_out.map (fun r => Real.sqrt (r ^ 2 + lam)) := by
        have hae_out : φ_r =ᵐ[μ_out] fun r => Real.sqrt (r ^ 2 + lam) := by
          -- μ_out({b}) = 0 since μ₀(sphere 0 b) = 0!
          have hnb : ∀ᵐ r ∂μ_out, b < r := by
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              (show ∀ᵐ r ∂μ_out, r ≠ b by
                rw [ae_iff]; simp only [not_not, Set.setOf_eq_eq_singleton]
                have hle : μ_out {b} ≤ ν {b} := Measure.restrict_apply_le _ _
                have hνb : ν {b} = 0 := by
                  rw [Measure.map_apply continuous_norm.measurable (measurableSet_singleton b)]
                  have hsp : (fun y : R2 => ‖y‖) ⁻¹' {b} = Metric.sphere (0 : R2) b := by
                    ext y; simp [Metric.mem_sphere, dist_zero_right]
                  rw [hsp]; exact hμ₀_vol (Measure.addHaar_sphere volume (0 : R2) b)
                exact le_antisymm (hle.trans hνb.le) bot_le)] with r hr hne
            exact lt_of_le_of_ne hr.1 hne.symm
          filter_upwards [hnb] with r hr
          simp [φ_r, ite_eq_left hr]
        exact Measure.map_congr hae_out
      have hG_m1 : ∀ x : ℝ, Measurable (fun y : ℝ => G_axiENN x y) := fun x =>
        measurable_G_axiENN.comp (measurable_const.prodMk measurable_id)
      have hG_m2 : ∀ σ : Measure ℝ, [SFinite σ] → Measurable (fun x : ℝ => ∫⁻ y, G_axiENN x y ∂σ) :=
        fun σ _ => measurable_G_axiENN.lintegral_prod_right'
      have hm_sqrt : Measurable (fun r : ℝ => Real.sqrt (r ^ 2 + lam)) :=
        ((measurable_id.pow_const 2).add measurable_const).sqrt
      have hr_in : μ_in.restrict (Set.Icc 0 a₀) = μ_in := Measure.restrict_restrict_of_subset Subset.rfl
      have hr_out : μ_out.restrict (Set.Icc b a) = μ_out := Measure.restrict_restrict_of_subset Subset.rfl
      unfold ringEnergyENN multiRingEnergy
      rw [hnorm_map, hmap_sum, hφ_in, hφ_out, hr_in, hr_out]
      have hinner_add : ∀ x : ℝ, (∫⁻ y, G_axiENN x y ∂(μ_in + μ_out.map (fun r => Real.sqrt (r ^ 2 + lam)))) =
          (∫⁻ y, G_axiENN x y ∂μ_in) +
          (∫⁻ y, G_axiENN x (Real.sqrt (y ^ 2 + lam)) ∂μ_out) := fun x => by
        rw [lintegral_add_measure, lintegral_map (hG_m1 x) hm_sqrt]
      simp_rw [hinner_add]
      have hm_out_pot : Measurable (fun x : ℝ => ∫⁻ y : ℝ, G_axiENN x (Real.sqrt (y ^ 2 + lam)) ∂μ_out) :=
        (measurable_G_axiENN.comp (measurable_fst.prodMk (hm_sqrt.comp measurable_snd))).lintegral_prod_right'
      rw [lintegral_add_measure,
        lintegral_add_left (hG_m2 μ_in),
        lintegral_add_left (hG_m2 μ_in),
        lintegral_map (hG_m2 μ_in) hm_sqrt,
        lintegral_map hm_out_pot hm_sqrt]
      ring
    exact ⟨hprob_lam, habs_lam, hpot_eq.trans (by rw [hring_eq])⟩
  -- Deduce initial energy finiteness/positivity, K(0) = E/I(0), and Thomson bound for all lam ∈ (0, 1]!
  have h0_flow := hE_flow 0 le_rfl
  have hμ₀_id : μ₀.map (outerRingFlow 0 b 0) = μ₀ := by
    have : outerRingFlow 0 b 0 = id := funext (outerRingFlow_zero 0 hb)
    rw [this, Measure.map_id]
  have hI0_eq : planarEnergy μ = ENNReal.ofReal Real.pi * multiRingEnergy a₀ b a μ_in μ_out 0 := by
    have := h0_flow.2.2; rwa [hμ₀_id, hμ₀_energy] at this
  have hMR0_fin : multiRingEnergy a₀ b a μ_in μ_out 0 < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'] at hI0_eq
    exact hI0_fin.ne hI0_eq
  have hMR0_pos : 0 < (multiRingEnergy a₀ b a μ_in μ_out 0).toReal := by
    have hreal := congrArg ENNReal.toReal hI0_eq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
    nlinarith [Real.pi_pos]
  have hK0_id : (K_varENN E (outerRingFlow x₀ b 0 '' Ω)).toReal =
      E / (multiRingEnergy a₀ b a μ_in μ_out 0).toReal := by
    have him0 : outerRingFlow x₀ b 0 '' Ω = Ω := by
      have : outerRingFlow x₀ b 0 = id := funext (outerRingFlow_zero x₀ hb)
      rw [this, Set.image_id]
    rw [him0, hK0_var, ENNReal.toReal_ofReal hK0_pos.le, hK0_eq]
    have hreal := congrArg ENNReal.toReal hI0_eq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
    rw [hreal]; field_simp [Real.pi_ne_zero, hMR0_pos.ne']
  -- Obtain drop theorem to control finiteness for lam ∈ (0, 1]
  obtain ⟨_, _, hdrop_all, _⟩ := thm_2b_multi_ring_energy_drop ha₀ hab hba hE μ_in μ_out hm_out_pos hm_out_fin hMR0_fin
  refine ⟨μ_in, μ_out, hm_out_pos, hm_out_fin, hMR0_fin, hMR0_pos, hK0_id, fun lam hlam hlam1 => ?_⟩
  have hlam_flow := hE_flow lam hlam.le
  have hMRl_fin : multiRingEnergy a₀ b a μ_in μ_out lam < ⊤ :=
    lt_trans (hdrop_all lam hlam hlam1).2 hMR0_fin
  have hMRl_pos : 0 < (multiRingEnergy a₀ b a μ_in μ_out lam).toReal := by
    -- Outer-outer block on [b, a] × [b, a] has G_axiENN ≥ c_lb > 0 and μ_out([b, a]) > 0!
    have hne0 : multiRingEnergy a₀ b a μ_in μ_out lam ≠ 0 := by
      intro h0
      have houter0 : (∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc b a,
            G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_out) = 0 := by
        unfold multiRingEnergy at h0
        exact le_antisymm (le_trans le_add_self h0.le) bot_le
      -- Every pair r₁, r₂ ∈ [b, a] has √(rᵢ² + lam) ∈ (0, √(a² + 1)], so G_axiENN ≥ 1 / (π * √(a² + 1)) > 0!
      set R_max : ℝ := Real.sqrt (a ^ 2 + 1)
      have hRmax_pos : 0 < R_max := Real.sqrt_pos.mpr (by positivity)
      have hlb : ∀ r₁ ∈ Set.Icc b a, ∀ r₂ ∈ Set.Icc b a,
          ENNReal.ofReal (1 / (Real.pi * R_max)) ≤
            G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) (Real.sqrt (r₂ ^ 2 + lam)) := by
        intro r₁ hr₁ r₂ hr₂
        set s₁ := Real.sqrt (r₁ ^ 2 + lam)
        set s₂ := Real.sqrt (r₂ ^ 2 + lam)
        have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
        have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
        have hs₁_le : s₁ ≤ R_max := Real.sqrt_le_sqrt (by nlinarith [hr₁.1, hr₁.2])
        have hs₂_le : s₂ ≤ R_max := Real.sqrt_le_sqrt (by nlinarith [hr₂.1, hr₂.2])
        by_cases heq : s₁ = s₂
        · rw [heq, G_axiENN, ite_eq_left rfl]; exact le_top
        · unfold G_axiENN
          rw [ite_eq_right heq, ite_eq_left (lt_min hs₁_pos hs₂_pos)]
          apply ENNReal.ofReal_le_ofReal
          unfold G_axi
          have hm_nn : 0 ≤ (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 := by positivity
          have hm_lt1 : (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 < 1 := by
            rw [div_lt_one (sq_pos_of_pos (lt_max_of_lt_left hs₁_pos))]
            have hlt : min s₁ s₂ < max s₁ s₂ := min_lt_max.mpr heq
            nlinarith [lt_min hs₁_pos hs₂_pos]
          have hK_ge : Real.pi / 2 ≤ ellipticK ((min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2) := by
            unfold ellipticK
            have h1_sub : ∀ θ : ℝ, 0 < 1 - (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 * Real.sin θ ^ 2 := fun θ => by
              have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
              nlinarith [sq_nonneg (Real.sin θ), hm_nn, hm_lt1]
            have hcont_k : Continuous (fun θ : ℝ => (Real.sqrt (1 - (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 * Real.sin θ ^ 2))⁻¹) :=
              (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))).inv₀
                fun θ => (Real.sqrt_pos.mpr (h1_sub θ)).ne'
            have hmono_k := intervalIntegral.integral_mono_on (μ := volume)
              (by positivity : (0 : ℝ) ≤ Real.pi / 2) intervalIntegrable_const
              (hcont_k.intervalIntegrable 0 (Real.pi / 2)) fun θ _ => by
                have hpos_r : 0 < Real.sqrt (1 - (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 * Real.sin θ ^ 2) :=
                  Real.sqrt_pos.mpr (h1_sub θ)
                have hle1 : Real.sqrt (1 - (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 * Real.sin θ ^ 2) ≤ 1 :=
                  calc Real.sqrt (1 - (min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2 * Real.sin θ ^ 2)
                      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sin θ), hm_nn])
                    _ = 1 := Real.sqrt_one
                exact (one_le_inv₀ hpos_r).mpr hle1
            simpa [intervalIntegral.integral_const] using hmono_k
          have hmax_pos : 0 < max s₁ s₂ := lt_max_of_lt_left hs₁_pos
          have hmax_le : max s₁ s₂ ≤ R_max := max_le hs₁_le hs₂_le
          have h1 : (2 / (Real.pi ^ 2 * max s₁ s₂)) * (Real.pi / 2) ≤
              (2 / (Real.pi ^ 2 * max s₁ s₂)) * ellipticK ((min s₁ s₂) ^ 2 / (max s₁ s₂) ^ 2) :=
            mul_le_mul_of_nonneg_left hK_ge (by positivity)
          have h2 : (2 / (Real.pi ^ 2 * max s₁ s₂)) * (Real.pi / 2) = 1 / (Real.pi * max s₁ s₂) := by
            field_simp [Real.pi_ne_zero, hmax_pos.ne']
          have h3 : 1 / (Real.pi * R_max) ≤ 1 / (Real.pi * max s₁ s₂) :=
            one_div_le_one_div_of_le (mul_pos Real.pi_pos hmax_pos)
              (mul_le_mul_of_nonneg_left hmax_le Real.pi_pos.le)
          linarith
      have hge : ENNReal.ofReal (1 / (Real.pi * R_max)) * μ_out (Set.Icc b a) * μ_out (Set.Icc b a) ≤
          ∫⁻ r₁ in Set.Icc b a, ∫⁻ r₂ in Set.Icc b a,
            G_axiENN (Real.sqrt (r₁ ^ 2 + lam)) (Real.sqrt (r₂ ^ 2 + lam)) ∂μ_out ∂μ_out := by
        calc ENNReal.ofReal (1 / (Real.pi * R_max)) * μ_out (Set.Icc b a) * μ_out (Set.Icc b a)
            = ∫⁻ _r₁ in Set.Icc b a, (∫⁻ _r₂ in Set.Icc b a,
                ENNReal.ofReal (1 / (Real.pi * R_max)) ∂μ_out) ∂μ_out := by
              rw [setLIntegral_const, setLIntegral_const]
          _ ≤ _ := by
              refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₁ hr₁ => ?_)
              refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun r₂ hr₂ => ?_)
              exact hlb r₁ hr₁ r₂ hr₂
      rw [houter0] at hge
      have hpos_lhs : 0 < ENNReal.ofReal (1 / (Real.pi * R_max)) * μ_out (Set.Icc b a) * μ_out (Set.Icc b a) :=
        ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hm_out_pos.ne').ne' hm_out_pos.ne'
      exact (lt_of_lt_of_le hpos_lhs hge).false
    exact ENNReal.toReal_pos hne0 hMRl_fin.ne
  refine ⟨hMRl_pos, ?_⟩
  haveI := hlam_flow.1
  have hEn_fin : planarEnergy (μ₀.map (outerRingFlow 0 b lam)) < ⊤ := by
    rw [hlam_flow.2.2]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMRl_fin
  have hEn_pos : 0 < (planarEnergy (μ₀.map (outerRingFlow 0 b lam))).toReal := by
    rw [hlam_flow.2.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
    exact mul_pos Real.pi_pos hMRl_pos
  have hthom := thomson_lower_bound_K_varENN hE C hlam_flow.2.1 hEn_fin hEn_pos
  -- Translate K_varENN back from outerRingFlow 0 b lam '' Ω₀ to outerRingFlow x₀ b lam '' Ω!
  have him_shift : outerRingFlow x₀ b lam '' Ω = (fun y => y + x₀) '' (outerRingFlow 0 b lam '' Ω₀) := by
    ext z; simp only [Set.mem_image, Ω₀]
    constructor
    · rintro ⟨x, hxΩ, rfl⟩
      refine ⟨outerRingFlow 0 b lam (x - x₀), ⟨x - x₀, ⟨x, hxΩ, rfl⟩, rfl⟩, ?_⟩
      unfold outerRingFlow; simp only [sub_zero, zero_add]
      split_ifs <;> abel
    · rintro ⟨_, ⟨_, ⟨x, hxΩ, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hxΩ, ?_⟩
      unfold outerRingFlow; simp only [sub_zero, zero_add]
      split_ifs <;> abel
  have hK_eq_tr : K_varENN E (outerRingFlow x₀ b lam '' Ω) =
      K_varENN E (outerRingFlow 0 b lam '' Ω₀) := by
    rw [him_shift, K_varENN_translate]
  have hbdd_lam : Bornology.IsBounded (outerRingFlow x₀ b lam '' Ω) := by
    rw [Metric.isBounded_iff_subset_closedBall x₀]
    refine ⟨Real.sqrt (a ^ 2 + 1), ?_⟩
    rintro _ ⟨x, hxΩ, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    unfold outerRingFlow
    split_ifs with hgt
    · have hx_lt_a : ‖x - x₀‖ < a := by
        rcases hsub hxΩ with h1 | h2
        · have : ‖x - x₀‖ < a₀ := by simpa [Metric.mem_ball, dist_eq_norm] using h1
          linarith
        · exact h2.2
      have hx_pos : 0 < ‖x - x₀‖ := lt_trans hb hgt
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hx_pos.ne']
      exact Real.sqrt_le_sqrt (by nlinarith)
    · have hle_b : ‖x - x₀‖ ≤ b := le_of_not_gt hgt
      calc ‖x - x₀‖ ≤ b := hle_b
        _ ≤ a := hba.le
        _ = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
        _ ≤ Real.sqrt (a ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hK_ne_top : K_varENN E (outerRingFlow x₀ b lam '' Ω) ≠ ⊤ :=
    K_varENN_ne_top_of_isBounded hE hbdd_lam
  rw [← hK_eq_tr] at hthom
  have hreal := ENNReal.toReal_mono hK_ne_top hthom
  rw [ENNReal.toReal_ofReal (by positivity), hlam_flow.2.2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le] at hreal
  have hsimp : Real.pi * E / (Real.pi * (multiRingEnergy a₀ b a μ_in μ_out lam).toReal) =
      E / (multiRingEnergy a₀ b a μ_in μ_out lam).toReal := by
    field_simp [Real.pi_ne_zero, hMRl_pos.ne']
  rwa [hsimp] at hreal

/-- **Theorem 2(b)(ii) — Both Directions of Circular-Disk Serrin Rigidity (NON-VACUOUS, ZERO circularity!):**
1. **("If a disk"):** For any circular disk $D_a = B(x_0, a)$ ($a > 0$), at Kendall's pull-off load
   $F_{\mathrm{Kendall}}(a) = \sqrt{8\pi E^* w a^3}$, the shifted Galin density
   $\sigma(x) = \mathrm{Galin.load}\,a\,a\,(F_{\mathrm{Kendall}}/(2\pi))\,0\,0\,(x - x_0)$ IS the
   exact equilibrium contact pressure for the uniform flat-punch displacement $u_D$
   ($B_{\mathrm{el}}(u_D, \varphi) = \int \sigma\,\varphi$, $\int \sigma = F_{\mathrm{Kendall}}(a)$),
   with uniform edge stress-intensity factor $K_I(\mathbf{u}) = \sqrt{2 E^* w}$ and
   uniform local energy release rate $G_{\mathrm{loc}}(\mathbf{u}) = w$ for every $\mathbf{u} \in S^1$,
   $K_{\mathrm{var}}(D_a) = 2 E^* a$, and $F_{\mathrm{EB}}(w, 2 E^* a, \pi a^2) = F_{\mathrm{Kendall}}(a)$.
2. **("Only if a disk"):** For any nonempty bounded open set $\Omega$ with `RegularC1Boundary Ω`,
   given ONLY:
   - `FractionalSobolevData`, `RieszHalfSpace`, `CoulombDualEstimate`, `PatchInput Ω` + equilibrium uniqueness,
   - non-circular moving-plane symmetry `FallJarohsSymmetryInput Ω G_loc w`, and
   - the **non-vacuous** Hadamard shape derivative of the ACTUAL shifted stiffness
     $\lambda \mapsto (K_{\mathrm{var}}(\mathrm{outerRingFlow}\,x_0\,b\,\lambda '' \Omega))_{\mathbb{R}}$
     at the symmetry center $x_0$ with area preservation $\int v_n = 0$ (which NEVER mentions
     $G_{\mathrm{loc}} \equiv w$ or $K'(0) = 0$!),
   uniform $G_{\mathrm{loc}} \equiv w$ forces **$\Omega = B(x_0, a)$** (a single circular disk)! -/
theorem thm_2b_circular_disk_iff_uniform_G {B : Type*} [MeasurableSpace B]
    {E w : ℝ} {hE : 0 < E} (hw : 0 < w)
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (C : CoulombDualEstimate) :
    -- (1) "If a disk": every circular disk D_a has exact Galin equilibrium load & uniform G_loc ≡ w at F_Kendall(a)
    (∀ (x₀ : R2) (a : ℝ), 0 < a →
      let F_K := F_Kendall E w a
      let l := F_K / (2 * Real.pi)
      let σ : R2 → ℝ := fun x => Galin.load a (1 * a) l 0 0 (x - x₀)
      let K_I := F_K / (2 * Real.sqrt (Real.pi * a ^ 3))
      K_varENN E (Metric.ball x₀ a) = ENNReal.ofReal (2 * E * a) ∧
      F_EB w (2 * E * a) (Real.pi * a ^ 2) = F_K ∧
      (∃ u_D : R2 → ℝ, FiniteField u_D ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball x₀ a), u_D x = F_K / (2 * E * a)) ∧
        (∫ x : R2, σ x) = F_K ∧
        (∀ φ : R2 → ℝ, FiniteField φ → B_el E u_D φ = ∫ x : R2, σ x * φ x)) ∧
      (∀ u : R2, ‖u‖ = 1 →
        Tendsto (fun δ : ℝ => Real.sqrt (2 * Real.pi * δ) * σ (x₀ + (a - δ) • u))
          (𝓝[>] (0 : ℝ)) (𝓝 K_I)) ∧
      K_I ^ 2 / (2 * E) = w) ∧
    -- (2) "Only if a disk": uniform G_loc ≡ w on bounded C¹-regular open Ω forces Ω = B(x₀, a)
    (∀ (Ω : Set R2) (G_loc : B → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → RegularC1Boundary Ω →
      PatchInput Ω →
      (∀ μ₁ μ₂ : Measure R2,
        IsProbabilityMeasure μ₁ → μ₁ (closure Ω)ᶜ = 0 → planarEnergy μ₁ = planarInf (closure Ω) →
        IsProbabilityMeasure μ₂ → μ₂ (closure Ω)ᶜ = 0 → planarEnergy μ₂ = planarInf (closure Ω) →
        μ₁ = μ₂) →
      FallJarohsSymmetryInput Ω G_loc w →
      -- Non-vacuous Hadamard shape derivative of ACTUAL outer-ring flow at symmetry center x₀ ONLY:
      (∀ (x₀ : R2) (a₀ b a : ℝ),
        (∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω)) →
        0 ≤ a₀ → a₀ < b → b < a →
        (a₀ = 0 ∨ Metric.ball x₀ a₀ ⊆ Ω) →
        Ω ⊆ Metric.ball x₀ a₀ ∪ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a} →
        (Ω ∩ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a}).Nonempty →
        ∃ (μB : Measure B) (v_n : B → ℝ),
          (∫ s : B, v_n s ∂μB = 0) ∧
          HasDerivAt (fun lam : ℝ => (K_varENN E (outerRingFlow x₀ b lam '' Ω)).toReal)
            (2 * ∫ s : B, G_loc s * v_n s ∂μB) 0) →
      (∀ s : B, G_loc s = w) →
      ∃ (x₀ : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x₀ a) := by
  constructor
  · intro x₀ a ha F_K l σ K_I
    have htr : Metric.ball x₀ a = (fun y => y + x₀) '' Metric.ball (0 : R2) a := by
      ext x; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
      exact ⟨fun h => ⟨x - x₀, by simpa using h, by abel⟩,
             fun ⟨y, hy, hyx⟩ => by rw [← hyx, add_sub_cancel_right]; simpa using hy⟩
    have hK_disk : K_varENN E (Metric.ball x₀ a) = ENNReal.ofReal (2 * E * a) := by
      rw [htr, K_varENN_translate, (disk_solution R hE ha 1).1]
    have hFEB_eq : F_EB w (2 * E * a) (Real.pi * a ^ 2) = F_K := by
      unfold F_EB F_K F_Kendall; congr 1; ring
    obtain ⟨u_D, huD_fin, huD_tr, hint_σ, hweak_D, hlim_KI, hG_eq⟩ :=
      disk_equilibrium_load_and_G_loc hE hw ha
        (Real.sqrt_nonneg (8 * Real.pi * E * w * a ^ 3)) R x₀
    exact ⟨hK_disk, hFEB_eq, ⟨u_D, huD_fin, huD_tr, hint_σ, hweak_D⟩, hlim_KI, hG_eq rfl⟩
  · intro Ω G_loc hopen hbdd hne hC1 P huniq hFJ hHad_flow hGw
    obtain ⟨x₀, hrad⟩ := hFJ hGw
    obtain ⟨hreg, hx₀_fr, hfin_fr⟩ := radial_C1_boundary_properties hopen hbdd hC1 hrad
    rcases radial_open_disk_or_outer_rings hopen hbdd hne hreg hrad hx₀_fr hfin_fr with hdisk | hrings
    · obtain ⟨a, ha, hΩ⟩ := hdisk
      exact ⟨x₀, a, ha, hΩ⟩
    · exfalso
      obtain ⟨a₀, b, a, ha₀, hab, hba, hcent, hsub, houter_ne⟩ := hrings
      obtain ⟨μ_in, μ_out, hm_pos, hm_fin, hI0_fin, hI0_pos, hK0, hKlam⟩ :=
        outerRingFlow_thomson_and_mass D R C hopen hbdd P huniq hrad ha₀ hab hba hcent hsub houter_ne
      obtain ⟨μB, v_n, harea0, hderiv⟩ :=
        hHad_flow x₀ a₀ b a hrad ha₀ hab hba hcent hsub houter_ne
      have hK'0 : (2 : ℝ) * ∫ s : B, G_loc s * v_n s ∂μB = 0 := by
        simp_rw [hGw, integral_const_mul, harea0, mul_zero]
      rw [hK'0] at hderiv
      obtain ⟨_, _, _, hKthm⟩ := thm_2b_multi_ring_energy_drop ha₀ hab hba hE μ_in μ_out hm_pos hm_fin hI0_fin
      exact (hKthm _ 0 hI0_pos hK0 hKlam hderiv).2 hderiv

/-- **Theorem 2(b)(iii) — Assembled Strict Inequality for Every Non-Circular Strictly Star-Shaped
$C^1$-Regular Flat Punch (NON-VACUOUS, actual area `A = volume.real Ω`!):**
Combines `thm_2b_flat_punch_complete` (equality forces $G_{\mathrm{loc}} \equiv w$ everywhere) with
`thm_2b_circular_disk_iff_uniform_G` ($G_{\mathrm{loc}} \equiv w$ forces $\Omega = B(x_0, a)$)
to prove $F_{\mathrm{pull}} < F_{\mathrm{EB}}(w, K, |\Omega|)$ strictly for every non-circular
strictly star-shaped $C^1$-regular flat punch! -/
theorem thm_2b_strictly_star_shaped_strict {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B]
    {E w F_pull d : ℝ} {hE : 0 < E} (hw : 0 < w) (hF : 0 ≤ F_pull)
    (D : FractionalSobolevData E hE) (R : RieszHalfSpace) (C : CoulombDualEstimate)
    {Ω : Set R2} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hC1 : RegularC1Boundary Ω) (P : PatchInput Ω)
    (huniq : ∀ μ₁ μ₂ : Measure R2,
      IsProbabilityMeasure μ₁ → μ₁ (closure Ω)ᶜ = 0 → planarEnergy μ₁ = planarInf (closure Ω) →
      IsProbabilityMeasure μ₂ → μ₂ (closure Ω)ᶜ = 0 → planarEnergy μ₂ = planarInf (closure Ω) →
      μ₁ = μ₂)
    {K : ℝ} (hK : 0 < K) (hK_eq : K_varENN E Ω = ENNReal.ofReal K) (hFd : F_pull = K * (-d))
    (μB : Measure B) [Measure.IsOpenPosMeasure μB]
    (pos normal : B → R2) (G_loc : B → ℝ)
    (hGc : Continuous G_loc) (hpc : Continuous pos) (hnc : Continuous normal)
    (hG_nn : ∀ s : B, 0 ≤ G_loc s) (hG_le : ∀ s : B, G_loc s ≤ w)
    (hdiv : ∀ x₀ : R2, (1 / 2) * ∫ s : B, inner ℝ (pos s - x₀) (normal s) ∂μB = volume.real Ω)
    (hint_geom : ∀ x₀ : R2, Integrable (fun s : B => inner ℝ (pos s - x₀) (normal s)) μB)
    (hint_G : ∀ x₀ : R2, Integrable (fun s : B => G_loc s * inner ℝ (pos s - x₀) (normal s)) μB)
    (hint_pos : ∀ x₀ : R2, Integrable (fun s : B => max (inner ℝ (pos s - x₀) (normal s)) 0) μB)
    (hHadamard : ∀ x₀ : R2,
      HasDerivAt (flatEnergy E Ω x₀ d)
        (∫ s : B, G_loc s * inner ℝ (pos s - x₀) (normal s) ∂μB) 1)
    (x_star : R2) (hstar : ∀ s : B, 0 ≤ inner ℝ (pos s - x_star) (normal s))
    (hdense : Dense {s : B | 0 < inner ℝ (pos s - x_star) (normal s)})
    (hFJ : FallJarohsSymmetryInput Ω G_loc w)
    (hHad_flow : ∀ (x₀ : R2) (a₀ b a : ℝ),
      (∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω)) →
      0 ≤ a₀ → a₀ < b → b < a →
      (a₀ = 0 ∨ Metric.ball x₀ a₀ ⊆ Ω) →
      Ω ⊆ Metric.ball x₀ a₀ ∪ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a} →
      (Ω ∩ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a}).Nonempty →
      ∃ (μB_f : Measure B) (v_n : B → ℝ),
        (∫ s : B, v_n s ∂μB_f = 0) ∧
        HasDerivAt (fun lam : ℝ => (K_varENN E (outerRingFlow x₀ b lam '' Ω)).toReal)
          (2 * ∫ s : B, G_loc s * v_n s ∂μB_f) 0)
    (hnot_disk : ¬ ∃ (x₀ : R2) (a : ℝ), 0 < a ∧ Ω = Metric.ball x₀ a) :
    F_pull < F_EB w K (volume.real Ω) := by
  have hA_pos : 0 < volume.real Ω := by
    have hvol_pos : 0 < volume Ω := hopen.measure_pos volume hne
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
    have hvol_fin : volume Ω < ⊤ :=
      calc volume Ω ≤ volume (Metric.closedBall (0 : R2) R₀) := measure_mono hR₀
        _ ≤ volume (Metric.ball (0 : R2) (max R₀ 0 + 1)) :=
            measure_mono (Metric.closedBall_subset_ball (by linarith [le_max_left R₀ 0]))
        _ < ⊤ := by rw [volume_ball_R2 0 (by linarith [le_max_right R₀ 0])]; exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos hvol_pos.ne' hvol_fin.ne
  have h2b := thm_2b_flat_punch_complete hE hw hA_pos hF hK hK_eq hFd μB pos normal G_loc
    hG_nn hdiv hint_geom hint_G hHadamard
  have hstar_res := (h2b.2.2 hG_le hint_pos).2 x_star hstar
  apply lt_of_le_of_ne hstar_res.2.1
  intro heq
  have hGw : ∀ s : B, G_loc s = w := hstar_res.2.2 hGc hpc hnc hdense heq
  exact hnot_disk ((thm_2b_circular_disk_iff_uniform_G hw D R C).2 Ω G_loc hopen hbdd hne hC1
    P huniq hFJ hHad_flow hGw)

end Paper
end AdhesionContactLaw
