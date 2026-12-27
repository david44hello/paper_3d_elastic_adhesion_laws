-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PatchScaling
public import AdhesionContactLaw.Proofs.ConeEnergy
public import AdhesionContactLaw.Proofs.Theorem3Algebra
public import AdhesionContactLaw.Proofs.BoundedCapacity
public import AdhesionContactLaw.Paper.SharpJKR
public import AdhesionContactLaw.Paper.Sphere

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

namespace AdhesionContactLaw.Paper

/-- Theorem 3(a) with the printed definition by the dilation derivative.
No spatial derivative of the profile is used. The proof scales trace
competitors in both directions and differentiates their attained minimum.
This statement does not assert the Hadamard boundary representation. -/
theorem thm_3a_by_dilation {E α : ℝ} {hE : 0 < E} (hα : 0 < α)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    {Ω : Set R2} (ho : IsOpen Ω) (hp : 0 < volume Ω) (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤)
    (hn : ∀ x, 0 ≤ h x) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t^α*h x)
    (hU : 0 < (unrestrictedEnergy E Ω h).toReal) (w : ℝ) :
    let K := (K_varENN E Ω).toReal
    let U := (unrestrictedEnergy E Ω h).toReal
    let A := volume.real Ω
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let d₀ := ∫ x, h x ∂μ
      0 < K ∧ 0 ≤ d₀ ∧ 0 < α*K*d₀ + S_alpha α K U ∧
      ∀ d : ℝ, let F := K*(d₀-d)
               let πd := fun t : ℝ => patchPotential E w (t • Ω) h d
               let Δ := -deriv πd 1
               HasDerivAt πd (-Δ) 1 ∧
               (1+2*α)*U + α*F*d₀ + F^2/(2*K) + Δ = 2*w*A ∧
               B_alpha w α K A d₀ U - F =
                 ((F-S_alpha α K U)^2+2*K*Δ)/(2*(α*K*d₀+S_alpha α K U)) ∧
               (0 ≤ Δ → F ≤ B_alpha w α K A d₀ U ∧
                 (F = B_alpha w α K A d₀ U ↔ F = S_alpha α K U ∧ Δ = 0)) := by
  intro K U A
  obtain ⟨μ,hμ,hac,he,_,_,hk,_,hcap,_,_,u,hu,_,hval,_,hsol⟩ :=
    thm_2a_patch_decomposition D C hp P X h₂ hg
  let d₀ := ∫ x, h x ∂μ
  have hd : 0 ≤ d₀ := integral_nonneg hn
  have hk' : K = 2*U_el E (normalizedPotential μ) := by
    unfold K
    rw [hcap,ENNReal.toReal_ofReal hk.le]
  have hK : 0 < K := hk'.symm ▸ hk
  have hu' : U = U_el E u := by
    unfold U
    rw [← hval]
    rfl
  have hpos : 0 < U := hU
  have hden : 0 < α*K*d₀ + S_alpha α K U := by unfold S_alpha; positivity
  have hm (t : ℝ) : IsLeast (traceValues E Ω h t) (U+K/2*(t-d₀)^2) := by
    obtain ⟨_,_,hl,_,_,_,_,hE'⟩ := hsol t
    rw [hE'] at hl
    convert hl using 1
    rw [hu',← hk']
    change U_el E u + K/2*(t-d₀)^2 = U_el E u + (K*(d₀-t))^2/(2*K)
    field_simp
    ring
  refine ⟨μ,hμ,hac,he,hK,hd,hden,?_⟩
  intro d F πd Δ
  have hder := dilation_derivative hE hK hom ho hm w d
  have hq : (1+2*α)*U + α*F*d₀ + F^2/(2*K) + Δ = 2*w*A := by
    unfold Δ πd
    rw [hder.deriv]
    unfold F A
    ring
  refine ⟨?_,hq,thm3a_nonneg_square_deficit hα hK hpos hden hq,
    fun hs => thm3a_bound_and_equality hα hK hpos hden hs hq⟩
  unfold Δ
  rw [neg_neg]
  exact hder.differentiableAt.hasDerivAt

/-- Corollary 1 with the classical conical trace-energy curve supplied.
The zero-deficit condition is imposed only on the derivative of the
actual scaled-patch potential. It implies the quadratic. -/
theorem cone_stationarity {E w t a : ℝ} (hE : 0 < E) (hw : 0 < w)
    (ht : 0 < t) (ha : 0 < a)
    (hc : ∀ d : ℝ, IsLeast (traceValues E (Metric.ball (0:R2) a) (fun x => ‖x‖*t) d)
      (Real.pi^2/48*E*a^3*t^2+(2*E*a)/2*(d-Real.pi/4*a*t)^2)) (d : ℝ) :
    let F := 2*E*a*(Real.pi/4*a*t-d)
    deriv (fun s : ℝ => patchPotential E w (s • Metric.ball (0:R2) a) (fun x => ‖x‖*t) d) 1 = 0 ↔
      (F+Real.pi/2*E*a^2*t)^2 = 8*Real.pi*E*w*a^3 := by
  intro F
  have hom (s : ℝ) (hs : 0 < s) (x : R2) : ‖s • x‖*t = s^(1:ℝ)*(‖x‖*t) := by
    rw [norm_smul,Real.norm_of_nonneg hs.le,Real.rpow_one,mul_assoc]
  have hd := dilation_derivative hE (by positivity : 0 < 2*E*a) (h := fun x => ‖x‖*t)
    hom Metric.isOpen_ball hc w d
  rw [hd.deriv,measureReal_def,volume_ball_R2 _ ha.le,ENNReal.toReal_ofReal (by positivity),
    sub_eq_zero]
  exact (cor1_conical_jkr hE hw ht).1 a F ha

/-- Complete Corollary 1 (conical JKR pull-off, α = 1): combines the
actual scaled-patch dilation stationarity (`cone_stationarity`), the
thermodynamic force-displacement derivative `-F = dE/dd`, the exact
quadratic `(F + (π/2) E* a² tan θ)² = 8 π E* w a³`, the global pull-off
bound `F ≤ 54 w² / (π E* tan³ θ)`, exact attainment at
`a_* = 18 w / (π E* tan² θ)` with `F_* = (1/3) S_1(D_{a_*})`, and the
fixed-patch ceiling `B_1(D_a) = 4 w a / tan θ`.
The trace energy at all depths is derived from the nonadhesive
cone solution by `cone_trace_energy`. -/
theorem cor_1_conical_full {E w t : ℝ} (hE : 0 < E) (hw : 0 < w) (ht : 0 < t)
    (R : RieszHalfSpace) (L : LoveCone) :
    (∀ a : ℝ, 0 < a → ∀ d : ℝ,
      let F := 2*E*a*(Real.pi/4*a*t-d)
      HasDerivAt (fun d' => sInf (traceValues E (Metric.ball (0:R2) a) (fun x => ‖x‖*t) d')) (-F) d ∧
      (deriv (fun s : ℝ => patchPotential E w (s • Metric.ball (0:R2) a) (fun x => ‖x‖*t) d) 1 = 0 ↔
        (F+Real.pi/2*E*a^2*t)^2 = 8*Real.pi*E*w*a^3) ∧
      (deriv (fun s : ℝ => patchPotential E w (s • Metric.ball (0:R2) a) (fun x => ‖x‖*t) d) 1 = 0 →
        F ≤ 54*w^2/(Real.pi*E*t^3))) ∧
    (let a_opt := 18*w/(Real.pi*E*t^2)
     let F_opt := 54*w^2/(Real.pi*E*t^3)
     let d_opt := Real.pi/4*a_opt*t - F_opt/(2*E*a_opt)
     let K_opt := 2*E*a_opt
     let U_opt := Real.pi^2/48*E*a_opt^3*t^2
     0 < a_opt ∧
     2*E*a_opt*(Real.pi/4*a_opt*t - d_opt) = F_opt ∧
     deriv (fun s : ℝ => patchPotential E w (s • Metric.ball (0:R2) a_opt) (fun x => ‖x‖*t) d_opt) 1 = 0 ∧
     F_opt = (1/3)*S_alpha 1 K_opt U_opt) ∧
    (∀ a : ℝ, 0 < a →
      B_alpha w 1 (2*E*a) (Real.pi*a^2) (Real.pi/4*a*t) (Real.pi^2/48*E*a^3*t^2) = 4*w*a/t) := by
  have hc := fun (a : ℝ) (ha : 0 < a) => cone_trace_energy R L hE ha ht
  obtain ⟨_, hbound, ⟨ha_opt, hquad_opt, hF_opt⟩, hB1⟩ := cor1_conical_jkr hE hw ht
  refine ⟨?_, ?_, hB1⟩
  · intro a ha d
    dsimp only
    have hstat := cone_stationarity hE hw ht ha (hc a ha) d
    have hderiv : HasDerivAt
        (fun d' => sInf (traceValues E (Metric.ball (0:R2) a) (fun x => ‖x‖*t) d'))
        (-(2*E*a*(Real.pi/4*a*t - d))) d := by
      have hd := ((((hasDerivAt_id' d).sub_const (Real.pi/4*a*t)).pow 2).const_mul ((2*E*a)/2)).const_add
        (Real.pi^2/48*E*a^3*t^2)
      convert hd using 1
      · exact funext fun d' => (hc a ha d').csInf_eq
      · ring
    exact ⟨hderiv, hstat, fun h0 => hbound a _ ha (hstat.mp h0)⟩
  · dsimp only
    have hKpos : 0 < 2 * E * (18 * w / (Real.pi * E * t ^ 2)) := by positivity
    have hF_eq : 2 * E * (18 * w / (Real.pi * E * t ^ 2)) *
        (Real.pi / 4 * (18 * w / (Real.pi * E * t ^ 2)) * t -
          (Real.pi / 4 * (18 * w / (Real.pi * E * t ^ 2)) * t -
            54 * w ^ 2 / (Real.pi * E * t ^ 3) / (2 * E * (18 * w / (Real.pi * E * t ^ 2))))) =
        54 * w ^ 2 / (Real.pi * E * t ^ 3) := by
      have hne : 2 * E * (18 * w / (Real.pi * E * t ^ 2)) ≠ 0 := hKpos.ne'
      field_simp [hne]
      ring
    refine ⟨ha_opt, hF_eq, ?_, hF_opt⟩
    have hstat := cone_stationarity hE hw ht ha_opt (hc _ ha_opt)
      (Real.pi / 4 * (18 * w / (Real.pi * E * t ^ 2)) * t -
        54 * w ^ 2 / (Real.pi * E * t ^ 3) / (2 * E * (18 * w / (Real.pi * E * t ^ 2))))
    dsimp only at hstat
    rw [hstat, hF_eq]
    exact hquad_opt

/-- **Theorem 3(a) — $\alpha = 2$ Algebraic Scale/Modulus Invariance and Exact Sphere Equality:**
1. Proves algebraic scale invariance ($\lambda$-scaling) and modulus invariance ($c$-scaling) of
   `B_alpha w 2` on positive tuples `(K, A, d₀, U)`.
2. On a sphere $h(r) = r^2 / (2R)$ over a circular disk $D_a$ (given `RieszHalfSpace`), proves the
   exact stiffness $K = 2 E^* a$, roughness energy $U_{\mathrm{rough}} = 4 E^* a^5 / (45 R^2)$,
   and (with $d_0 = a^2/(3R)$, proved in `thm_3b_galin_ceiling` at $g = 1$) $2 K d_0 = S_2 = 4 E^* a^3 / (3R)$
   and exact equality $\mathcal{B}_2(D_a) = \frac{3}{2}\pi w R$.
See `thm_3a_hadamard_link` and `thm_3a_actual_B2_invariance` below for the Hadamard boundary-flux
link and the invariance on the actual variational functionals $K_{\mathrm{var}}(\lambda\Omega)$
and $U_{\mathrm{rough}}(\lambda\Omega)$. -/
theorem thm_3a_invariance_and_sphere {E w R a lam : ℝ} (hE : 0 < E) (_hw : 0 < w)
    (hR : 0 < R) (ha : 0 < a) (hlam : 0 < lam)
    (D_riesz : RieszHalfSpace) :
    -- (1) α = 2 uniform scale & modulus invariance on any positive-tuple (K, A, d₀, U)
    (∀ (K A d₀ U : ℝ), 0 < K → 0 < A → 0 ≤ d₀ → 0 < U →
      B_alpha w 2 (lam * K) (lam ^ 2 * A) (lam ^ 2 * d₀) (lam ^ 5 * U) =
        B_alpha w 2 K A d₀ U) ∧
    (∀ (c K A d₀ U : ℝ), 0 < c → 0 < K → 0 < A → 0 ≤ d₀ → 0 < U →
      B_alpha w 2 (c * K) A d₀ (c * U) = B_alpha w 2 K A d₀ U) ∧
    -- (2) Actual disk-sphere exact values and B_2 = (3/2) π w R
    (let Ω := Metric.ball (0 : R2) a
     let h := ellipsoidProfile R R
     let K := (K_varENN E Ω).toReal
     let A := volume.real Ω
     let d₀ := a ^ 2 / (3 * R)
     let U := (unrestrictedEnergy E Ω h).toReal
     K = 2 * E * a ∧ A = Real.pi * a ^ 2 ∧ U = 4 * E * a ^ 5 / (45 * R ^ 2) ∧
     2 * K * d₀ = 4 * E * a ^ 3 / (3 * R) ∧
     S_alpha 2 K U = 4 * E * a ^ 3 / (3 * R) ∧
     B_alpha w 2 K A d₀ U = (3 / 2) * Real.pi * w * R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A d₀ U hK hA hd₀ hU
    unfold B_alpha S_alpha
    have hS : √(2 * (1 + 2 * 2) * (lam * K) * (lam ^ 5 * U)) =
        lam ^ 3 * √(2 * (1 + 2 * 2) * K * U) := by
      have harg : 2 * (1 + 2 * 2) * (lam * K) * (lam ^ 5 * U) =
          (lam ^ 3) ^ 2 * (2 * (1 + 2 * 2) * K * U) := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hS]
    have hden : 2 * K * d₀ + √(2 * (1 + 2 * 2) * K * U) ≠ 0 := by positivity
    have hlam3 : lam ^ 3 ≠ 0 := by positivity
    calc 2 * w * (lam * K) * (lam ^ 2 * A) /
            (2 * (lam * K) * (lam ^ 2 * d₀) + lam ^ 3 * √(2 * (1 + 2 * 2) * K * U))
        = (lam ^ 3 * (2 * w * K * A)) /
            (lam ^ 3 * (2 * K * d₀ + √(2 * (1 + 2 * 2) * K * U))) := by ring
      _ = 2 * w * K * A / (2 * K * d₀ + √(2 * (1 + 2 * 2) * K * U)) :=
            mul_div_mul_left _ _ hlam3
  · intro c K A d₀ U hc hK hA hd₀ hU
    unfold B_alpha S_alpha
    have hS : √(2 * (1 + 2 * 2) * (c * K) * (c * U)) =
        c * √(2 * (1 + 2 * 2) * K * U) := by
      have harg : 2 * (1 + 2 * 2) * (c * K) * (c * U) =
          c ^ 2 * (2 * (1 + 2 * 2) * K * U) := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
    rw [hS]
    calc 2 * w * (c * K) * A / (2 * (c * K) * d₀ + c * √(2 * (1 + 2 * 2) * K * U))
        = (c * (2 * w * K * A)) / (c * (2 * K * d₀ + √(2 * (1 + 2 * 2) * K * U))) := by ring
      _ = 2 * w * K * A / (2 * K * d₀ + √(2 * (1 + 2 * 2) * K * U)) :=
            mul_div_mul_left _ _ hc.ne'
  · dsimp only
    obtain ⟨hK_enn, hU_enn, _⟩ := disk_solution D_riesz hE ha R
    have hK : (K_varENN E (Metric.ball (0 : R2) a)).toReal = 2 * E * a := by
      rw [hK_enn, ENNReal.toReal_ofReal (by positivity)]
    have hA : volume.real (Metric.ball (0 : R2) a) = Real.pi * a ^ 2 := by
      rw [measureReal_def, volume_ball_R2 0 ha.le, ENNReal.toReal_ofReal (by positivity)]
    have hU : (unrestrictedEnergy E (Metric.ball (0 : R2) a) (ellipsoidProfile R R)).toReal =
        4 * E * a ^ 5 / (45 * R ^ 2) := by
      rw [hU_enn, ENNReal.toReal_ofReal (by positivity)]
    obtain ⟨h2Kd, hS2, hB2⟩ := thm3a_sphere_exact (w := w) hE hR ha
    rw [hK, hA, hU]
    exact ⟨rfl, rfl, rfl, h2Kd, hS2, hB2⟩

/-- Boundary-flux specialization of Theorem 3(a): whenever the dilation derivative
equals the Hadamard boundary integral $\int G_{\mathrm{loc}}(x \cdot \hat{n})\,ds$
and the divergence theorem gives $\frac{1}{2}\int (x \cdot \hat{n})\,ds = A$,
all three paper regimes (i) $G_{\mathrm{loc}} \equiv w$, (ii) dilation-stationary,
and (iii) star-shaped with $G_{\mathrm{loc}} \le w$ satisfy $0 \le D_{\mathrm{dil}}$
(with $D_{\mathrm{dil}} = 0$ in cases (i)–(ii)). -/
theorem thm_3a_dilation_subcritical_regimes {B : Type*} [MeasurableSpace B]
    {w A : ℝ} (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hdiv : (1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = A)
    (hint_geom : Integrable (fun s : B => inner ℝ (pos s) (normal s)) μB)
    (hint_G : Integrable (fun s : B => G_loc s * inner ℝ (pos s) (normal s)) μB) :
    let D_dil := 2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB
    ((∀ s : B, G_loc s = w) → D_dil = 0) ∧
    ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w * A) → D_dil = 0) ∧
    ((∀ s : B, 0 ≤ inner ℝ (pos s) (normal s)) → (∀ s : B, G_loc s ≤ w) → 0 ≤ D_dil) := by
  intro D_dil
  have h2A : 2 * w * A = ∫ s : B, w * inner ℝ (pos s) (normal s) ∂μB := by
    have hA2 : ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = 2 * A := by linarith [hdiv]
    rw [integral_const_mul, hA2]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hGw
    unfold D_dil; rw [h2A]; simp [hGw]
  · intro hstat
    unfold D_dil; linarith
  · intro hstar hGw
    unfold D_dil
    rw [h2A, sub_nonneg]
    exact integral_mono hint_G (hint_geom.const_mul w) fun s =>
      mul_le_mul_of_nonneg_right (hGw s) (hstar s)

/-- **Theorem 3(a) — Hadamard Boundary-Flux Link:**
Equates the dilation-derivative deficit `Δ = -deriv (fun t => patchPotential E w (t • Ω) h d) 1`
in `thm_3a_by_dilation` with the boundary-flux deficit `2 w A - ∫ G_loc (x · n̂) dμB` whenever the
cited fixed-profile Hadamard boundary derivative holds, and directly deduces the pull-off ceiling
`F ≤ B_alpha w α K A d₀ U` in all three paper subcriticality regimes:
(i) uniform $G_{\mathrm{loc}} \equiv w$,
(ii) dilation-stationary $\int G_{\mathrm{loc}} (x \cdot \hat{n})\,d\mu_B = 2 w A$, and
(iii) star-shaped w.r.t. the origin with $G_{\mathrm{loc}} \le w$. -/
theorem thm_3a_hadamard_link {B : Type*} [MeasurableSpace B]
    {E α w : ℝ} {hE : 0 < E} (hα : 0 < α)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    {Ω : Set R2} (ho : IsOpen Ω) (hp : 0 < volume Ω) (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} (h₂ : MemLp h 2 (volume.restrict Ω)) (hg : gagliardoEnergyENN Ω h < ⊤)
    (hn : ∀ x, 0 ≤ h x) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x)
    (hU : 0 < (unrestrictedEnergy E Ω h).toReal)
    (d : ℝ) (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hdiv : (1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = volume.real Ω)
    (hint_geom : Integrable (fun s : B => inner ℝ (pos s) (normal s)) μB)
    (hint_G : Integrable (fun s : B => G_loc s * inner ℝ (pos s) (normal s)) μB)
    (hHadamard : HasDerivAt (fun t : ℝ => sInf (traceValues E (t • Ω) h d))
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1) :
    let K := (K_varENN E Ω).toReal
    let U := (unrestrictedEnergy E Ω h).toReal
    let A := volume.real Ω
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let d₀ := ∫ x, h x ∂μ
      let F := K * (d₀ - d)
      let Δ := -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1
      Δ = 2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
      ((∀ s : B, G_loc s = w) → Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w * A) →
        Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
      ((∀ s : B, 0 ≤ inner ℝ (pos s) (normal s)) → (∀ s : B, G_loc s ≤ w) →
        0 ≤ Δ ∧ F ≤ B_alpha w α K A d₀ U) := by
  intro K U A
  obtain ⟨μ, hμ, hac, he, _, _, _, hrest⟩ :=
    thm_3a_by_dilation hα D C ho hp P X h₂ hg hn hom hU w
  obtain ⟨_, _, _, hceil⟩ := hrest d
  refine ⟨μ, hμ, hac, he, ?_⟩
  dsimp only
  -- Compute deriv (fun t => patchPotential E w (t • Ω) h d) 1 directly from hHadamard!
  have hvol_deriv : HasDerivAt (fun t : ℝ => w * volume.real (t • Ω)) (2 * w * A) 1 := by
    have hd : HasDerivAt (fun t : ℝ => w * (t ^ 2 * A)) (2 * w * A) 1 := by
      have hsq := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).const_mul w
      convert hsq using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
      show Module.finrank ℝ R2 = 2 by simp [R2], ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hpi_deriv : HasDerivAt (fun t : ℝ => patchPotential E w (t • Ω) h d)
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) - 2 * w * A) 1 := by
    exact hHadamard.sub hvol_deriv
  have hΔ_eq : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 =
      2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB := by
    rw [hpi_deriv.deriv]; ring
  obtain ⟨hreg1, hreg2, hreg3⟩ :=
    thm_3a_dilation_subcritical_regimes (w := w) μB pos normal G_loc hdiv hint_geom hint_G
  refine ⟨hΔ_eq, ?_, ?_, ?_⟩
  · intro hGw
    have h0 : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 = 0 := by
      rw [hΔ_eq]; exact hreg1 hGw
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstat
    have h0 : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 = 0 := by
      rw [hΔ_eq]; exact hreg2 hstat
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstar hGw
    have hnn : 0 ≤ -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 := by
      rw [hΔ_eq]; exact hreg3 hstar hGw
    exact ⟨hnn, (hceil hnn).1⟩

/-- Modulus linearity of `U_elENN`: $U_{\mathrm{el}}(c E^*, v) = c U_{\mathrm{el}}(E^*, v)$. -/
theorem U_elENN_scale_E {E c : ℝ} (_hE : 0 < E) (hc : 0 < c) (v : R2 → ℝ) :
    U_elENN (c * E) v = ENNReal.ofReal c * U_elENN E v := by
  unfold U_elENN U_gagENN
  rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
  congr 2
  ring

private lemma ennreal_mul_iInf {ι : Sort*} {a : ENNReal} (ha0 : a ≠ 0) (haT : a ≠ ⊤)
    (f : ι → ENNReal) :
    a * (⨅ i, f i) = ⨅ i, a * f i := by
  apply le_antisymm
  · exact le_iInf fun i => mul_le_mul_of_nonneg_left (iInf_le f i) bot_le
  · have hinv : a⁻¹ * (⨅ i, a * f i) ≤ ⨅ i, f i := by
      refine le_iInf fun i => ?_
      calc a⁻¹ * (⨅ j, a * f j) ≤ a⁻¹ * (a * f i) := mul_le_mul_of_nonneg_left (iInf_le _ i) bot_le
        _ = (a⁻¹ * a) * f i := by rw [mul_assoc]
        _ = f i := by rw [ENNReal.inv_mul_cancel ha0 haT, one_mul]
    calc ⨅ i, a * f i = (a * a⁻¹) * (⨅ i, a * f i) := by rw [ENNReal.mul_inv_cancel ha0 haT, one_mul]
      _ = a * (a⁻¹ * (⨅ i, a * f i)) := by rw [mul_assoc]
      _ ≤ a * (⨅ i, f i) := mul_le_mul_of_nonneg_left hinv bot_le

/-- Modulus linearity of `K_varENN`: $K_{\mathrm{var}}(c E^*, \Omega) = c K_{\mathrm{var}}(E^*, \Omega)$. -/
theorem K_varENN_scale_E {E c : ℝ} (hE : 0 < E) (hc : 0 < c) (Ω : Set R2) :
    K_varENN (c * E) Ω = ENNReal.ofReal c * K_varENN E Ω := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold K_varENN
  simp_rw [U_elENN_scale_E hE hc,
    ← ennreal_mul_iInf hc0 ENNReal.ofReal_ne_top]
  ring

/-- Modulus linearity of `unrestrictedEnergy`: $U_{\mathrm{rough}}(c E^*, \Omega; h) = c U_{\mathrm{rough}}(E^*, \Omega; h)$. -/
theorem unrestrictedEnergy_scale_E {E c : ℝ} (hE : 0 < E) (hc : 0 < c) (Ω : Set R2) (h : R2 → ℝ) :
    unrestrictedEnergy (c * E) Ω h = ENNReal.ofReal c * unrestrictedEnergy E Ω h := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold unrestrictedEnergy
  simp_rw [U_elENN_scale_E hE hc,
    ← ennreal_mul_iInf hc0 ENNReal.ofReal_ne_top]

/-- Uniform domain scaling of `unrestrictedEnergy` for quadratic ($\alpha = 2$) profiles:
$U_{\mathrm{rough}}(E^*, \lambda \Omega; h) = \lambda^5 U_{\mathrm{rough}}(E^*, \Omega; h)$. -/
theorem unrestrictedEnergy_scale_quad {E lam : ℝ} (hE : 0 < E) (hlam : 0 < lam)
    {Ω : Set R2} (ho : IsOpen Ω)
    {h : R2 → ℝ} (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ (2 : ℝ) * h x) :
    unrestrictedEnergy E (lam • Ω) h = ENNReal.ofReal (lam ^ 5) * unrestrictedEnergy E Ω h := by
  have hle : ∀ (s : ℝ) (hs : 0 < s) (S : Set R2) (hSo : IsOpen S),
      unrestrictedEnergy E (s • S) h ≤ ENNReal.ofReal (s ^ 5) * unrestrictedEnergy E S h := by
    intro s hs S hSo
    have hs0 : ENNReal.ofReal (s ^ 5) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    unfold unrestrictedEnergy
    simp_rw [ennreal_mul_iInf hs0 ENNReal.ofReal_ne_top]
    refine le_iInf fun d => le_iInf fun v => le_iInf fun hv => le_iInf fun hv_tr => ?_
    let v' : R2 → ℝ := fun x => s ^ 2 * v (s⁻¹ • x)
    have hv'_fin : FiniteField v' :=
      (field_rescale hE ((dilation_motion (inv_pos.mpr hs)).finite hv) (s ^ 2)).1
    have hSo' : IsOpen (s • S) := (Homeomorph.smulOfNeZero s hs.ne').isOpenMap S hSo
    have hv'_tr : ∀ᵐ x ∂volume.restrict (s • S), v' x = s ^ 2 * d - h x := by
      apply (ae_restrict_iff' hSo'.measurableSet).mpr
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hs).ne').ae
        ((ae_restrict_iff' hSo.measurableSet).mp hv_tr)] with x hx hmem
      obtain ⟨y, hy, rfl⟩ := hmem
      simp only [v', inv_smul_smul₀ hs.ne'] at hx ⊢
      rw [hx hy, hom s hs y, Real.rpow_two]
      ring
    have hU' : U_elENN E v' = ENNReal.ofReal (s ^ 5) * U_elENN E v := by
      have hconst : U_elENN E (fun x => s ^ 2 * v (s⁻¹ • x)) =
          ENNReal.ofReal ((s ^ 2) ^ 2) * U_elENN E (dilate s⁻¹ v) := by
        unfold U_elENN U_gagENN gagliardoEnergyENN dilate
        rw [Measure.restrict_univ]
        have hpt : ∀ x y : R2,
            ENNReal.ofReal ((s ^ 2 * v (s⁻¹ • x) - s ^ 2 * v (s⁻¹ • y)) ^ 2 / ‖x - y‖ ^ 3) =
            ENNReal.ofReal ((s ^ 2) ^ 2) *
              ENNReal.ofReal ((v (s⁻¹ • x) - v (s⁻¹ • y)) ^ 2 / ‖x - y‖ ^ 3) := by
          intro x y
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
      rw [hconst, U_elENN_dilate E v (inv_pos.mpr hs), inv_inv, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    refine le_trans (iInf_le_of_le (s ^ 2 * d) (iInf_le_of_le v' (iInf_le_of_le hv'_fin
      (iInf_le _ hv'_tr)))) hU'.le
  apply le_antisymm (hle lam hlam Ω ho)
  have ho' : IsOpen (lam • Ω) := (Homeomorph.smulOfNeZero lam hlam.ne').isOpenMap Ω ho
  have hback := hle lam⁻¹ (inv_pos.mpr hlam) (lam • Ω) ho'
  have hset : lam⁻¹ • (lam • Ω) = Ω := inv_smul_smul₀ hlam.ne' Ω
  rw [hset] at hback
  have hmul := mul_le_mul_of_nonneg_left hback bot_le (a := ENNReal.ofReal (lam ^ 5))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_pow,
    mul_inv_cancel₀ (by positivity : lam ^ 5 ≠ 0), ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- **Theorem 3(a) — Actual Functional Scale & Modulus Invariance for $\alpha = 2$:**
Proves that for any open patch $\Omega$ and any quadratic profile $h(t x) = t^2 h(x)$,
the actual patch-wise ceiling $\mathcal{B}_2(E^*, \Omega; h)$ built from the variational functionals
`K_varENN`, `volume.real`, and `unrestrictedEnergy` is invariant under BOTH uniform patch dilation
$\Omega \mapsto \lambda \Omega$ ($\lambda > 0$) and elastic-modulus rescaling $E^* \mapsto c E^*$ ($c > 0$). -/
theorem thm_3a_actual_B2_invariance {E w c lam d₀ : ℝ}
    (hE : 0 < E) (hc : 0 < c) (hlam : 0 < lam)
    {Ω : Set R2} (ho : IsOpen Ω)
    {h : R2 → ℝ} (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ (2 : ℝ) * h x) :
    B_alpha w 2 (K_varENN E (lam • Ω)).toReal (volume.real (lam • Ω)) (lam ^ 2 * d₀)
        (unrestrictedEnergy E (lam • Ω) h).toReal =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) d₀ (unrestrictedEnergy E Ω h).toReal ∧
    B_alpha w 2 (K_varENN (c * E) Ω).toReal (volume.real Ω) d₀
        (unrestrictedEnergy (c * E) Ω h).toReal =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) d₀ (unrestrictedEnergy E Ω h).toReal := by
  have hK_lam : (K_varENN E (lam • Ω)).toReal = lam * (K_varENN E Ω).toReal := by
    have hset : lam • Ω = (fun x : R2 => lam • x) '' Ω := rfl
    rw [hset, K_varENN_scale E Ω hlam, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  have hA_lam : volume.real (lam • Ω) = lam ^ 2 * volume.real Ω := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hlam.le, ENNReal.toReal_mul,
      show Module.finrank ℝ R2 = 2 by simp [R2], ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hU_lam : (unrestrictedEnergy E (lam • Ω) h).toReal =
      lam ^ 5 * (unrestrictedEnergy E Ω h).toReal := by
    rw [unrestrictedEnergy_scale_quad hE hlam ho hom, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hK_c : (K_varENN (c * E) Ω).toReal = c * (K_varENN E Ω).toReal := by
    rw [K_varENN_scale_E hE hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  have hU_c : (unrestrictedEnergy (c * E) Ω h).toReal = c * (unrestrictedEnergy E Ω h).toReal := by
    rw [unrestrictedEnergy_scale_E hE hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  -- Apply pure algebraic invariance directly (without needing RieszHalfSpace!)
  have halg_lam : B_alpha w 2 (lam * (K_varENN E Ω).toReal) (lam ^ 2 * volume.real Ω) (lam ^ 2 * d₀)
        (lam ^ 5 * (unrestrictedEnergy E Ω h).toReal) =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) d₀ (unrestrictedEnergy E Ω h).toReal := by
    unfold B_alpha S_alpha
    have hS : √(2 * (1 + 2 * 2) * (lam * (K_varENN E Ω).toReal) *
          (lam ^ 5 * (unrestrictedEnergy E Ω h).toReal)) =
        lam ^ 3 * √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal * (unrestrictedEnergy E Ω h).toReal) := by
      have harg : 2 * (1 + 2 * 2) * (lam * (K_varENN E Ω).toReal) *
            (lam ^ 5 * (unrestrictedEnergy E Ω h).toReal) =
          (lam ^ 3) ^ 2 * (2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
            (unrestrictedEnergy E Ω h).toReal) := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hS]
    have hlam3 : lam ^ 3 ≠ 0 := by positivity
    calc 2 * w * (lam * (K_varENN E Ω).toReal) * (lam ^ 2 * volume.real Ω) /
            (2 * (lam * (K_varENN E Ω).toReal) * (lam ^ 2 * d₀) +
              lam ^ 3 * √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
                (unrestrictedEnergy E Ω h).toReal))
        = (lam ^ 3 * (2 * w * (K_varENN E Ω).toReal * volume.real Ω)) /
            (lam ^ 3 * (2 * (K_varENN E Ω).toReal * d₀ +
              √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
                (unrestrictedEnergy E Ω h).toReal))) := by ring
      _ = _ := mul_div_mul_left _ _ hlam3
  have halg_c : B_alpha w 2 (c * (K_varENN E Ω).toReal) (volume.real Ω) d₀
        (c * (unrestrictedEnergy E Ω h).toReal) =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) d₀ (unrestrictedEnergy E Ω h).toReal := by
    unfold B_alpha S_alpha
    have hS : √(2 * (1 + 2 * 2) * (c * (K_varENN E Ω).toReal) *
          (c * (unrestrictedEnergy E Ω h).toReal)) =
        c * √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal * (unrestrictedEnergy E Ω h).toReal) := by
      have harg : 2 * (1 + 2 * 2) * (c * (K_varENN E Ω).toReal) *
            (c * (unrestrictedEnergy E Ω h).toReal) =
          c ^ 2 * (2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
            (unrestrictedEnergy E Ω h).toReal) := by ring
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
    rw [hS]
    calc 2 * w * (c * (K_varENN E Ω).toReal) * volume.real Ω /
            (2 * (c * (K_varENN E Ω).toReal) * d₀ +
              c * √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
                (unrestrictedEnergy E Ω h).toReal))
        = (c * (2 * w * (K_varENN E Ω).toReal * volume.real Ω)) /
            (c * (2 * (K_varENN E Ω).toReal * d₀ +
              √(2 * (1 + 2 * 2) * (K_varENN E Ω).toReal *
                (unrestrictedEnergy E Ω h).toReal))) := by ring
      _ = _ := mul_div_mul_left _ _ hc.ne'
  rw [hK_lam, hA_lam, hU_lam, hK_c, hU_c]
  exact ⟨halg_lam, halg_c⟩

/-- **Automatic $H^{1/2}(\Omega)$ membership for Lipschitz profiles on bounded patches:**
Every profile `h` satisfying `LipschitzOnWith L h Ω` on a bounded measurable patch
$\Omega \subset \mathbb{R}^2$ automatically satisfies `MemLp h 2 (volume.restrict Ω)`
and `gagliardoEnergyENN Ω h < ⊤`. See `memLp_and_gagliardo_lt_top_of_homogeneous` below
for the general proof covering ALL $\alpha > 0$ homogeneous profiles in $C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$. -/
theorem memLp_and_gagliardo_lt_top_of_lipschitzOn {Ω : Set R2} (hm : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) {h : R2 → ℝ} {L : NNReal}
    (hlip : LipschitzOnWith L h Ω) :
    MemLp h 2 (volume.restrict Ω) ∧ gagliardoEnergyENN Ω h < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : R2) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hΩ_fin : volume Ω < ⊤ :=
    calc volume Ω ≤ volume (Metric.closedBall (0 : R2) R) := measure_mono hΩ_sub
      _ ≤ volume (Metric.ball (0 : R2) (R + 1)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ < ⊤ := by rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_lt_top
  have hfin_inst : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  have hmemLp : MemLp h 2 (volume.restrict Ω) := by
    by_cases hne : Ω.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hmeas_on : AEStronglyMeasurable h (volume.restrict Ω) :=
        hlip.continuousOn.aestronglyMeasurable hm
      refine MemLp.of_bound hmeas_on (‖h x₀‖ + (L : ℝ) * (2 * R)) ?_
      filter_upwards [ae_restrict_mem hm] with x hx
      have hd : dist (h x) (h x₀) ≤ (L : ℝ) * dist x x₀ := by
        simpa [NNReal.coe_mul] using hlip.dist_le_mul x hx x₀ hx₀
      have hdist_x : dist x x₀ ≤ 2 * R := by
        have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hx
        have h2 : ‖x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hx₀
        rw [dist_eq_norm]
        calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
      have hnorm_sub : ‖h x‖ - ‖h x₀‖ ≤ ‖h x - h x₀‖ := norm_sub_norm_le _ _
      rw [Real.dist_eq] at hd
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
      have h1 : (L : ℝ) * dist x x₀ ≤ (L : ℝ) * (2 * R) :=
        mul_le_mul_of_nonneg_left hdist_x hLnn
      have h2 : ‖h x - h x₀‖ = |h x - h x₀| := Real.norm_eq_abs _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp [Measure.restrict_empty]
  -- Bound gagliardoEnergyENN Ω h using lintegral_inv_norm_ball_lt_top!
  have hball_scaled : ∫⁻ z in Metric.ball (0 : R2) (3 * R), ENNReal.ofReal (1 / ‖z‖) < ⊤ := by
    have hcover : Metric.ball (0 : R2) (3 * R) ⊆
        Metric.ball (0 : R2) 1 ∪ (Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1) :=
      fun z hz => by
        by_cases h1 : z ∈ Metric.ball (0 : R2) 1
        · exact Or.inl h1
        · exact Or.inr ⟨hz, h1⟩
    have hpart2 : ∫⁻ z in Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1,
        ENNReal.ofReal (1 / ‖z‖) < ⊤ := by
      have hmeas_diff : MeasurableSet (Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1) :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hle1 : ∀ z ∈ Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1,
          ENNReal.ofReal (1 / ‖z‖) ≤ 1 := fun z hz => by
        have hge1 : 1 ≤ ‖z‖ := by
          have : ¬ ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
          exact le_of_not_gt this
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ hge1 (norm_nonneg _))
      calc ∫⁻ z in Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖z‖)
          ≤ ∫⁻ _ in Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1, (1 : ENNReal) :=
            setLIntegral_mono' hmeas_diff hle1
        _ = volume (Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1) := by
            rw [setLIntegral_const, one_mul]
        _ ≤ volume (Metric.ball (0 : R2) (3 * R)) := measure_mono Set.sdiff_subset
        _ < ⊤ := by rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_lt_top
    calc ∫⁻ z in Metric.ball (0 : R2) (3 * R), ENNReal.ofReal (1 / ‖z‖)
        ≤ ∫⁻ z in Metric.ball (0 : R2) 1 ∪ (Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1),
            ENNReal.ofReal (1 / ‖z‖) := lintegral_mono_set hcover
      _ ≤ (∫⁻ z in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖z‖)) +
          (∫⁻ z in Metric.ball (0 : R2) (3 * R) \ Metric.ball (0 : R2) 1,
            ENNReal.ofReal (1 / ‖z‖)) := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨lintegral_inv_norm_ball_lt_top, hpart2⟩
  have hgag : gagliardoEnergyENN Ω h < ⊤ := by
    unfold gagliardoEnergyENN
    set I_ball : ENNReal := ∫⁻ z in Metric.ball (0 : R2) (3 * R), ENNReal.ofReal (1 / ‖z‖)
    have hinner : ∀ x ∈ Ω,
        (∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) ≤
          ENNReal.ofReal ((L : ℝ) ^ 2) * I_ball := by
      intro x hx
      have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hx
      have hpt : ∀ y ∈ Ω,
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) ≤
            ENNReal.ofReal ((L : ℝ) ^ 2) * ENNReal.ofReal (1 / ‖y - x‖) := by
        intro y hy
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hxy : x = y
        · subst hxy; simp
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hlip_xy : |h x - h y| ≤ (L : ℝ) * ‖x - y‖ := by
            have hd := hlip.dist_le_mul x hx y hy
            simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_mul] using hd
          have hsq : (h x - h y) ^ 2 ≤ (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hlip_xy 2
            rw [sq_abs, mul_pow] at h1
            exact h1
          have hdiv : (h x - h y) ^ 2 / ‖x - y‖ ^ 3 ≤ (L : ℝ) ^ 2 * (1 / ‖x - y‖) := by
            have h1 := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ ‖x - y‖ ^ 3)
            have h2 : (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 / ‖x - y‖ ^ 3 = (L : ℝ) ^ 2 * (1 / ‖x - y‖) := by
              field_simp [hpos.ne']
            linarith
          rw [norm_sub_rev y x]
          exact hdiv
      have hsub_ball : Ω ⊆ Metric.ball x (3 * R) := fun y hy => by
        have hy_le : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hy
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + R := add_le_add hy_le hx_le
          _ < 3 * R := by linarith
      calc ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
          ≤ ∫⁻ y in Ω, ENNReal.ofReal ((L : ℝ) ^ 2) * ENNReal.ofReal (1 / ‖y - x‖) :=
            setLIntegral_mono' hm hpt
        _ = ENNReal.ofReal ((L : ℝ) ^ 2) * ∫⁻ y in Ω, ENNReal.ofReal (1 / ‖y - x‖) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((L : ℝ) ^ 2) *
            ∫⁻ y in Metric.ball x (3 * R), ENNReal.ofReal (1 / ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_ball) bot_le
        _ = ENNReal.ofReal ((L : ℝ) ^ 2) * I_ball := by
            congr 1
            have hpre : Metric.ball x (3 * R) = (fun y : R2 => y - x) ⁻¹' Metric.ball (0 : R2) (3 * R) := by
              ext y; simp [Metric.mem_ball, dist_eq_norm]
            rw [hpre]
            have hmp := measurePreserving_sub_right (volume : Measure R2) x
            have hemb := (MeasurableEquiv.subRight x).measurableEmbedding
            exact hmp.setLIntegral_comp_preimage_emb hemb (fun z : R2 => ENNReal.ofReal (1 / ‖z‖))
              (Metric.ball (0 : R2) (3 * R))
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
        ≤ ∫⁻ _ in Ω, ENNReal.ofReal ((L : ℝ) ^ 2) * I_ball := setLIntegral_mono' hm hinner
      _ = ENNReal.ofReal ((L : ℝ) ^ 2) * I_ball * volume Ω := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_scaled) hΩ_fin
  exact ⟨hmemLp, hgag⟩

/-- **Exact scaling of planar Coulomb energy under dilation:**
For any `lam > 0` and S-finite Borel measure `μ` on $\mathbb{R}^2$, pushing forward via
`x ↦ lam • x` scales `planarEnergy` by `lam⁻¹`. (See `planarInf_scale` and
`thm_3a_actual_B2_invariance_with_mean` below for `planarInf`, equilibrium preservation,
and quadratic $\alpha = 2$ capacitary mean scaling.) -/
theorem planarEnergy_map_smul {lam : ℝ} (hlam : 0 < lam) (μ : Measure R2) [SFinite μ] :
    planarEnergy (μ.map (fun x : R2 => lam • x)) = ENNReal.ofReal lam⁻¹ * planarEnergy μ := by
  have hmeas_smul : Measurable (fun x : R2 => lam • x) := measurable_const_smul lam
  have hmeas_k : ∀ z : R2, Measurable (fun w : R2 => planarKernel z w) := fun z =>
    (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable.inv
  have hkern_scale : ∀ x y : R2,
      planarKernel (lam • x) (lam • y) = ENNReal.ofReal lam⁻¹ * planarKernel x y := fun x y => by
    unfold planarKernel
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, ENNReal.ofReal_mul hlam.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hlam).ne') (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_inv_of_pos hlam]
  have hpair_meas : Measurable (fun p : R2 × R2 => planarKernel p.1 (lam • p.2)) := by
    have h1 : Continuous (fun p : R2 × R2 => ‖p.1 - lam • p.2‖) :=
      (continuous_fst.sub (continuous_const_smul lam |>.comp continuous_snd)).norm
    exact (ENNReal.continuous_ofReal.comp h1).measurable.inv
  have hmeas_outer : Measurable (fun z : R2 => ∫⁻ w, planarKernel z w ∂μ.map (fun y : R2 => lam • y)) := by
    have hmap_inner : (fun z : R2 => ∫⁻ w, planarKernel z w ∂μ.map (fun y : R2 => lam • y)) =
        fun z => ∫⁻ y, planarKernel z (lam • y) ∂μ := funext fun z =>
      lintegral_map (hmeas_k z) hmeas_smul
    rw [hmap_inner]
    exact hpair_meas.lintegral_prod_right'
  unfold planarEnergy
  rw [lintegral_map hmeas_outer hmeas_smul]
  have hinner : ∀ x : R2,
      (∫⁻ w, planarKernel (lam • x) w ∂μ.map (fun y : R2 => lam • y)) =
      ENNReal.ofReal lam⁻¹ * ∫⁻ y, planarKernel x y ∂μ := fun x => by
    rw [lintegral_map (hmeas_k (lam • x)) hmeas_smul]
    simp_rw [hkern_scale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Exact scaling of `planarInf`: `planarInf (lam • S) = ENNReal.ofReal lam⁻¹ * planarInf S`
for every measurable set $S \subset \mathbb{R}^2$ and every $\lambda > 0$. -/
theorem planarInf_scale {lam : ℝ} (hlam : 0 < lam) {S : Set R2} (hS : MeasurableSet S) :
    planarInf (lam • S) = ENNReal.ofReal lam⁻¹ * planarInf S := by
  have hle : ∀ (s : ℝ) (hs : 0 < s) (T : Set R2) (hT : MeasurableSet T),
      planarInf (s • T) ≤ ENNReal.ofReal s⁻¹ * planarInf T := by
    intro s hs T hT
    have hs0 : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
    unfold planarInf
    simp_rw [ennreal_mul_iInf hs0 ENNReal.ofReal_ne_top]
    refine le_iInf fun μ => le_iInf fun hμ => le_iInf fun hsupp => ?_
    let μ' := μ.map (fun x : R2 => s • x)
    have hmeas_s : Measurable (fun x : R2 => s • x) := measurable_const_smul s
    have hμ' : IsProbabilityMeasure μ' :=
      ⟨by rw [Measure.map_apply hmeas_s MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hT' : MeasurableSet (s • T) :=
      ((Homeomorph.smulOfNeZero s hs.ne' : R2 ≃ₜ R2).measurableEmbedding).measurableSet_image.mpr hT
    have hsupp' : μ' (s • T)ᶜ = 0 := by
      have hpre : (fun x : R2 => s • x) ⁻¹' (s • T)ᶜ = Tᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff]
        constructor
        · intro hx hxT; exact hx ⟨x, hxT, rfl⟩
        · rintro hx ⟨y, hyT, hyx⟩
          have hxy : y = x := smul_right_injective R2 hs.ne' hyx
          exact hx (hxy ▸ hyT)
      rw [Measure.map_apply hmeas_s hT'.compl, hpre, hsupp]
    refine le_trans (iInf_le_of_le μ' (iInf_le_of_le hμ' (iInf_le _ hsupp'))) ?_
    rw [planarEnergy_map_smul hs μ]
  apply le_antisymm (hle lam hlam S hS)
  have hS' : MeasurableSet (lam • S) :=
    ((Homeomorph.smulOfNeZero lam hlam.ne' : R2 ≃ₜ R2).measurableEmbedding).measurableSet_image.mpr hS
  have hback := hle lam⁻¹ (inv_pos.mpr hlam) (lam • S) hS'
  rw [inv_smul_smul₀ hlam.ne' S, inv_inv] at hback
  have hmul := mul_le_mul_of_nonneg_left hback bot_le (a := ENNReal.ofReal lam⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hlam).le, inv_mul_cancel₀ hlam.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- **Theorem 3(a) — Actual Functional Scale & Modulus Invariance with Derived Capacitary Mean Scaling:**
Proves that for any open patch $\Omega$ with equilibrium measure $\mu$ attaining `planarInf (closure Ω)`
and any continuous quadratic profile $h(t x) = t^2 h(x)$:
1. The pushed-forward measure $\mu_\lambda = (x \mapsto \lambda x)_* \mu$ is a probability measure
   supported on $\overline{\lambda\Omega}$ attaining `planarInf (closure (λ Ω))`,
2. Its actual capacitary mean satisfies $\int h\,d\mu_\lambda = \lambda^2 \int h\,d\mu$, and
3. The actual patch-wise ceiling $\mathcal{B}_2(E^*, \lambda\Omega; h)$ (using the actual
   `K_varENN`, `volume.real`, capacitary mean $\int h\,d\mu_\lambda$, and `unrestrictedEnergy`)
   is strictly invariant under both $\Omega \mapsto \lambda\Omega$ ($\lambda > 0$) and $E^* \mapsto c E^*$ ($c > 0$)! -/
theorem thm_3a_actual_B2_invariance_with_mean {E w c lam : ℝ}
    (hE : 0 < E) (hc : 0 < c) (hlam : 0 < lam)
    {Ω : Set R2} (ho : IsOpen Ω)
    {h : R2 → ℝ} (hh : Continuous h)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ (2 : ℝ) * h x)
    {μ : Measure R2} [IsProbabilityMeasure μ]
    (hsupp : μ (closure Ω)ᶜ = 0)
    (heq : planarEnergy μ = planarInf (closure Ω)) :
    let μ_lam := μ.map (fun x : R2 => lam • x)
    IsProbabilityMeasure μ_lam ∧
    μ_lam (closure (lam • Ω))ᶜ = 0 ∧
    planarEnergy μ_lam = planarInf (closure (lam • Ω)) ∧
    (∫ y, h y ∂μ_lam) = lam ^ 2 * (∫ x, h x ∂μ) ∧
    B_alpha w 2 (K_varENN E (lam • Ω)).toReal (volume.real (lam • Ω)) (∫ y, h y ∂μ_lam)
        (unrestrictedEnergy E (lam • Ω) h).toReal =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) (∫ x, h x ∂μ)
        (unrestrictedEnergy E Ω h).toReal ∧
    B_alpha w 2 (K_varENN (c * E) Ω).toReal (volume.real Ω) (∫ x, h x ∂μ)
        (unrestrictedEnergy (c * E) Ω h).toReal =
      B_alpha w 2 (K_varENN E Ω).toReal (volume.real Ω) (∫ x, h x ∂μ)
        (unrestrictedEnergy E Ω h).toReal := by
  intro μ_lam
  have hmeas_lam : Measurable (fun x : R2 => lam • x) := measurable_const_smul lam
  have hprob_lam : IsProbabilityMeasure μ_lam :=
    ⟨by rw [Measure.map_apply hmeas_lam MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcl_eq : closure (lam • Ω) = lam • closure Ω := by
    let hhomeo : R2 ≃ₜ R2 := Homeomorph.smulOfNeZero lam hlam.ne'
    simpa [hhomeo, Set.image_smul] using (hhomeo.image_closure Ω).symm
  have hsupp_lam : μ_lam (closure (lam • Ω))ᶜ = 0 := by
    have hcl_meas : MeasurableSet (lam • closure Ω) :=
      ((Homeomorph.smulOfNeZero lam hlam.ne' : R2 ≃ₜ R2).measurableEmbedding).measurableSet_image.mpr
        isClosed_closure.measurableSet
    rw [hcl_eq, Measure.map_apply hmeas_lam hcl_meas.compl]
    have hpre : (fun x : R2 => lam • x) ⁻¹' (lam • closure Ω)ᶜ = (closure Ω)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · intro hx hxC; exact hx ⟨x, hxC, rfl⟩
      · rintro hx ⟨y, hyC, hyx⟩
        have hxy : y = x := smul_right_injective R2 hlam.ne' hyx
        exact hx (hxy ▸ hyC)
    rwa [hpre]
  have hmin_lam : planarEnergy μ_lam = planarInf (closure (lam • Ω)) := by
    rw [planarEnergy_map_smul hlam μ, heq, hcl_eq, planarInf_scale hlam isClosed_closure.measurableSet]
  have hmean_lam : (∫ y, h y ∂μ_lam) = lam ^ 2 * (∫ x, h x ∂μ) := by
    rw [integral_map hmeas_lam.aemeasurable hh.aestronglyMeasurable]
    have hpt : (fun x : R2 => h (lam • x)) = fun x => lam ^ 2 * h x := funext fun x => by
      rw [hom lam hlam x, Real.rpow_two]
    rw [hpt, integral_const_mul]
  have hinv := thm_3a_actual_B2_invariance (w := w) (d₀ := ∫ x, h x ∂μ) hE hc hlam ho hom
  rw [hmean_lam]
  exact ⟨hprob_lam, hsupp_lam, hmin_lam, rfl, hinv.1, hinv.2⟩

/-- **Theorem 3(a) — Lipschitz-Profile Hadamard Corollary (ZERO `h₂` / `hg` premises):**
Derives `MemLp h 2 (volume.restrict Ω)` and `gagliardoEnergyENN Ω h < ⊤` from `LipschitzOnWith L h Ω`
on a bounded open patch $\Omega$ and feeds them into `thm_3a_hadamard_link`. See
`thm_3a_homogeneous_complete` below for the full Theorem 3(a) (quadratic, deficit identity,
equality criterion, AND all three Hadamard regimes) for EVERY $\alpha > 0$ homogeneous profile
in $C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$. -/
theorem thm_3a_lipschitz_complete {B : Type*} [MeasurableSpace B]
    {E α w : ℝ} {hE : 0 < E} (hα : 0 < α)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    {Ω : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hp : 0 < volume Ω)
    (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} {L : NNReal} (hlip : LipschitzOnWith L h Ω)
    (hn : ∀ x, 0 ≤ h x) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x)
    (hU : 0 < (unrestrictedEnergy E Ω h).toReal)
    (d : ℝ) (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hdiv : (1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = volume.real Ω)
    (hint_geom : Integrable (fun s : B => inner ℝ (pos s) (normal s)) μB)
    (hint_G : Integrable (fun s : B => G_loc s * inner ℝ (pos s) (normal s)) μB)
    (hHadamard : HasDerivAt (fun t : ℝ => sInf (traceValues E (t • Ω) h d))
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1) :
    let K := (K_varENN E Ω).toReal
    let U := (unrestrictedEnergy E Ω h).toReal
    let A := volume.real Ω
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let d₀ := ∫ x, h x ∂μ
      let F := K * (d₀ - d)
      let Δ := -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1
      Δ = 2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
      ((∀ s : B, G_loc s = w) → Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w * A) →
        Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
      ((∀ s : B, 0 ≤ inner ℝ (pos s) (normal s)) → (∀ s : B, G_loc s ≤ w) →
        0 ≤ Δ ∧ F ≤ B_alpha w α K A d₀ U) := by
  obtain ⟨h₂, hg⟩ := memLp_and_gagliardo_lt_top_of_lipschitzOn ho.measurableSet hbdd hlip
  exact thm_3a_hadamard_link hα D C ho hp P X h₂ hg hn hom hU d μB pos normal G_loc
    hdiv hint_geom hint_G hHadamard

/-- Exact 2D scaling of the ball integral $\int_{B(0, r)} \|z\|^{-1}\,dz = r \int_{B(0, 1)} \|w\|^{-1}\,dw$. -/
private lemma lintegral_inv_norm_ball_eq (r : ℝ) (hr : 0 < r) :
    ∫⁻ z in Metric.ball (0 : R2) r, ENNReal.ofReal (1 / ‖z‖) =
      ENNReal.ofReal r * ∫⁻ w in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖w‖) := by
  have hvol_smul : (volume : Measure R2) =
      ENNReal.ofReal (r ^ 2) • ((volume : Measure R2).map (fun w : R2 => r • w)) := by
    ext s hs
    have hmeas_r : Measurable (fun w : R2 => r • w) := measurable_const_smul r
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmeas_r hs]
    have hpre : (fun w : R2 => r • w) ⁻¹' s = r⁻¹ • s := by
      ext w
      simp only [Set.mem_preimage]
      constructor
      · intro hw; exact ⟨r • w, hw, inv_smul_smul₀ hr.ne' w⟩
      · rintro ⟨z, hz, rfl⟩; rwa [smul_inv_smul₀ hr.ne']
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_pos.mpr hr).le,
      show Module.finrank ℝ R2 = 2 by simp [R2], ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_pow,
      mul_inv_cancel₀ (by positivity : r ^ 2 ≠ 0), ENNReal.ofReal_one, one_mul]
  have hmeas_r : Measurable (fun w : R2 => r • w) := measurable_const_smul r
  have hmeas_f : Measurable (fun z : R2 => ENNReal.ofReal (1 / ‖z‖)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_const.div continuous_norm.measurable)
  have hpre_ball : (fun w : R2 => r • w) ⁻¹' Metric.ball (0 : R2) r = Metric.ball (0 : R2) 1 := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  conv_lhs => rw [hvol_smul]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_map Metric.isOpen_ball.measurableSet hmeas_f hmeas_r, hpre_ball]
  have hpt : ∀ w : R2,
      ENNReal.ofReal (1 / ‖r • w‖) = ENNReal.ofReal r⁻¹ * ENNReal.ofReal (1 / ‖w‖) := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (inv_pos.mpr hr).le]
    congr 1; field_simp [hr.ne']
  simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [hr.ne']

/-- **Automatic $H^{1/2}(\Omega)$ membership for ALL $\alpha > 0$ homogeneous profiles in
$C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$ (discharges the Theorem 3(a) regularity premise):**
For every $\alpha > 0$ (including singular cusps $0 < \alpha < 1$, cones $\alpha = 1$, and smooth
profiles $\alpha > 1$), any bounded measurable set $\Omega \subset \mathbb{R}^2$, and any
$\alpha$-homogeneous function $h$ continuous on $\mathbb{R}^2$ and continuously differentiable on
$\mathbb{R}^2 \setminus \{0\}$, proves BOTH `MemLp h 2 (volume.restrict Ω)` and
`gagliardoEnergyENN Ω h < ⊤` directly from Mathlib! -/
theorem memLp_and_gagliardo_lt_top_of_homogeneous {α : ℝ} (hα : 0 < α)
    {Ω : Set R2} (hm : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {h : R2 → ℝ} (hcont : Continuous h)
    (hdiff : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) {(0 : R2)}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ x : R2, h (t • x) = t ^ α * h x) :
    MemLp h 2 (volume.restrict Ω) ∧ gagliardoEnergyENN Ω h < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : R2)
  set R : ℝ := max R₀ 1
  have hR_ge1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : R2) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hΩ_fin : volume Ω < ⊤ :=
    calc volume Ω ≤ volume (Metric.closedBall (0 : R2) R) := measure_mono hΩ_sub
      _ ≤ volume (Metric.ball (0 : R2) (R + 1)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ < ⊤ := by rw [volume_ball_R2 0 (by positivity)]; exact ENNReal.ofReal_lt_top
  have hfin_inst : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  -- Step 1: Compactness on S¹ gives bounds M₀ on |h| and M₁ on ‖fderiv h‖
  have hS1_compact : IsCompact (Metric.sphere (0 : R2) 1) := isCompact_sphere (0 : R2) 1
  obtain ⟨M₀', hM₀'⟩ := hS1_compact.exists_bound_of_continuousOn hcont.continuousOn
  set M₀ : ℝ := max M₀' 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M₀' 1)
  have hS1_sub : Metric.sphere (0 : R2) 1 ⊆ {(0 : R2)}ᶜ := fun u hu h0 => by
    rw [Set.mem_singleton_iff] at h0; subst h0; simp at hu
  obtain ⟨M₁', hM₁'⟩ := hS1_compact.exists_bound_of_continuousOn
    ((hfderiv_cont.mono hS1_sub).norm)
  set M₁ : ℝ := max M₁' 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M₁' 1)
  have hh_bound : ∀ z : R2, |h z| ≤ M₀ * ‖z‖ ^ α := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hh0 : h 0 = 0 := by
        have h2 := hom 2 (by norm_num) 0
        rw [smul_zero] at h2
        have hne : (2 : ℝ) ^ α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_rpow (by norm_num) hα))
        have hmul : ((2 : ℝ) ^ α - 1) * h 0 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hne
      simp [hh0, Real.zero_rpow hα.ne']
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : R2 := ‖z‖⁻¹ • z
      have hu_sph : u ∈ Metric.sphere (0 : R2) 1 := by
        simp [u, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hz_pos).le,
          inv_mul_cancel₀ hz_pos.ne']
      have hz_eq : z = ‖z‖ • u := by simp [u, smul_inv_smul₀ hz_pos.ne']
      rw [hz_eq, hom ‖z‖ hz_pos u, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz_pos α), mul_comm]
      have hu_le : |h u| ≤ M₀ := (hM₀' u hu_sph).trans (le_max_left M₀' 1)
      have hnu : ‖‖z‖ • u‖ = ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hz_pos.le,
          show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu_sph, mul_one]
      rw [hnu]
      exact mul_le_mul_of_nonneg_right hu_le (Real.rpow_pos_of_pos hz_pos α).le
  have hfd_bound : ∀ z : R2, z ≠ 0 → ‖fderiv ℝ h z‖ ≤ M₁ * ‖z‖ ^ (α - 1) := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : R2 := ‖z‖⁻¹ • z
    have hu_sph : u ∈ Metric.sphere (0 : R2) 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hz_pos).le,
        inv_mul_cancel₀ hz_pos.ne']
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu_sph; simp at hu_sph
    have hz_eq : z = ‖z‖ • u := by simp [u, smul_inv_smul₀ hz_pos.ne']
    -- Differentiate x ↦ h (‖z‖ • x) = ‖z‖^α * h x at u!
    have hL : HasFDerivAt (fun x : R2 => h (‖z‖ • x))
        ((fderiv ℝ h z).comp (‖z‖ • ContinuousLinearMap.id ℝ R2)) u := by
      have h1 : HasFDerivAt (fun x : R2 => ‖z‖ • x) (‖z‖ • ContinuousLinearMap.id ℝ R2) u :=
        (hasFDerivAt_id u).const_smul ‖z‖
      have h2 : HasFDerivAt h (fderiv ℝ h z) (‖z‖ • u) := by
        rw [← hz_eq]; exact (hdiff z hz).hasFDerivAt
      exact h2.comp u h1
    have hR' : HasFDerivAt (fun x : R2 => h (‖z‖ • x))
        ((‖z‖ ^ α) • fderiv ℝ h u) u := by
      have h1 : HasFDerivAt (fun x : R2 => ‖z‖ ^ α * h x) ((‖z‖ ^ α) • fderiv ℝ h u) u :=
        (hdiff u hu_ne).hasFDerivAt.const_mul (‖z‖ ^ α)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => hom ‖z‖ hz_pos x)
    have heq_clm := hL.unique hR'
    have hfd_eq : fderiv ℝ h z = (‖z‖ ^ (α - 1)) • fderiv ℝ h u := by
      ext v
      have hv := congrArg (fun L : R2 →L[ℝ] ℝ => L v) heq_clm
      have hv' : ‖z‖ * (fderiv ℝ h z) v = ‖z‖ ^ α * (fderiv ℝ h u) v := by
        simpa [smul_eq_mul] using hv
      have hpow : ‖z‖ ^ (α - 1) = ‖z‖ ^ α / ‖z‖ := by
        rw [Real.rpow_sub hz_pos, Real.rpow_one]
      change (fderiv ℝ h z) v = ‖z‖ ^ (α - 1) * (fderiv ℝ h u) v
      rw [hpow, div_mul_eq_mul_div, eq_div_iff hz_pos.ne']
      linarith
    rw [hfd_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hz_pos _).le]
    have hu_le : ‖fderiv ℝ h u‖ ≤ M₁ := by
      have h1 := hM₁' u hu_sph
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left M₁' 1)
    have hmul := mul_le_mul_of_nonneg_left hu_le (Real.rpow_pos_of_pos hz_pos (α - 1)).le
    linarith
  -- Step 2: MemLp h 2 (volume.restrict Ω)
  have hmemLp : MemLp h 2 (volume.restrict Ω) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable (M₀ * R ^ α) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hx
    rw [Real.norm_eq_abs]
    exact (hh_bound x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg x) hx_le hα.le) hM₀_pos.le)
  -- Step 3: gagliardoEnergyENN Ω h < ⊤ by splitting {‖y‖ ≤ ‖x‖} and {‖x‖ ≤ ‖y‖}
  set I₁ : ENNReal := ∫⁻ w in Metric.ball (0 : R2) 1, ENNReal.ofReal (1 / ‖w‖)
  have hI₁_lt : I₁ < ⊤ := lintegral_inv_norm_ball_lt_top
  set c_pow : ℝ := max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
  have hc_pow : 0 < c_pow := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C₁ : ℝ := M₁ * c_pow
  -- For fixed x ∈ Ω \ {0}, bound ∫_{y ∈ Ω, ‖y‖ ≤ ‖x‖} (h x - h y)² / ‖x - y‖³
  have hhalf_bound : ∀ x ∈ Ω, x ≠ 0 →
      (∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖,
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) ≤
      (ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ + ENNReal.ofReal (32 * Real.pi * M₀ ^ 2)) *
        ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by
    intro x hx hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let S_near : Set R2 := Metric.ball x (‖x‖ / 2)
    let S_far : Set R2 := (Ω ∩ Metric.closedBall (0 : R2) ‖x‖) \ S_near
    have hsplit_sub : Ω ∩ Metric.closedBall (0 : R2) ‖x‖ ⊆ S_near ∪ S_far := fun y hy => by
      by_cases hyn : y ∈ S_near
      · exact Or.inl hyn
      · exact Or.inr ⟨hy, hyn⟩
    -- Near part: on B(x, ‖x‖/2), ‖z‖ ∈ [‖x‖/2, 3‖x‖/2], so ‖fderiv h z‖ ≤ C₁ ‖x‖^(α-1)
    have hnear_le : ∫⁻ y in S_near, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) ≤
        ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by
      have hfd_near : ∀ z ∈ S_near, ‖fderiv ℝ h z‖ ≤ C₁ * ‖x‖ ^ (α - 1) := by
        intro z hz
        have hzx : ‖z - x‖ < ‖x‖ / 2 := by simpa [S_near, Metric.mem_ball, dist_eq_norm] using hz
        have hz_lo : ‖x‖ / 2 ≤ ‖z‖ := by
          have h1 : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
          rw [norm_sub_rev] at h1; linarith
        have hz_hi : ‖z‖ ≤ 3 / 2 * ‖x‖ := by
          have h1 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
            have := norm_add_le x (z - x); simpa using this
          linarith
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hx_pos) hz_lo)
        have hpow_le : ‖z‖ ^ (α - 1) ≤ c_pow * ‖x‖ ^ (α - 1) := by
          rcases le_or_gt 1 α with hα1 | hα1
          · have h1 : ‖z‖ ^ (α - 1) ≤ (3 / 2 * ‖x‖) ^ (α - 1) :=
              Real.rpow_le_rpow (norm_nonneg z) hz_hi (sub_nonneg.mpr hα1)
            rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_pos_of_pos hx_pos _).le)
          · have h1 : ‖z‖ ^ (α - 1) ≤ (1 / 2 * ‖x‖) ^ (α - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hα1.le)
            rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_pos_of_pos hx_pos _).le)
        calc ‖fderiv ℝ h z‖ ≤ M₁ * ‖z‖ ^ (α - 1) := hfd_bound z hz_ne
          _ ≤ M₁ * (c_pow * ‖x‖ ^ (α - 1)) := mul_le_mul_of_nonneg_left hpow_le hM₁_pos.le
          _ = C₁ * ‖x‖ ^ (α - 1) := by unfold C₁; ring
      have hpt_near : ∀ y ∈ S_near,
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) ≤
            ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * ENNReal.ofReal (1 / ‖y - x‖) := by
        intro y hy
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hxy : x = y
        · subst hxy; simp
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hx_in : x ∈ S_near := Metric.mem_ball_self (half_pos hx_pos)
          have hdiff_near : ∀ z ∈ S_near, DifferentiableAt ℝ h z := fun z hz => by
            have hzx : ‖z - x‖ < ‖x‖ / 2 := by simpa [S_near, Metric.mem_ball, dist_eq_norm] using hz
            have hz_ne : z ≠ 0 := by
              intro h0; subst h0; simp at hzx; linarith
            exact hdiff z hz_ne
          have hmvt : ‖h x - h y‖ ≤ (C₁ * ‖x‖ ^ (α - 1)) * ‖x - y‖ :=
            (convex_ball x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff_near hfd_near hy hx_in
          have hsq : (h x - h y) ^ 2 ≤ (C₁ * ‖x‖ ^ (α - 1)) ^ 2 * ‖x - y‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) hmvt 2
            rw [Real.norm_eq_abs, sq_abs, mul_pow] at h1
            exact h1
          have hdiv : (h x - h y) ^ 2 / ‖x - y‖ ^ 3 ≤ (C₁ * ‖x‖ ^ (α - 1)) ^ 2 * (1 / ‖x - y‖) := by
            have h1 := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ ‖x - y‖ ^ 3)
            have h2 : (C₁ * ‖x‖ ^ (α - 1)) ^ 2 * ‖x - y‖ ^ 2 / ‖x - y‖ ^ 3 =
                (C₁ * ‖x‖ ^ (α - 1)) ^ 2 * (1 / ‖x - y‖) := by field_simp [hpos.ne']
            linarith
          rw [norm_sub_rev y x]; exact hdiv
      have hshift_int : ∫⁻ y in S_near, ENNReal.ofReal (1 / ‖y - x‖) =
          ENNReal.ofReal (‖x‖ / 2) * I₁ := by
        have hpre : S_near = (fun y : R2 => y - x) ⁻¹' Metric.ball (0 : R2) (‖x‖ / 2) := by
          ext y; simp [S_near, Metric.mem_ball, dist_eq_norm]
        rw [hpre]
        have hmp := measurePreserving_sub_right (volume : Measure R2) x
        have hemb := (MeasurableEquiv.subRight x).measurableEmbedding
        rw [hmp.setLIntegral_comp_preimage_emb hemb (fun z : R2 => ENNReal.ofReal (1 / ‖z‖))
          (Metric.ball (0 : R2) (‖x‖ / 2))]
        exact lintegral_inv_norm_ball_eq (‖x‖ / 2) (half_pos hx_pos)
      calc ∫⁻ y in S_near, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
          ≤ ∫⁻ y in S_near, ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * ENNReal.ofReal (1 / ‖y - x‖) :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt_near
        _ = ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * ∫⁻ y in S_near, ENNReal.ofReal (1 / ‖y - x‖) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * (ENNReal.ofReal (‖x‖ / 2) * I₁) := by
            rw [hshift_int]
        _ = ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by
            have hpow_comb : (C₁ * ‖x‖ ^ (α - 1)) ^ 2 * (‖x‖ / 2) =
                (C₁ ^ 2 / 2) * ‖x‖ ^ (2 * α - 1) := by
              rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (α - 1)) 2,
                ← Real.rpow_mul hx_pos.le]
              have hr : ‖x‖ ^ ((α - 1) * 2) * ‖x‖ = ‖x‖ ^ (2 * α - 1) := by
                conv_lhs => rhs; rw [← Real.rpow_one ‖x‖]
                rw [← Real.rpow_add hx_pos]
                congr 1; ring
              calc C₁ ^ 2 * ‖x‖ ^ ((α - 1) * 2) * (‖x‖ / 2)
                  = (C₁ ^ 2 / 2) * (‖x‖ ^ ((α - 1) * 2) * ‖x‖) := by ring
                _ = (C₁ ^ 2 / 2) * ‖x‖ ^ (2 * α - 1) := by rw [hr]
            calc ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * (ENNReal.ofReal (‖x‖ / 2) * I₁)
                = (ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2) * ENNReal.ofReal (‖x‖ / 2)) * I₁ := by ring
              _ = ENNReal.ofReal ((C₁ * ‖x‖ ^ (α - 1)) ^ 2 * (‖x‖ / 2)) * I₁ := by
                  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              _ = ENNReal.ofReal ((C₁ ^ 2 / 2) * ‖x‖ ^ (2 * α - 1)) * I₁ := by rw [hpow_comb]
              _ = (ENNReal.ofReal (C₁ ^ 2 / 2) * ENNReal.ofReal (‖x‖ ^ (2 * α - 1))) * I₁ := by
                  rw [ENNReal.ofReal_mul (by positivity)]
              _ = ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by ring
    -- Far part: on S_far, ‖y‖ ≤ ‖x‖ and ‖y - x‖ ≥ ‖x‖/2, so integrand ≤ 32 M₀² ‖x‖^(2α - 3)
    have hfar_le : ∫⁻ y in S_far, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) ≤
        ENNReal.ofReal (32 * Real.pi * M₀ ^ 2) * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by
      have hmeas_far : MeasurableSet S_far :=
        (hm.inter Metric.isClosed_closedBall.measurableSet).diff Metric.isOpen_ball.measurableSet
      have hpt_far : ∀ y ∈ S_far,
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) ≤
            ENNReal.ofReal (32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3)) := by
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hy_le : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.1.2
        have hy_far : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have : ¬ ‖y - x‖ < ‖x‖ / 2 := by simpa [S_near, Metric.mem_ball, dist_eq_norm] using hy.2
          rw [norm_sub_rev]; exact le_of_not_gt this
        have hdiff_le : |h x - h y| ≤ 2 * M₀ * ‖x‖ ^ α := by
          have h1 : |h x| ≤ M₀ * ‖x‖ ^ α := hh_bound x
          have h2 : |h y| ≤ M₀ * ‖x‖ ^ α :=
            (hh_bound y).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg y) hy_le hα.le) hM₀_pos.le)
          linarith [abs_sub (h x) (h y)]
        have hnum : (h x - h y) ^ 2 ≤ 4 * M₀ ^ 2 * ‖x‖ ^ (2 * α) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
          rw [sq_abs, mul_pow, mul_pow, ← Real.rpow_natCast (‖x‖ ^ α) 2,
            ← Real.rpow_mul hx_pos.le] at h1
          have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
          have h3 : α * (2 : ℕ) = 2 * α := by push_cast; ring
          rwa [h2, h3] at h1
        have hden : (‖x‖ / 2) ^ 3 ≤ ‖x - y‖ ^ 3 :=
          pow_le_pow_left₀ (half_pos hx_pos).le hy_far 3
        calc (h x - h y) ^ 2 / ‖x - y‖ ^ 3
            ≤ (4 * M₀ ^ 2 * ‖x‖ ^ (2 * α)) / (‖x‖ / 2) ^ 3 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3) := by
              rw [Real.rpow_sub hx_pos, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              field_simp [hx_pos.ne']; ring
      have hvol_far : volume S_far ≤ ENNReal.ofReal (Real.pi * ‖x‖ ^ 2) := by
        have hsub : S_far ⊆ Metric.closedBall (0 : R2) ‖x‖ := fun _ hy => hy.1.2
        have hcl_eq : volume (Metric.closedBall (0 : R2) ‖x‖) = ENNReal.ofReal (Real.pi * ‖x‖ ^ 2) := by
          have hdiff_sph : Metric.closedBall (0 : R2) ‖x‖ \ Metric.ball (0 : R2) ‖x‖ =
              Metric.sphere (0 : R2) ‖x‖ := Metric.closedBall_sdiff_ball
          have hvol_sph : volume (Metric.sphere (0 : R2) ‖x‖) = 0 :=
            Measure.addHaar_sphere volume (0 : R2) ‖x‖
          have hle_u : Metric.closedBall (0 : R2) ‖x‖ ⊆
              Metric.ball (0 : R2) ‖x‖ ∪ Metric.sphere (0 : R2) ‖x‖ := fun z hz => by
            by_cases hb : z ∈ Metric.ball (0 : R2) ‖x‖
            · exact Or.inl hb
            · right; rw [← hdiff_sph]; exact ⟨hz, hb⟩
          apply le_antisymm
          · calc volume (Metric.closedBall (0 : R2) ‖x‖)
                ≤ volume (Metric.ball (0 : R2) ‖x‖) + volume (Metric.sphere (0 : R2) ‖x‖) :=
                  (measure_mono hle_u).trans (measure_union_le _ _)
              _ = ENNReal.ofReal (Real.pi * ‖x‖ ^ 2) := by
                  rw [hvol_sph, add_zero, volume_ball_R2 0 hx_pos.le]
          · rw [← volume_ball_R2 0 hx_pos.le]
            exact measure_mono Metric.ball_subset_closedBall
        exact (measure_mono hsub).trans hcl_eq.le
      calc ∫⁻ y in S_far, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
          ≤ ∫⁻ _ in S_far, ENNReal.ofReal (32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3)) :=
            setLIntegral_mono' hmeas_far hpt_far
        _ = ENNReal.ofReal (32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3)) * volume S_far := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3)) *
              ENNReal.ofReal (Real.pi * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hvol_far bot_le
        _ = ENNReal.ofReal (32 * Real.pi * M₀ ^ 2) * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr : ‖x‖ ^ (2 * α - 3) * ‖x‖ ^ 2 = ‖x‖ ^ (2 * α - 1) := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]
              congr 1; norm_num; ring
            calc 32 * M₀ ^ 2 * ‖x‖ ^ (2 * α - 3) * (Real.pi * ‖x‖ ^ 2)
                = 32 * Real.pi * M₀ ^ 2 * (‖x‖ ^ (2 * α - 3) * ‖x‖ ^ 2) := by ring
              _ = 32 * Real.pi * M₀ ^ 2 * ‖x‖ ^ (2 * α - 1) := by rw [hr]
    calc ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖,
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
        ≤ ∫⁻ y in S_near ∪ S_far, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) :=
          lintegral_mono_set hsplit_sub
      _ ≤ (∫⁻ y in S_near, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) +
          (∫⁻ y in S_far, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) :=
          lintegral_union_le _ _ _
      _ ≤ (ENNReal.ofReal (C₁ ^ 2 / 2) * I₁) * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) +
          ENNReal.ofReal (32 * Real.pi * M₀ ^ 2) * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) :=
          add_le_add hnear_le hfar_le
      _ = (ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ + ENNReal.ofReal (32 * Real.pi * M₀ ^ 2)) *
          ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := by ring
  -- Step 4: Integrate ‖x‖^(2α - 1) over Ω (finite since 2α - 1 > -1!) and double by symmetry
  have hpow_int_lt : ∫⁻ x in Ω, ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) < ⊤ := by
    have hpt : ∀ x ∈ Ω, ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) ≤
        ENNReal.ofReal (1 / ‖x‖) + ENNReal.ofReal (R ^ (2 * α)) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        by_cases h2α : 2 * α - 1 = 0
        · rw [h2α, norm_zero, Real.rpow_zero]
          refine le_trans ?_ le_add_self
          exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hR_ge1 (by positivity))
        · rw [norm_zero, Real.zero_rpow h2α, ENNReal.ofReal_zero]; exact bot_le
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hx
        by_cases hx1 : ‖x‖ ≤ 1
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
          have h1 : ‖x‖ ^ (2 * α - 1) ≤ ‖x‖ ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith)
          rwa [Real.rpow_neg_one, ← one_div] at h1
        · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
          have hge1 : 1 ≤ ‖x‖ := le_of_not_ge hx1
          calc ‖x‖ ^ (2 * α - 1) ≤ ‖x‖ ^ (2 * α) :=
                Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
            _ ≤ R ^ (2 * α) := Real.rpow_le_rpow hx_pos.le hx_le (by positivity)
    have hball_R : ∫⁻ x in Ω, ENNReal.ofReal (1 / ‖x‖) < ⊤ := by
      have hsub : Ω ⊆ Metric.ball (0 : R2) (R + 1) :=
        hΩ_sub.trans (Metric.closedBall_subset_ball (by linarith))
      calc ∫⁻ x in Ω, ENNReal.ofReal (1 / ‖x‖)
          ≤ ∫⁻ x in Metric.ball (0 : R2) (R + 1), ENNReal.ofReal (1 / ‖x‖) :=
            lintegral_mono_set hsub
        _ = ENNReal.ofReal (R + 1) * I₁ := lintegral_inv_norm_ball_eq (R + 1) (by positivity)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt
    have hmeas1 : Measurable (fun x : R2 => ENNReal.ofReal (1 / ‖x‖)) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.div continuous_norm.measurable)
    calc ∫⁻ x in Ω, ENNReal.ofReal (‖x‖ ^ (2 * α - 1))
        ≤ ∫⁻ x in Ω, (ENNReal.ofReal (1 / ‖x‖) + ENNReal.ofReal (R ^ (2 * α))) :=
          setLIntegral_mono' hm hpt
      _ = (∫⁻ x in Ω, ENNReal.ofReal (1 / ‖x‖)) + ENNReal.ofReal (R ^ (2 * α)) * volume Ω := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hball_R, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_fin⟩
  -- Combine both halves {‖y‖ ≤ ‖x‖} and {‖x‖ ≤ ‖y‖} via Tonelli!
  have hhalf_int_lt :
      (∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖,
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) < ⊤ := by
    set K_const : ENNReal := ENNReal.ofReal (C₁ ^ 2 / 2) * I₁ + ENNReal.ofReal (32 * Real.pi * M₀ ^ 2)
    have hK_lt : K_const < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt, ENNReal.ofReal_lt_top⟩
    have hae_nz : ∀ᵐ x : R2 ∂volume.restrict Ω, x ∈ Ω ∧ x ≠ 0 := by
      have hnz : ∀ᵐ x : R2 ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hnz] with x hx h0
      exact ⟨hx, h0⟩
    have hmono : (∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖,
        ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) ≤
        ∫⁻ x in Ω, K_const * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) :=
      lintegral_mono_ae (hae_nz.mono fun x ⟨hx, h0⟩ => hhalf_bound x hx h0)
    calc (∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖,
          ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3))
        ≤ ∫⁻ x in Ω, K_const * ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) := hmono
      _ = K_const * ∫⁻ x in Ω, ENNReal.ofReal (‖x‖ ^ (2 * α - 1)) :=
          lintegral_const_mul' _ _ hK_lt.ne
      _ < ⊤ := ENNReal.mul_lt_top hK_lt hpow_int_lt
  have hgag : gagliardoEnergyENN Ω h < ⊤ := by
    unfold gagliardoEnergyENN
    let F : R2 → R2 → ENNReal := fun x y => ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)
    have hF_meas : Measurable (Function.uncurry F) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((hcont.measurable.comp measurable_fst).sub (hcont.measurable.comp measurable_snd)).pow_const 2).div
          (((continuous_fst.sub continuous_snd).norm.measurable).pow_const 3))
    have hF_symm : ∀ x y : R2, F x y = F y x := fun x y => by
      unfold F; rw [norm_sub_rev]; congr 2; ring
    let A_le : Set (R2 × R2) := {p : R2 × R2 | ‖p.2‖ ≤ ‖p.1‖}
    let A_ge : Set (R2 × R2) := {p : R2 × R2 | ‖p.1‖ ≤ ‖p.2‖}
    have hA_le_m : MeasurableSet A_le :=
      measurableSet_le (continuous_norm.measurable.comp measurable_snd)
        (continuous_norm.measurable.comp measurable_fst)
    have hA_ge_m : MeasurableSet A_ge :=
      measurableSet_le (continuous_norm.measurable.comp measurable_fst)
        (continuous_norm.measurable.comp measurable_snd)
    have hsplit_F : ∀ x y : R2,
        F x y ≤ A_le.indicator (Function.uncurry F) (x, y) +
                A_ge.indicator (Function.uncurry F) (x, y) := fun x y => by
      rcases le_total ‖y‖ ‖x‖ with hle | hge
      · have h1 : (x, y) ∈ A_le := hle
        rw [Set.indicator_of_mem h1]; exact le_self_add
      · have h2 : (x, y) ∈ A_ge := hge
        rw [Set.indicator_of_mem h2]; exact le_add_self
    have hpart1 : (∫⁻ x in Ω, ∫⁻ y in Ω, A_le.indicator (Function.uncurry F) (x, y)) =
        ∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖, F x y := by
      congr 1; ext x
      rw [Set.inter_comm, ← Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      congr 1; ext y
      by_cases hy : ‖y‖ ≤ ‖x‖
      · have h1 : (x, y) ∈ A_le := hy
        have h2 : y ∈ Metric.closedBall (0 : R2) ‖x‖ := by simpa [Metric.mem_closedBall] using hy
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (x, y) ∉ A_le := hy
        have h2 : y ∉ Metric.closedBall (0 : R2) ‖x‖ := by simpa [Metric.mem_closedBall] using hy
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hpart2 : (∫⁻ x in Ω, ∫⁻ y in Ω, A_ge.indicator (Function.uncurry F) (x, y)) =
        ∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖, F x y := by
      let G_ge : R2 → R2 → ENNReal := fun x y => A_ge.indicator (Function.uncurry F) (x, y)
      have hG_meas : AEMeasurable (Function.uncurry G_ge)
          ((volume.restrict Ω).prod (volume.restrict Ω)) :=
        (hF_meas.indicator hA_ge_m).aemeasurable
      have hswap := lintegral_lintegral_swap (μ := volume.restrict Ω) (ν := volume.restrict Ω) hG_meas
      change (∫⁻ x in Ω, ∫⁻ y in Ω, G_ge x y) = _
      rw [hswap, ← hpart1]
      congr 1; ext y; congr 1; ext x
      dsimp only [G_ge]
      by_cases hxy : ‖x‖ ≤ ‖y‖
      · have h1 : (x, y) ∈ A_ge := hxy
        have h2 : (y, x) ∈ A_le := hxy
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hF_symm]
      · have h1 : (x, y) ∉ A_ge := hxy
        have h2 : (y, x) ∉ A_le := hxy
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hmeas_p1 : Measurable (fun x : R2 => ∫⁻ y in Ω, A_le.indicator (Function.uncurry F) (x, y)) :=
      (hF_meas.indicator hA_le_m).lintegral_prod_right'
    have hmeas_p2 : Measurable (fun x : R2 => ∫⁻ y in Ω, A_ge.indicator (Function.uncurry F) (x, y)) :=
      (hF_meas.indicator hA_ge_m).lintegral_prod_right'
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, F x y
        ≤ ∫⁻ x in Ω, ∫⁻ y in Ω,
            (A_le.indicator (Function.uncurry F) (x, y) +
             A_ge.indicator (Function.uncurry F) (x, y)) :=
          lintegral_mono fun x => lintegral_mono fun y => hsplit_F x y
      _ = (∫⁻ x in Ω, ∫⁻ y in Ω, A_le.indicator (Function.uncurry F) (x, y)) +
          (∫⁻ x in Ω, ∫⁻ y in Ω, A_ge.indicator (Function.uncurry F) (x, y)) := by
          have hinner_add : ∀ x : R2,
              (∫⁻ y in Ω, (A_le.indicator (Function.uncurry F) (x, y) +
                A_ge.indicator (Function.uncurry F) (x, y))) =
              (∫⁻ y in Ω, A_le.indicator (Function.uncurry F) (x, y)) +
              (∫⁻ y in Ω, A_ge.indicator (Function.uncurry F) (x, y)) := fun x =>
            lintegral_add_left ((hF_meas.indicator hA_le_m).comp (measurable_const.prodMk measurable_id)) _
          simp_rw [hinner_add]
          exact lintegral_add_left hmeas_p1 _
      _ = (∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖, F x y) +
          (∫⁻ x in Ω, ∫⁻ y in Ω ∩ Metric.closedBall (0 : R2) ‖x‖, F x y) := by
          rw [hpart1, hpart2]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hhalf_int_lt, hhalf_int_lt⟩
  exact ⟨hmemLp, hgag⟩

/-- **Theorem 3(a) — Complete Unified Version for ALL $\alpha > 0$ Homogeneous Profiles
in $C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$ (ZERO `h₂` / `hg` premises!):**
Automatically derives `MemLp h 2 (volume.restrict Ω)` and `gagliardoEnergyENN Ω h < ⊤` via
`memLp_and_gagliardo_lt_top_of_homogeneous` for EVERY $\alpha > 0$, then delivers BOTH:
1. The full dilation-derivative theorem (`thm_3a_by_dilation`: quadratic identity, exact
   nonnegative square deficit, ceiling $F \le \mathcal{B}_\alpha$, and equality criterion), AND
2. The Hadamard boundary-flux link (via `thm_3a_dilation_subcritical_regimes`: equating $\Delta = 2wA - \int G_{\mathrm{loc}}(x\cdot\hat{n})\,d\mu_B$
   and proving $F \le \mathcal{B}_\alpha$ in all three paper regimes)! -/
theorem thm_3a_homogeneous_complete {B : Type*} [MeasurableSpace B]
    {E α w : ℝ} {hE : 0 < E} (hα : 0 < α)
    (D : FractionalSobolevData E hE) (C : CoulombDualEstimate)
    {Ω : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hp : 0 < volume Ω)
    (P : PatchInput Ω) (X : ExtensionInput Ω)
    {h : R2 → ℝ} (hcont : Continuous h)
    (hdiff : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) {(0 : R2)}ᶜ)
    (hn : ∀ x, 0 ≤ h x) (hom : ∀ t : ℝ, 0 < t → ∀ x, h (t • x) = t ^ α * h x)
    (hU : 0 < (unrestrictedEnergy E Ω h).toReal) :
    let K := (K_varENN E Ω).toReal
    let U := (unrestrictedEnergy E Ω h).toReal
    let A := volume.real Ω
    ∃ μ : Measure R2, IsProbabilityMeasure μ ∧ μ ≪ volume.restrict Ω ∧
      planarEnergy μ = planarInf (closure Ω) ∧
      let d₀ := ∫ x, h x ∂μ
      0 < K ∧ 0 ≤ d₀ ∧ 0 < α * K * d₀ + S_alpha α K U ∧
      ∀ d : ℝ,
        let F := K * (d₀ - d)
        let πd := fun t : ℝ => patchPotential E w (t • Ω) h d
        let Δ := -deriv πd 1
        HasDerivAt πd (-Δ) 1 ∧
        (1 + 2 * α) * U + α * F * d₀ + F ^ 2 / (2 * K) + Δ = 2 * w * A ∧
        B_alpha w α K A d₀ U - F =
          ((F - S_alpha α K U) ^ 2 + 2 * K * Δ) / (2 * (α * K * d₀ + S_alpha α K U)) ∧
        (0 ≤ Δ → F ≤ B_alpha w α K A d₀ U ∧
          (F = B_alpha w α K A d₀ U ↔ F = S_alpha α K U ∧ Δ = 0)) ∧
        (∀ (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ),
          (1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = A →
          Integrable (fun s : B => inner ℝ (pos s) (normal s)) μB →
          Integrable (fun s : B => G_loc s * inner ℝ (pos s) (normal s)) μB →
          HasDerivAt (fun t : ℝ => sInf (traceValues E (t • Ω) h d))
            (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1 →
          Δ = 2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
          ((∀ s : B, G_loc s = w) → Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
          ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w * A) →
            Δ = 0 ∧ F ≤ B_alpha w α K A d₀ U) ∧
          ((∀ s : B, 0 ≤ inner ℝ (pos s) (normal s)) → (∀ s : B, G_loc s ≤ w) →
            0 ≤ Δ ∧ F ≤ B_alpha w α K A d₀ U)) := by
  intro K U A
  obtain ⟨h₂, hg⟩ := memLp_and_gagliardo_lt_top_of_homogeneous hα ho.measurableSet hbdd
    hcont hdiff hfderiv_cont hom
  obtain ⟨μ, hμ, hac, he, hK, hd₀, hden, hrest⟩ :=
    thm_3a_by_dilation hα D C ho hp P X h₂ hg hn hom hU w
  refine ⟨μ, hμ, hac, he, hK, hd₀, hden, fun d => ?_⟩
  obtain ⟨hder, hquad, hdef, hceil⟩ := hrest d
  refine ⟨hder, hquad, hdef, hceil, fun μB pos normal G_loc hdiv hint_geom hint_G hHadamard => ?_⟩
  have hvol_deriv : HasDerivAt (fun t : ℝ => w * volume.real (t • Ω)) (2 * w * A) 1 := by
    have hd : HasDerivAt (fun t : ℝ => w * (t ^ 2 * A)) (2 * w * A) 1 := by
      have hsq := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const A).const_mul w
      convert hsq using 1; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht.le, ENNReal.toReal_mul,
      show Module.finrank ℝ R2 = 2 by simp [R2], ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hpi_deriv : HasDerivAt (fun t : ℝ => patchPotential E w (t • Ω) h d)
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) - 2 * w * A) 1 :=
    hHadamard.sub hvol_deriv
  have hΔ_eq : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 =
      2 * w * A - ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB := by
    rw [hpi_deriv.deriv]; ring
  obtain ⟨hreg1, hreg2, hreg3⟩ :=
    thm_3a_dilation_subcritical_regimes (w := w) μB pos normal G_loc hdiv hint_geom hint_G
  refine ⟨hΔ_eq, ?_, ?_, ?_⟩
  · intro hGw
    have h0 : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 = 0 := by
      rw [hΔ_eq]; exact hreg1 hGw
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstat
    have h0 : -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 = 0 := by
      rw [hΔ_eq]; exact hreg2 hstat
    exact ⟨h0, (hceil h0.ge).1⟩
  · intro hstar hGw
    have hnn : 0 ≤ -deriv (fun t : ℝ => patchPotential E w (t • Ω) h d) 1 := by
      rw [hΔ_eq]; exact hreg3 hstar hGw
    exact ⟨hnn, (hceil hnn).1⟩

/-- **Theorem 1(c) — Complete Sharp-JKR Virial Law for ALL Positively $\alpha$-Homogeneous
Profiles $h \in C^0(\mathbb{R}^2) \cap C^1(\mathbb{R}^2 \setminus \{0\})$ ($\alpha > 0$, including
singular cones $\alpha = 1$ and cusps $0 < \alpha < 1$ with $0 \in \Omega$!):**
Automatically derives $h, \mathbf{x}\cdot\nabla h \in H^{1/2}(U)$ from `memLp_and_gagliardo_lt_top_of_homogeneous`
and Euler's identity $\mathbf{x}\cdot\nabla h = \alpha h$ off the origin, builds the $C^1$ extension
curve in $\dot{H}^{1/2}$ via `thm_1c_from_Hhalf_profile`, and proves the sharp-JKR virial identity
with ZERO `w`, `w'`, `h₂`, `hg`, or `C¹(ℝ²)` premises and actual area `volume.real Ω`! -/
theorem thm_1c_homogeneous_complete {B : Type*} [MeasurableSpace B]
    {E α w_adh d : ℝ} {hE : 0 < E} (hα : 0 < α)
    (D : FractionalSobolevData E hE)
    {Ω U : Set R2} (ho : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hf : volume Ω < ⊤)
    (hU : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_fin : volume U < ⊤)
    (hsub : closure Ω ⊆ U) (X : ExtensionInput U)
    {h : R2 → ℝ} (hcont : Continuous h)
    (hdiff : ∀ x : R2, x ≠ 0 → DifferentiableAt ℝ h x)
    (hfderiv_cont : ContinuousOn (fderiv ℝ h) {(0 : R2)}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ x : R2, h (t • x) = t ^ α * h x)
    (μB : Measure B) (pos normal : B → R2) (G_loc : B → ℝ)
    (hHadamard : HasDerivAt (fun lam1 => E_twoParam E Ω h d lam1 1)
      (∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB) 1) :
    ∃ (u₀ g_ext : R2 → ℝ),
      FiniteField u₀ ∧ FiniteField g_ext ∧
      (∀ᵐ x ∂volume.restrict Ω, u₀ x = d - h x) ∧
      (∀ᵐ x ∂volume.restrict Ω, g_ext x = α * h x) ∧
      U_el E u₀ = E_pullback E Ω h d 1 ∧
      E_pullback E Ω h d 1 - B_el E u₀ g_ext =
        ∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB ∧
      ((∫ s : B, G_loc s * inner ℝ (pos s) (normal s) ∂μB = 2 * w_adh * volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) ∧
      ((∀ s : B, G_loc s = w_adh) →
        ((1 / 2) * ∫ s : B, inner ℝ (pos s) (normal s) ∂μB = volume.real Ω) →
        E_pullback E Ω h d 1 - B_el E u₀ g_ext = 2 * w_adh * volume.real Ω) := by
  -- Euler's identity: for every x ≠ 0, fderiv ℝ h x x = α * h x!
  have heuler : ∀ x : R2, x ≠ 0 → fderiv ℝ h x x = α * h x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => h (t • x)) (fderiv ℝ h x x) 1 := by
      have hf1 : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ) • x) := by
        simpa using (hdiff x hx).hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => h (t • x)) (fderiv ℝ h x ((1 : ℝ) • x)) 1 :=
        hf1.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
      simpa using hcomp
    have h2 : HasDerivAt (fun t : ℝ => h (t • x)) (α * h x) 1 := by
      have hpow : HasDerivAt (fun t : ℝ => t ^ α * h x) (α * h x) 1 := by
        have hp := (Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)).mul_const (h x)
        simpa using hp
      refine hpow.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact hom t ht x
    exact h1.unique h2
  have hh0 : h 0 = 0 := by
    have h2 := hom 2 (by norm_num) 0
    rw [smul_zero] at h2
    have hne : (2 : ℝ) ^ α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_rpow (by norm_num) hα))
    exact (mul_eq_zero.mp (show ((2 : ℝ) ^ α - 1) * h 0 = 0 by linarith)).resolve_left hne
  -- Note fderiv ℝ h x x = α * h x for EVERY x : R2 (at x = 0, both are 0!)
  have heuler_all : ∀ x : R2, fderiv ℝ h x x = α * h x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [hh0]
    · exact heuler x hx
  obtain ⟨hh_L2, hh_gag⟩ := memLp_and_gagliardo_lt_top_of_homogeneous hα hU.measurableSet hU_bdd
    hcont hdiff hfderiv_cont hom
  have hrh_eq : (fun x : R2 => fderiv ℝ h x x) = fun x => α * h x := funext heuler_all
  have hrh_meas : Measurable (fun x : R2 => fderiv ℝ h x x) := by
    rw [hrh_eq]; exact measurable_const.mul hcont.measurable
  have hrh_L2 : MemLp (fun x : R2 => fderiv ℝ h x x) 2 (volume.restrict U) := by
    rw [hrh_eq]; exact hh_L2.const_mul α
  have hrh_gag : gagliardoEnergyENN U (fun x : R2 => fderiv ℝ h x x) < ⊤ := by
    rw [hrh_eq]
    have hscale : gagliardoEnergyENN U (fun x => α * h x) =
        ENNReal.ofReal (α ^ 2) * gagliardoEnergyENN U h := by
      unfold gagliardoEnergyENN
      have hinner : ∀ x : R2,
          (∫⁻ y in U, ENNReal.ofReal ((α * h x - α * h y) ^ 2 / ‖x - y‖ ^ 3)) =
          ENNReal.ofReal (α ^ 2) * ∫⁻ y in U, ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3) := by
        intro x
        have hm_y : Measurable (fun y : R2 => ENNReal.ofReal ((h x - h y) ^ 2 / ‖x - y‖ ^ 3)) :=
          (((measurable_const.sub hcont.measurable).pow_const 2).div
            ((continuous_const.sub continuous_id).norm.pow 3).measurable).ennreal_ofReal
        rw [← lintegral_const_mul _ hm_y]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg α)]
        congr 1; ring
      simp_rw [hinner]
      exact lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := volume.restrict U)
        ((((hcont.measurable.comp measurable_fst).sub (hcont.measurable.comp measurable_snd)).pow_const 2 |>.div
          ((continuous_fst.sub continuous_snd).norm.pow 3).measurable).ennreal_ofReal))
    rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_gag
  obtain ⟨u₀, g_ext, hu₀_fin, hg_fin, hu₀_tr, hg_tr, hU_eq, hmain, hstat, hGw⟩ :=
    thm_1c_from_Hhalf_profile (w_adh := w_adh) D ho hbdd hf hU hU_fin hsub X
      (fun z _ hz => hdiff z hz) (hfderiv_cont.mono fun _ h => h.2)
      hh_L2 hh_gag hrh_meas hrh_L2 hrh_gag μB pos normal G_loc hHadamard
  refine ⟨u₀, g_ext, hu₀_fin, hg_fin, hu₀_tr, ?_, hU_eq, hmain, hstat, hGw⟩
  filter_upwards [hg_tr] with x hx
  rwa [heuler_all] at hx

end AdhesionContactLaw.Paper
