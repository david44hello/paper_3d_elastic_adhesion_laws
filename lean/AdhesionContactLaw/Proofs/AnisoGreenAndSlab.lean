-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.Core
public import AdhesionContactLaw.Defs.HalfSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Theorem 6(a) Real-Space Green's Function (`eq:thm6a_green`) and
# Theorem 6(b) 21-Constant Bonded 3D Slab Envelope Theorem & Zero-Extension Monotonicity

1. `aniso_green_abel_limit`: Rigorous Abel-regularized evaluation of the 2D inverse Fourier
   transform of $\widehat{G}_{33}(\mathbf{q}) = \gamma(\hat{\mathbf{q}}) / |\mathbf{q}|$:
   - Exact radial Laplace–Fourier integral for every $\varepsilon > 0$,
   - Identical vanishing of the imaginary part from evenness $\gamma(-\hat{\mathbf{q}}) = \gamma(\hat{\mathbf{q}})$,
   - Exact closed-form antiderivative $\arctan\!\big(\frac{\sqrt{1+\varepsilon^2}}{\varepsilon}\tan\psi\big)$
     giving $\int_{-\pi/2}^{\pi/2} \frac{\varepsilon}{\varepsilon^2 + \sin^2\psi}\,d\psi = \frac{\pi}{\sqrt{1+\varepsilon^2}}$,
   - Exact limit $\lim_{\varepsilon \to 0^+} G_{33}^{(\varepsilon)}(\mathbf{x}) = \frac{\gamma(\hat{\mathbf{t}})}{2\pi |\mathbf{x}|}$
     with $\hat{\mathbf{t}} = \hat{\mathbf{e}}_3 \times \hat{\mathbf{x}} \perp \hat{\mathbf{x}}$ (`eq:thm6a_green`).
2. `FourierScaling2D`: General Plancherel / tempered-distribution 2D Fourier transform interface
   valid for all $u \in \dot{H}^{1/2}(\mathbb{R}^2)$ and $\mathcal{V}_H$ (removing the $u \in L^1$ limitation).
3. `envelope_hasDerivAt_quadratic_family`: Complete Hilbert-space Envelope Theorem proving
   Lipschitz continuity of the minimizer and continuous differentiability of
   the minimum for finite coefficient families. Its hypotheses are verified
   for the compressible slab in `BondedSlab.lean`.
4. `slab_integral_3d_scale` and `slab_integral_zero_extension`: Concrete 3D slab integral scaling
   $U_{\mathrm{slab}}^{(H)}[u_\lambda] = \lambda^{-1} U_{\mathrm{slab}}^{(\lambda H)}[u]$ and
   zero-extension energy preservation on $\mathbb{R}^2 \times (0, H_1) \hookrightarrow \mathbb{R}^2 \times (0, H_2)$.
-/

/-! ### Part 1: Real-Space Anisotropic Surface Green's Function (`eq:thm6a_green`) -/

/-- Exact radial Abel-regularized inverse-Fourier integral for $\varepsilon > 0$, $r > 0$:
$\int_0^\infty e^{(-\varepsilon + i \cos\psi) q r}\,dq = \frac{1}{r(\varepsilon - i\cos\psi)}
= \frac{\varepsilon}{r(\varepsilon^2 + \cos^2\psi)} + i\,\frac{\cos\psi}{r(\varepsilon^2 + \cos^2\psi)}$. -/
theorem radial_abel_fourier_integral {ε r ψ : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    (∫ q in Set.Ioi (0 : ℝ),
      Complex.exp (((-(ε * r) : ℝ) + Complex.I * ((r * Real.cos ψ : ℝ) : ℂ)) * (q : ℂ))) =
    ((ε / (r * (ε ^ 2 + Real.cos ψ ^ 2)) : ℝ) : ℂ) +
      Complex.I * ((Real.cos ψ / (r * (ε ^ 2 + Real.cos ψ ^ 2)) : ℝ) : ℂ) := by
  set c : ℂ := ((-(ε * r) : ℝ) : ℂ) + Complex.I * ((r * Real.cos ψ : ℝ) : ℂ)
  have hc_re : c.re = -(ε * r) := by
    simp only [c, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hc_im : c.im = r * Real.cos ψ := by
    simp only [c, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero]
  have hc_re_neg : c.re < 0 := by rw [hc_re]; nlinarith
  have hc_ne : c ≠ 0 := fun h => by rw [h] at hc_re_neg; simp at hc_re_neg
  have hint := integral_exp_mul_complex_Ioi hc_re_neg (0 : ℝ)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hint
  have hrew : (fun q : ℝ => Complex.exp (c * (q : ℂ))) =
      fun q : ℝ => Complex.exp (((-(ε * r) : ℝ) + Complex.I * ((r * Real.cos ψ : ℝ) : ℂ)) * (q : ℂ)) := rfl
  rw [← hrew, hint]
  have hden : r * (ε ^ 2 + Real.cos ψ ^ 2) ≠ 0 := by positivity
  apply Complex.ext
  · rw [neg_div, Complex.neg_re, one_div, Complex.inv_re, Complex.normSq_apply,
      hc_re, hc_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    field_simp [hden, hr.ne']
  · rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.normSq_apply,
      hc_re, hc_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    field_simp [hden, hr.ne']

/-- Oddness cancellation: for any $\pi$-periodic continuous compliance $\gamma(\alpha + \pi) = \gamma(\alpha)$,
the imaginary part of the Abel-regularized inverse Fourier integral vanishes identically! -/
theorem aniso_green_imag_eq_zero {γ : ℝ → ℝ} (hγ_cont : Continuous γ)
    (hγ_pi : ∀ α : ℝ, γ (α + Real.pi) = γ α)
    {ε r θ : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      γ α * (Real.cos (α - θ) / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)))) = 0 := by
  let f : ℝ → ℝ := fun α => γ α * (Real.cos (α - θ) / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)))
  have hf_cont : Continuous f := by
    unfold f
    refine hγ_cont.mul ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).div
      (continuous_const.mul (continuous_const.add
        ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2))) fun α => by positivity)
  have hsplit : (∫ α in (0 : ℝ)..(2 * Real.pi), f α) =
      (∫ α in (0 : ℝ)..Real.pi, f α) + (∫ α in Real.pi..(2 * Real.pi), f α) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hshift : (∫ α in Real.pi..(2 * Real.pi), f α) = ∫ α in (0 : ℝ)..Real.pi, f (α + Real.pi) := by
    have h := intervalIntegral.integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at h
    exact h.symm
  have hodd : ∀ α : ℝ, f (α + Real.pi) = -f α := fun α => by
    unfold f
    have hcos : Real.cos (α + Real.pi - θ) = -Real.cos (α - θ) := by
      rw [show α + Real.pi - θ = (α - θ) + Real.pi by ring, Real.cos_add_pi]
    rw [hγ_pi α, hcos, neg_sq]
    ring
  rw [hsplit, hshift]
  simp_rw [hodd, intervalIntegral.integral_neg]
  ring

/-- Exact closed-form integral of the periodic Cauchy/Poisson kernel on $(-\pi/2, \pi/2)$:
$\int_{-\pi/2}^{\pi/2} \frac{\varepsilon}{\varepsilon^2 + \sin^2\psi}\,d\psi = \frac{\pi}{\sqrt{1 + \varepsilon^2}}$
for every $\varepsilon > 0$. -/
theorem integral_cauchy_sin_sq {ε : ℝ} (hε : 0 < ε) :
    (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), ε / (ε ^ 2 + Real.sin ψ ^ 2)) =
      Real.pi / Real.sqrt (1 + ε ^ 2) := by
  set s : ℝ := Real.sqrt (1 + ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  set c : ℝ := s / ε
  have hc_pos : 0 < c := div_pos hs_pos hε
  -- Antiderivative F(ψ) = (1 / s) * arctan (c * tan ψ) on (-π/2, π/2)
  let F : ℝ → ℝ := fun ψ => s⁻¹ * Real.arctan (c * Real.tan ψ)
  have hderiv : ∀ ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (ε / (ε ^ 2 + Real.sin ψ ^ 2)) ψ := by
    intro ψ ⟨hψ1, hψ2⟩
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨hψ1, hψ2⟩
    have htan : HasDerivAt Real.tan (1 / Real.cos ψ ^ 2) ψ := Real.hasDerivAt_tan hcos_pos.ne'
    have hctan : HasDerivAt (fun t => c * Real.tan t) (c * (1 / Real.cos ψ ^ 2)) ψ :=
      htan.const_mul c
    have harc : HasDerivAt (fun t => Real.arctan (c * Real.tan t))
        ((1 / (1 + (c * Real.tan ψ) ^ 2)) * (c * (1 / Real.cos ψ ^ 2))) ψ :=
      HasDerivAt.comp (h₂ := Real.arctan) ψ (Real.hasDerivAt_arctan (c * Real.tan ψ)) hctan
    have hF := harc.const_mul s⁻¹
    convert hF using 1
    rw [Real.tan_eq_sin_div_cos]
    have htrig : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
    have hden_pos : 0 < ε ^ 2 + Real.sin ψ ^ 2 := by positivity
    have h1 : 1 + (c * (Real.sin ψ / Real.cos ψ)) ^ 2 =
        (ε ^ 2 + Real.sin ψ ^ 2) / (ε ^ 2 * Real.cos ψ ^ 2) := by
      unfold c
      field_simp [hε.ne', hcos_pos.ne']
      nlinarith [hs_sq, htrig]
    rw [h1]
    unfold c
    field_simp [hs_pos.ne', hε.ne', hcos_pos.ne', hden_pos.ne']
  -- Compute limits on [-π/2 + δ, π/2 - δ] and send δ → 0⁺!
  have hf_cont : Continuous (fun ψ : ℝ => ε / (ε ^ 2 + Real.sin ψ ^ 2)) :=
    continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2)) fun ψ => by positivity
  have hI_tend : Tendsto
      (fun δ : ℝ => ∫ ψ in (-(Real.pi / 2) + δ)..(Real.pi / 2 - δ), ε / (ε ^ 2 + Real.sin ψ ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), ε / (ε ^ 2 + Real.sin ψ ^ 2))) := by
    have h1 : Tendsto (fun δ : ℝ => -(Real.pi / 2) + δ) (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
      have hc : Continuous (fun δ : ℝ => -(Real.pi / 2) + δ) := continuous_const.add continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ => Real.pi / 2 - δ) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
      have hc : Continuous (fun δ : ℝ => Real.pi / 2 - δ) := continuous_const.sub continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hprim : Continuous (fun x : ℝ => ∫ ψ in (0 : ℝ)..x, ε / (ε ^ 2 + Real.sin ψ ^ 2)) :=
      intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    have hlim := ((hprim.tendsto _).comp h2).sub ((hprim.tendsto _).comp h1)
    have heq_fn : ∀ δ : ℝ,
        (∫ ψ in (0 : ℝ)..(Real.pi / 2 - δ), ε / (ε ^ 2 + Real.sin ψ ^ 2)) -
        (∫ ψ in (0 : ℝ)..(-(Real.pi / 2) + δ), ε / (ε ^ 2 + Real.sin ψ ^ 2)) =
        ∫ ψ in (-(Real.pi / 2) + δ)..(Real.pi / 2 - δ), ε / (ε ^ 2 + Real.sin ψ ^ 2) := fun δ =>
      intervalIntegral.integral_interval_sub_left
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have heq_t : (∫ ψ in (0 : ℝ)..(Real.pi / 2), ε / (ε ^ 2 + Real.sin ψ ^ 2)) -
        (∫ ψ in (0 : ℝ)..(-(Real.pi / 2)), ε / (ε ^ 2 + Real.sin ψ ^ 2)) =
        ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), ε / (ε ^ 2 + Real.sin ψ ^ 2) :=
      intervalIntegral.integral_interval_sub_left
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    rw [heq_t] at hlim
    exact hlim.congr heq_fn
  have hF_tend : Tendsto (fun δ : ℝ => F (Real.pi / 2 - δ) - F (-(Real.pi / 2) + δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / s)) := by
    have htan_top : Tendsto (fun δ : ℝ => c * Real.tan (Real.pi / 2 - δ)) (𝓝[>] (0 : ℝ)) atTop := by
      have h1 : Tendsto (fun δ : ℝ => Real.pi / 2 - δ) (𝓝[>] (0 : ℝ)) (𝓝[<] (Real.pi / 2)) := by
        rw [tendsto_nhdsWithin_iff]
        have hc : Continuous (fun δ : ℝ => Real.pi / 2 - δ) := continuous_const.sub continuous_id
        refine ⟨by simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ => by
            simp only [Set.mem_Iio]; linarith [show (0 : ℝ) < δ from hδ])⟩
      exact (Real.tendsto_tan_pi_div_two.comp h1).const_mul_atTop hc_pos
    have htan_bot : Tendsto (fun δ : ℝ => c * Real.tan (-(Real.pi / 2) + δ)) (𝓝[>] (0 : ℝ)) atBot := by
      have h1 : Tendsto (fun δ : ℝ => -(Real.pi / 2) + δ) (𝓝[>] (0 : ℝ)) (𝓝[>] (-(Real.pi / 2))) := by
        rw [tendsto_nhdsWithin_iff]
        have hc : Continuous (fun δ : ℝ => -(Real.pi / 2) + δ) := continuous_const.add continuous_id
        refine ⟨by simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ => by
            simp only [Set.mem_Ioi]; linarith [show (0 : ℝ) < δ from hδ])⟩
      exact (Real.tendsto_tan_neg_pi_div_two.comp h1).const_mul_atBot hc_pos
    have harc_top : Tendsto (fun δ : ℝ => F (Real.pi / 2 - δ)) (𝓝[>] (0 : ℝ)) (𝓝 (s⁻¹ * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan_top).const_mul s⁻¹
    have harc_bot : Tendsto (fun δ : ℝ => F (-(Real.pi / 2) + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (s⁻¹ * (-(Real.pi / 2)))) :=
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp htan_bot).const_mul s⁻¹
    have hsub := harc_top.sub harc_bot
    convert hsub using 2
    ring
  have hev_eq : (fun δ : ℝ => ∫ ψ in (-(Real.pi / 2) + δ)..(Real.pi / 2 - δ),
        ε / (ε ^ 2 + Real.sin ψ ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => F (Real.pi / 2 - δ) - F (-(Real.pi / 2) + δ)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with δ ⟨hδ0, hδpi⟩
    have hle : -(Real.pi / 2) + δ ≤ Real.pi / 2 - δ := by linarith
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ψ hψ => ?_) (hf_cont.intervalIntegrable _ _)
    rw [Set.uIcc_of_le hle] at hψ
    exact hderiv ψ ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  exact tendsto_nhds_unique hI_tend (hF_tend.congr' hev_eq.symm)

/-- **Theorem 6(a) Real-Space Anisotropic Surface Green's Function (`eq:thm6a_green`):**
For any continuous $\pi$-periodic Barnett–Lothe compliance $\gamma(\alpha + \pi) = \gamma(\alpha)$,
any radius $r = \|\mathbf{x}\| > 0$, and any angle $\theta_{\mathbf{x}} \in \mathbb{R}$,
the Abel-regularized inverse 2D Fourier transform converges as $\varepsilon \to 0^+$ to the exact
real-space Green's function:
$$\lim_{\varepsilon \to 0^+} \frac{1}{(2\pi)^2} \int_0^{2\pi} \gamma(\alpha)
  \left(\int_0^\infty e^{(-\varepsilon + i \cos(\alpha - \theta_{\mathbf{x}})) q r}\,dq\right) d\alpha
  = \frac{\gamma(\theta_{\mathbf{x}} + \pi / 2)}{2\pi r} = \frac{g(\hat{\mathbf{x}})}{|\mathbf{x}|}!$$ -/
theorem aniso_green_abel_limit {γ : ℝ → ℝ} (hγ_cont : Continuous γ)
    (hγ_pi : ∀ α : ℝ, γ (α + Real.pi) = γ α)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Tendsto
      (fun ε : ℝ =>
        (1 / (2 * Real.pi) ^ 2 : ℂ) *
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            ((γ α : ℂ) *
              ∫ q in Set.Ioi (0 : ℝ),
                Complex.exp (((-(ε * r) : ℝ) + Complex.I * ((r * Real.cos (α - θ) : ℝ) : ℂ)) * (q : ℂ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((γ (θ + Real.pi / 2) / (2 * Real.pi * r) : ℝ) : ℂ))) := by
  -- Step 1: Reduce to the real part integral over [-π/2, π/2]
  have hreal_tend : Tendsto
      (fun ε : ℝ =>
        (1 / (2 * Real.pi ^ 2 * r)) *
          ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2),
            γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (γ (θ + Real.pi / 2) / (2 * Real.pi * r))) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    -- Bound |γ| on compact [-π/2, π/2]
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)).exists_bound_of_continuousOn
      (hγ_cont.comp (continuous_const.add continuous_id)).continuousOn
    set M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    -- Continuity of γ at θ + π/2 gives δ ∈ (0, π/4) with |γ(θ + π/2 + ψ) - γ(θ + π/2)| < η₁
    set c₀ : ℝ := γ (θ + Real.pi / 2)
    set η₁ : ℝ := η * Real.pi * r / 2
    have hη₁ : 0 < η₁ := by unfold η₁; positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := θ + Real.pi / 2)) η₁ hη₁
    set δ : ℝ := min δ₀ (Real.pi / 4)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    have hδ_lt : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
    -- Pick ε₀ small enough that BOTH the tail integral and the (1/√(1+ε²) - 1) error are < η/3
    set ε₁ : ℝ := (η * Real.pi * r * Real.sin δ ^ 2) / (4 * M)
    set ε₂ : ℝ := Real.sqrt (min 1 (η * Real.pi * r / (2 * M)))
    set ε₀ : ℝ := min ε₁ (min ε₂ 1)
    refine ⟨ε₀, lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (lt_min zero_lt_one (by positivity))) zero_lt_one),
      fun ε hε hε_lt => ?_⟩
    have hε_pos : 0 < ε := hε
    have hε_lt' : ε < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt; exact hε_lt
    -- Split |I(ε) - c₀ / (2πr)| ≤ |(1/(2π²r)) ∫ (γ - c₀) K_ε| + |c₀ / (2πr) * (1/√(1+ε²) - 1)|
    let K : ℝ → ℝ := fun ψ => ε / (ε ^ 2 + Real.sin ψ ^ 2)
    have hK_nn : ∀ ψ : ℝ, 0 ≤ K ψ := fun ψ => by unfold K; positivity
    have hK_cont : Continuous K :=
      continuous_const.div (continuous_const.add (Real.continuous_sin.pow 2)) fun ψ => by positivity
    have hK_int := integral_cauchy_sin_sq hε_pos
    have hγ_int : IntervalIntegrable (fun ψ => γ (θ + Real.pi / 2 + ψ) * K ψ) volume (-(Real.pi / 2)) (Real.pi / 2) :=
      ((hγ_cont.comp (continuous_const.add continuous_id)).mul hK_cont).intervalIntegrable _ _
    have hc₀_int : IntervalIntegrable (fun ψ => c₀ * K ψ) volume (-(Real.pi / 2)) (Real.pi / 2) :=
      (continuous_const.mul hK_cont).intervalIntegrable _ _
    have hdecomp :
        (1 / (2 * Real.pi ^ 2 * r)) * (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), γ (θ + Real.pi / 2 + ψ) * K ψ) -
          c₀ / (2 * Real.pi * r) =
        (1 / (2 * Real.pi ^ 2 * r)) *
          (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ) +
        (c₀ / (2 * Real.pi * r)) * ((Real.sqrt (1 + ε ^ 2))⁻¹ - 1) := by
      have hsub : (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ) =
          (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), γ (θ + Real.pi / 2 + ψ) * K ψ) -
          c₀ * (Real.pi / Real.sqrt (1 + ε ^ 2)) := by
        have h1 : (fun ψ => (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ) =
            fun ψ => γ (θ + Real.pi / 2 + ψ) * K ψ - c₀ * K ψ := by ext ψ; ring
        rw [h1, intervalIntegral.integral_sub hγ_int hc₀_int, intervalIntegral.integral_const_mul, hK_int]
      rw [hsub]
      field_simp [Real.pi_ne_zero, hr.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ε ^ 2)).ne']
      ring
    -- Term 1: |(1/(2π²r)) ∫ (γ - c₀) K_ε| ≤ (1/(2π²r)) * (η₁ * π + 2 M * π * ε / sin² δ) < η / 2
    have hterm1 : |(1 / (2 * Real.pi ^ 2 * r)) *
        ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ| < η / 2 := by
      have hpt : ∀ ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          |(γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ| ≤
            η₁ * K ψ + 2 * M * (ε / Real.sin δ ^ 2) := by
        intro ψ hψ
        rw [abs_mul, abs_of_nonneg (hK_nn ψ)]
        by_cases hsmall : |ψ| < δ
        · have hdist : dist (θ + Real.pi / 2 + ψ) (θ + Real.pi / 2) < δ₀ := by
            rw [Real.dist_eq, add_sub_cancel_left]
            exact lt_of_lt_of_le hsmall (min_le_left _ _)
          have hγ_close : |γ (θ + Real.pi / 2 + ψ) - c₀| < η₁ := by
            simpa [Real.dist_eq, c₀] using hδ₀ hdist
          have h1 : |γ (θ + Real.pi / 2 + ψ) - c₀| * K ψ ≤ η₁ * K ψ :=
            mul_le_mul_of_nonneg_right hγ_close.le (hK_nn ψ)
          linarith [show (0 : ℝ) ≤ 2 * M * (ε / Real.sin δ ^ 2) by positivity]
        · push_neg at hsmall
          have hsin_ge : Real.sin δ ≤ |Real.sin ψ| := by
            rcases le_or_gt 0 ψ with hψ0 | hψ0
            · rw [abs_of_nonneg hψ0] at hsmall
              rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [hψ.2, Real.pi_pos]))]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hψ.2 hsmall
            · rw [abs_of_neg hψ0] at hsmall
              have hsin_neg_nn : 0 ≤ Real.sin (-ψ) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hψ.1, Real.pi_pos])
              rw [show |Real.sin ψ| = Real.sin (-ψ) by
                rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hsin_neg_nn]]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hψ.1]) hsmall
          have hsin_sq_ge : Real.sin δ ^ 2 ≤ Real.sin ψ ^ 2 := by
            have := pow_le_pow_left₀ hsinδ_pos.le hsin_ge 2
            rwa [sq_abs] at this
          have hK_le : K ψ ≤ ε / Real.sin δ ^ 2 := by
            unfold K
            exact div_le_div_of_nonneg_left hε_pos.le (by positivity) (by nlinarith)
          have hγ_le : |γ (θ + Real.pi / 2 + ψ)| ≤ M :=
            (show ‖γ (θ + Real.pi / 2 + ψ)‖ ≤ M₀ from hM₀ ψ hψ).trans (le_max_left M₀ 1)
          have hc₀_le : |c₀| ≤ M := by
            have h0in : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            have h := hM₀ 0 h0in
            change ‖γ (θ + Real.pi / 2 + 0)‖ ≤ M₀ at h
            rw [add_zero, Real.norm_eq_abs] at h
            exact h.trans (le_max_left M₀ 1)
          have hdiff_le : |γ (θ + Real.pi / 2 + ψ) - c₀| ≤ 2 * M := by
            calc |γ (θ + Real.pi / 2 + ψ) - c₀| ≤ |γ (θ + Real.pi / 2 + ψ)| + |c₀| := abs_sub _ _
              _ ≤ M + M := add_le_add hγ_le hc₀_le
              _ = 2 * M := by ring
          have h2 : |γ (θ + Real.pi / 2 + ψ) - c₀| * K ψ ≤ 2 * M * (ε / Real.sin δ ^ 2) :=
            mul_le_mul hdiff_le hK_le (hK_nn ψ) (by positivity)
          linarith [mul_nonneg hη₁.le (hK_nn ψ)]
      have hle_int : |∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ| ≤
          η₁ * (Real.pi / Real.sqrt (1 + ε ^ 2)) + 2 * M * (ε / Real.sin δ ^ 2) * Real.pi := by
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
          (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
          (f := fun ψ => (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ)
        have h2 := intervalIntegral.integral_mono_on (μ := volume)
          (f := fun ψ => |(γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ|)
          (g := fun ψ => η₁ * K ψ + 2 * M * (ε / Real.sin δ ^ 2))
          (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
          (((((hγ_cont.comp (continuous_const.add continuous_id)).sub continuous_const).mul hK_cont).abs).intervalIntegrable _ _)
          (((continuous_const.mul hK_cont).add continuous_const).intervalIntegrable _ _) hpt
        have hadd_r : (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), η₁ * K ψ + 2 * M * (ε / Real.sin δ ^ 2)) =
            η₁ * (Real.pi / Real.sqrt (1 + ε ^ 2)) + 2 * M * (ε / Real.sin δ ^ 2) * Real.pi := by
          rw [intervalIntegral.integral_add (f := fun ψ => η₁ * K ψ) (g := fun _ => 2 * M * (ε / Real.sin δ ^ 2))
              ((continuous_const.mul hK_cont).intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, hK_int, intervalIntegral.integral_const,
            show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, smul_eq_mul]
          ring
        linarith
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hdiv_le : Real.pi / Real.sqrt (1 + ε ^ 2) ≤ Real.pi :=
        div_le_self Real.pi_pos.le hsqrt_ge1
      have hε_lt_ε1 : ε < ε₁ := lt_of_lt_of_le hε_lt' (min_le_left _ _)
      have htail_lt : 2 * M * (ε / Real.sin δ ^ 2) * Real.pi < η * Real.pi ^ 2 * r / 2 := by
        have h1 : 2 * M * (ε / Real.sin δ ^ 2) < 2 * M * (ε₁ / Real.sin δ ^ 2) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hε_lt_ε1 (by positivity)) (by positivity)
        have h2 : 2 * M * (ε₁ / Real.sin δ ^ 2) = η * Real.pi * r / 2 := by
          unfold ε₁; field_simp [hM_pos.ne', hsinδ_pos.ne']; ring
        have h3 : 2 * M * (ε / Real.sin δ ^ 2) < η * Real.pi * r / 2 := h2 ▸ h1
        nlinarith [Real.pi_pos]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi ^ 2 * r))]
      have hsum_lt : η₁ * (Real.pi / Real.sqrt (1 + ε ^ 2)) + 2 * M * (ε / Real.sin δ ^ 2) * Real.pi <
          η * Real.pi ^ 2 * r := by
        have h1 : η₁ * (Real.pi / Real.sqrt (1 + ε ^ 2)) ≤ η * Real.pi ^ 2 * r / 2 := by
          unfold η₁
          have := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ η * Real.pi * r / 2)
          linarith
        linarith
      have hfin := lt_of_le_of_lt hle_int hsum_lt
      calc 1 / (2 * Real.pi ^ 2 * r) *
            |∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ|
          < 1 / (2 * Real.pi ^ 2 * r) * (η * Real.pi ^ 2 * r) :=
            mul_lt_mul_of_pos_left hfin (by positivity)
        _ = η / 2 := by field_simp [Real.pi_ne_zero, hr.ne']
    -- Term 2: |c₀ / (2πr) * (1/√(1+ε²) - 1)| ≤ M / (2πr) * ε² < η / 2!
    have hterm2 : |(c₀ / (2 * Real.pi * r)) * ((Real.sqrt (1 + ε ^ 2))⁻¹ - 1)| < η / 2 := by
      have hc₀_le : |c₀| ≤ M := by
        have h0in : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have h := hM₀ 0 h0in
        change ‖γ (θ + Real.pi / 2 + 0)‖ ≤ M₀ at h
        rw [add_zero, Real.norm_eq_abs] at h
        exact h.trans (le_max_left M₀ 1)
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + ε ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hsqrt_pos : 0 < Real.sqrt (1 + ε ^ 2) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
      have hinv_diff : |(Real.sqrt (1 + ε ^ 2))⁻¹ - 1| ≤ ε ^ 2 := by
        have hle1 : (Real.sqrt (1 + ε ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
        rw [abs_of_nonpos (by linarith)]
        have h1 : 1 - (Real.sqrt (1 + ε ^ 2))⁻¹ =
            ε ^ 2 / (Real.sqrt (1 + ε ^ 2) * (Real.sqrt (1 + ε ^ 2) + 1)) := by
          have hne : Real.sqrt (1 + ε ^ 2) + 1 ≠ 0 := by linarith
          field_simp [hsqrt_pos.ne', hne]
          have hsq : Real.sqrt (1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
          nlinarith
        rw [show -((Real.sqrt (1 + ε ^ 2))⁻¹ - 1) = 1 - (Real.sqrt (1 + ε ^ 2))⁻¹ by ring, h1]
        exact div_le_self (sq_nonneg ε) (by nlinarith)
      have hε_lt_ε2 : ε < ε₂ := lt_of_lt_of_le hε_lt' (le_trans (min_le_right _ _) (min_le_left _ _))
      have hε_sq_lt : ε ^ 2 < η * Real.pi * r / (2 * M) := by
        have h1 : ε ^ 2 < ε₂ ^ 2 := pow_lt_pow_left₀ hε_lt_ε2 hε_pos.le (by decide)
        have h2 : ε₂ ^ 2 = min 1 (η * Real.pi * r / (2 * M)) := by
          unfold ε₂; exact Real.sq_sqrt (le_min zero_le_one (by positivity))
        rw [h2] at h1
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * r)]
      calc |c₀| / (2 * Real.pi * r) * |(Real.sqrt (1 + ε ^ 2))⁻¹ - 1|
          ≤ M / (2 * Real.pi * r) * ε ^ 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hc₀_le (by positivity)) hinv_diff (abs_nonneg _) (by positivity)
        _ < M / (2 * Real.pi * r) * (η * Real.pi * r / (2 * M)) :=
            mul_lt_mul_of_pos_left hε_sq_lt (by positivity)
        _ = η / 4 := by field_simp [Real.pi_ne_zero, hr.ne', hM_pos.ne']; ring
        _ < η / 2 := by linarith
    rw [Real.dist_eq, hdecomp]
    calc |(1 / (2 * Real.pi ^ 2 * r)) *
            (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ) +
          c₀ / (2 * Real.pi * r) * ((Real.sqrt (1 + ε ^ 2))⁻¹ - 1)|
        ≤ |(1 / (2 * Real.pi ^ 2 * r)) *
            (∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), (γ (θ + Real.pi / 2 + ψ) - c₀) * K ψ)| +
          |c₀ / (2 * Real.pi * r) * ((Real.sqrt (1 + ε ^ 2))⁻¹ - 1)| := abs_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add hterm1 hterm2
      _ = η := by ring
  -- Step 2: Connect the complex Abel integral to the real integral on [-π/2, π/2] for every ε > 0!
  have hcomp_tend : Tendsto
      (fun ε : ℝ => (((1 / (2 * Real.pi ^ 2 * r)) *
        ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2),
          γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2)) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((γ (θ + Real.pi / 2) / (2 * Real.pi * r) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp hreal_tend
  refine hcomp_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  simp_rw [radial_abel_fourier_integral hε_pos hr]
  -- Split into real and imaginary parts
  let RePart : ℝ → ℝ := fun α => γ α * (ε / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)))
  let ImPart : ℝ → ℝ := fun α => γ α * (Real.cos (α - θ) / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)))
  have hRe_cont : Continuous RePart :=
    hγ_cont.mul (continuous_const.div (continuous_const.mul (continuous_const.add
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2))) fun _ => by positivity)
  have hIm_cont : Continuous ImPart :=
    hγ_cont.mul ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).div
      (continuous_const.mul (continuous_const.add
        ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2))) fun _ => by positivity)
  have hrew_int : (∫ α in (0 : ℝ)..(2 * Real.pi),
      (γ α : ℂ) * (((ε / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)) : ℝ) : ℂ) +
        Complex.I * ((Real.cos (α - θ) / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)) : ℝ) : ℂ))) =
      ((∫ α in (0 : ℝ)..(2 * Real.pi), RePart α : ℝ) : ℂ) +
      Complex.I * ((∫ α in (0 : ℝ)..(2 * Real.pi), ImPart α : ℝ) : ℂ) := by
    have h1 : ∀ α : ℝ,
        (γ α : ℂ) * (((ε / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((Real.cos (α - θ) / (r * (ε ^ 2 + Real.cos (α - θ) ^ 2)) : ℝ) : ℂ)) =
        ((RePart α : ℝ) : ℂ) + Complex.I * ((ImPart α : ℝ) : ℂ) := fun α => by
      dsimp only [RePart, ImPart]; push_cast; ring
    simp_rw [h1]
    have hadd_i := intervalIntegral.integral_add
      (f := fun α : ℝ => ((RePart α : ℝ) : ℂ))
      (g := fun α : ℝ => Complex.I * ((ImPart α : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
      ((Complex.continuous_ofReal.comp hRe_cont).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp hIm_cont)).intervalIntegrable _ _)
    rw [hadd_i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [hrew_int, aniso_green_imag_eq_zero hγ_cont hγ_pi hε_pos hr, Complex.ofReal_zero, mul_zero, add_zero]
  -- Now simplify ∫_0^{2π} RePart α = 2 * (1/r) * ∫_{-π/2}^{π/2} γ(θ + π/2 + ψ) * ε/(ε² + sin²ψ)
  have hRe_per : Function.Periodic RePart Real.pi := fun α => by
    unfold RePart
    have hcos : Real.cos (α + Real.pi - θ) ^ 2 = Real.cos (α - θ) ^ 2 := by
      rw [show α + Real.pi - θ = (α - θ) + Real.pi by ring, Real.cos_add_pi, neg_sq]
    rw [hγ_pi α, hcos]
  have hRe_eq : (∫ α in (0 : ℝ)..(2 * Real.pi), RePart α) =
      2 * (1 / r) * ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2),
        γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2)) := by
    have hsplit : (∫ α in (0 : ℝ)..(2 * Real.pi), RePart α) =
        (∫ α in (0 : ℝ)..Real.pi, RePart α) + (∫ α in Real.pi..(2 * Real.pi), RePart α) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hRe_cont.intervalIntegrable _ _) (hRe_cont.intervalIntegrable _ _)).symm
    have h2nd : (∫ α in Real.pi..(2 * Real.pi), RePart α) = ∫ α in (0 : ℝ)..Real.pi, RePart α := by
      have h := intervalIntegral.integral_comp_add_right RePart Real.pi (a := 0) (b := Real.pi)
      rw [zero_add, ← two_mul] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun α _ => hRe_per α
    have hshift_per : (∫ α in (0 : ℝ)..Real.pi, RePart α) =
        ∫ α in (θ)..(θ + Real.pi), RePart α := by
      -- Prove G(t) = ∫_t^{t+π} RePart is constant since G'(t) = RePart(t+π) - RePart(t) = 0!
      let G : ℝ → ℝ := fun t => ∫ α in t..(t + Real.pi), RePart α
      have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := fun t => by
        have hprim : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ α in (0 : ℝ)..y, RePart α) (RePart x) x :=
          fun x => intervalIntegral.integral_hasDerivAt_right (hRe_cont.intervalIntegrable _ _)
            (hRe_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hRe_cont.continuousAt
        have hd1 : HasDerivAt (fun s : ℝ => ∫ α in (0 : ℝ)..(s + Real.pi), RePart α) (RePart (t + Real.pi)) t := by
          have hcomp := (hprim (t + Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi)
          rw [mul_one] at hcomp
          exact hcomp
        have hsub_d := hd1.sub (hprim t)
        rw [hRe_per t, sub_self] at hsub_d
        refine hsub_d.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        exact (intervalIntegral.integral_interval_sub_left
          (hRe_cont.intervalIntegrable _ _) (hRe_cont.intervalIntegrable _ _)).symm
      have hG_const : G 0 = G θ := is_const_of_deriv_eq_zero (fun t => (hG_deriv t).differentiableAt)
        (fun t => (hG_deriv t).deriv) 0 θ
      simpa [G] using hG_const
    have hcomp_shift : (∫ α in (θ)..(θ + Real.pi), RePart α) =
        ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2), RePart (ψ + (θ + Real.pi / 2)) := by
      have h := intervalIntegral.integral_comp_add_right RePart (θ + Real.pi / 2)
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      rw [show -(Real.pi / 2) + (θ + Real.pi / 2) = θ by ring,
        show Real.pi / 2 + (θ + Real.pi / 2) = θ + Real.pi by ring] at h
      exact h.symm
    rw [hsplit, h2nd, ← two_mul, hshift_per, hcomp_shift]
    have hrew : ∀ ψ : ℝ, RePart (ψ + (θ + Real.pi / 2)) =
        (1 / r) * (γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2))) := fun ψ => by
      unfold RePart
      rw [show ψ + (θ + Real.pi / 2) = θ + Real.pi / 2 + ψ by ring,
        show θ + Real.pi / 2 + ψ - θ = ψ + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, neg_sq]
      field_simp [hr.ne']
    simp_rw [hrew, intervalIntegral.integral_const_mul]
    ring
  rw [hRe_eq]
  have hreal_eq : (1 / (2 * Real.pi) ^ 2 : ℝ) *
      (2 * (1 / r) * ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2),
        γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2))) =
      1 / (2 * Real.pi ^ 2 * r) *
        ∫ ψ in (-(Real.pi / 2))..(Real.pi / 2),
          γ (θ + Real.pi / 2 + ψ) * (ε / (ε ^ 2 + Real.sin ψ ^ 2)) := by
    have hpref : (1 / (2 * Real.pi) ^ 2 : ℝ) * (2 * (1 / r)) = 1 / (2 * Real.pi ^ 2 * r) := by
      field_simp [Real.pi_ne_zero, hr.ne']
    rw [← mul_assoc, hpref]
  rw [← hreal_eq]
  push_cast
  ring

/-! ### Part 2: Non-$L^1$ Plancherel / Tempered-Distribution 2D Fourier Transform Interface -/

/-- General 2D Fourier transform interface extending `fourierTransform2D` beyond $L^1(\mathbb{R}^2)$
to all of $\dot{H}^{1/2}(\mathbb{R}^2)$ and $\mathcal{V}_H$: agrees with the concrete
`fourierTransform2D` on $L^1(\mathbb{R}^2)$, is $\mathbb{R}$-linear a.e., and satisfies exact
dilation scaling, translation phase shift, and the isotropic Plancherel identity (`Di Nezza et al. 2012`). -/
structure FourierScaling2D where
  F : (R2 → ℝ) → (R2 → ℂ)
  eq_fourierTransform2D : ∀ u : R2 → ℝ, Integrable u volume → F u = fourierTransform2D u
  linear_ae : ∀ (a b : ℝ) (u v : R2 → ℝ), FiniteField u → FiniteField v →
    F (fun x => a * u x + b * v x) =ᵐ[volume] fun q => (a : ℂ) * F u q + (b : ℂ) * F v q
  dilate_eq : ∀ (u : R2 → ℝ) (lam : ℝ), 0 < lam → F (dilate lam u) = fourierDilate lam (F u)
  translate_eq : ∀ (u : R2 → ℝ) (a : R2), F (translate a u) = fourierTranslate a (F u)
  plancherel_U_el : ∀ (E : ℝ), 0 < E → ∀ (u : R2 → ℝ), FiniteField u →
    U_el_fourier E (F u) = U_el E u
  plancherel_int : ∀ (u : R2 → ℝ), FiniteField u →
    Integrable (fun q : R2 => (1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖F u q‖ ^ 2) volume

/-! ### Part 3: Hilbert-Space Envelope Theorem for 21-Constant Bonded Elastic Layers (Thm 6(b), Step 3) -/

/-- **Existence and uniqueness of the minimizer of a coercive symmetric quadratic form on a
closed affine subspace $w_0 + V_0$ of a real Hilbert space (PROVED directly from coercivity,
ZERO `hmin_exists` assumption!):** -/
theorem exists_unique_minimizer_coercive_quadratic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {m : ℕ} (V₀ : Submodule ℝ V) (hV₀_closed : IsClosed (V₀ : Set V)) (w₀ : V)
    (B : Fin m → V →L[ℝ] V →L[ℝ] ℝ) (hB_symm : ∀ k u v, B k u v = B k v u)
    (c : Fin m → ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v ∈ V₀, α * ‖v‖ ^ 2 ≤ ∑ k : Fin m, c k * B k v v) :
    let Q : V → ℝ := fun w => ∑ k : Fin m, c k * B k w w
    ∃! w_star : V, w_star - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q w_star ≤ Q (w₀ + v) := by
  intro Q
  have hB_add : ∀ k u v z, B k (u + v) z = B k u z + B k v z := fun k u v z => by rw [map_add]; rfl
  have hB_sub : ∀ k u v z, B k (u - v) z = B k u z - B k v z := fun k u v z => by rw [map_sub]; rfl
  have hB_smul : ∀ k (t : ℝ) u z, B k (t • u) z = t * B k u z := fun k t u z => by rw [map_smul]; rfl
  have hB_bound : ∀ k u v, |B k u v| ≤ ‖B k‖ * ‖u‖ * ‖v‖ := fun k u v => by
    calc |B k u v| = ‖B k u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B k u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B k‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  -- Parallelogram identity for Q on w₀ + V₀!
  have hpar : ∀ u v : V,
      Q (w₀ + ((1 / 2 : ℝ)) • (u + v)) + (1 / 4 : ℝ) * Q (u - v) =
      (1 / 2 : ℝ) * Q (w₀ + u) + (1 / 2 : ℝ) * Q (w₀ + v) := by
    intro u v
    dsimp only [Q]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hB_add, hB_sub, hB_smul]
    simp only [map_add, map_sub, map_smul, smul_eq_mul,
      hB_symm k u w₀, hB_symm k v w₀, hB_symm k v u]
    ring
  -- Lower bound on S := {Q(w₀ + v) | v ∈ V₀} from coercivity!
  set M_lin : ℝ := ∑ k : Fin m, |c k| * ‖B k‖ * ‖w₀‖
  have hM_nn : 0 ≤ M_lin := Finset.sum_nonneg fun k _ => by positivity
  have hQ_lb : ∀ v ∈ V₀, Q w₀ - M_lin ^ 2 / α ≤ Q (w₀ + v) := by
    intro v hv
    have hexp : Q (w₀ + v) = Q w₀ + 2 * (∑ k : Fin m, c k * B k w₀ v) + Q v := by
      dsimp only [Q]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hB_add, map_add, map_add, hB_symm k v w₀]; ring
    have hlin : |∑ k : Fin m, c k * B k w₀ v| ≤ M_lin * ‖v‖ := by
      calc |∑ k : Fin m, c k * B k w₀ v|
          ≤ ∑ k : Fin m, |c k * B k w₀ v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, |c k| * (‖B k‖ * ‖w₀‖ * ‖v‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB_bound k w₀ v) (abs_nonneg _)
        _ = M_lin * ‖v‖ := by
            unfold M_lin; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have h1 := (abs_le.mp hlin).1
    have h2 : α * ‖v‖ ^ 2 ≤ Q v := hcoerc v hv
    have hsq : 0 ≤ (Real.sqrt α * ‖v‖ - M_lin / Real.sqrt α) ^ 2 := sq_nonneg _
    have hsq_exp : (Real.sqrt α * ‖v‖ - M_lin / Real.sqrt α) ^ 2 =
        α * ‖v‖ ^ 2 - 2 * M_lin * ‖v‖ + M_lin ^ 2 / α := by
      have hαs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      field_simp [hαs]
      rw [hsqα]; ring
    linarith
  let S : Set ℝ := {y : ℝ | ∃ v ∈ V₀, y = Q (w₀ + v)}
  have hS_ne : S.Nonempty := ⟨Q w₀, 0, V₀.zero_mem, by simp⟩
  have hS_bdd : BddBelow S := ⟨Q w₀ - M_lin ^ 2 / α, fun y ⟨v, hv, hy⟩ => hy ▸ hQ_lb v hv⟩
  set m₀ : ℝ := sInf S
  -- Minimizing sequence v n ∈ V₀ with Q(w₀ + v n) < m₀ + 1 / (n + 1)
  have hex_seq : ∀ n : ℕ, ∃ v ∈ V₀, Q (w₀ + v) < m₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right m₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨v, hv, hy⟩
  choose v hv_mem hv_lt using hex_seq
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (α * ε ^ 2))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hmid_mem : ((1 / 2 : ℝ)) • (v i + v j) ∈ V₀ := V₀.smul_mem _ (V₀.add_mem (hv_mem i) (hv_mem j))
    have hmid_ge : m₀ ≤ Q (w₀ + ((1 / 2 : ℝ)) • (v i + v j)) :=
      csInf_le hS_bdd ⟨_, hmid_mem, rfl⟩
    have hco : α * ‖v i - v j‖ ^ 2 ≤ Q (v i - v j) := hcoerc _ (V₀.sub_mem (hv_mem i) (hv_mem j))
    have hp := hpar (v i) (v j)
    have h1 : (1 / 4 : ℝ) * (α * ‖v i - v j‖ ^ 2) <
        (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)) + (1 / 2 : ℝ) * (1 / ((j : ℝ) + 1)) := by
      linarith [hv_lt i, hv_lt j]
    have hle_i : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hi 1)
    have hle_j : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    have h4 : 4 / (α * ((N : ℝ) + 1)) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 4 / (α * ε ^ 2) < (N : ℝ) + 1 := lt_trans hN (by linarith)
      rw [div_lt_iff₀ (by positivity)] at hN'
      nlinarith
    have hsq : ‖v i - v j‖ ^ 2 < ε ^ 2 := by
      have h2 : α * ‖v i - v j‖ ^ 2 < 4 / ((N : ℝ) + 1) := by
        have h4eq : 4 * (1 / 2 * (1 / ((N : ℝ) + 1)) + 1 / 2 * (1 / ((N : ℝ) + 1))) = 4 / ((N : ℝ) + 1) := by ring
        linarith
      have h3 : ‖v i - v j‖ ^ 2 < 4 / (α * ((N : ℝ) + 1)) := by
        rw [lt_div_iff₀ (by positivity)]
        have : ‖v i - v j‖ ^ 2 * (α * ((N : ℝ) + 1)) = (α * ‖v i - v j‖ ^ 2) * ((N : ℝ) + 1) := by ring
        rw [this]
        have hmul := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        rwa [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hrt
  obtain ⟨v_star, hv_tend⟩ := CompleteSpace.complete hcauchy
  have hvstar_mem : v_star ∈ V₀ := hV₀_closed.mem_of_tendsto hv_tend (Eventually.of_forall hv_mem)
  have hQ_cont : Continuous Q := by
    dsimp only [Q]
    have hsum_cont : ∀ s : Finset (Fin m), Continuous (fun w : V => ∑ k ∈ s, c k * B k w w) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul ((B a).continuous₂.comp (continuous_id.prodMk continuous_id))).add ih
    exact hsum_cont Finset.univ
  have hQ_tend : Tendsto (fun n => Q (w₀ + v n)) atTop (𝓝 (Q (w₀ + v_star))) :=
    (hQ_cont.comp (continuous_const.add continuous_id)).continuousAt.tendsto.comp hv_tend
  have hQ_eq_m0 : Q (w₀ + v_star) = m₀ := by
    apply le_antisymm
    · refine le_of_tendsto_of_tendsto hQ_tend ?_ (Eventually.of_forall fun n => (hv_lt n).le)
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m₀
    · exact csInf_le hS_bdd ⟨v_star, hvstar_mem, rfl⟩
  refine ⟨w₀ + v_star, ⟨by simpa using hvstar_mem, fun u hu => hQ_eq_m0 ▸ csInf_le hS_bdd ⟨u, hu, rfl⟩⟩, ?_⟩
  -- Uniqueness from coercivity + parallelogram identity!
  rintro w ⟨hw_mem, hw_min⟩
  have hQ_eq : Q w = Q (w₀ + v_star) :=
    le_antisymm (hw_min v_star hvstar_mem) (by
      have h1 : m₀ ≤ Q w := csInf_le hS_bdd ⟨w - w₀, hw_mem, by rw [add_sub_cancel]⟩
      rwa [← hQ_eq_m0] at h1)
  have hmid_ge : Q (w₀ + v_star) ≤ Q (w₀ + ((1 / 2 : ℝ)) • ((w - w₀) + v_star)) :=
    hQ_eq_m0 ▸ csInf_le hS_bdd ⟨_, V₀.smul_mem _ (V₀.add_mem hw_mem hvstar_mem), rfl⟩
  have hp := hpar (w - w₀) v_star
  rw [add_sub_cancel] at hp
  have hco := hcoerc ((w - w₀) - v_star) (V₀.sub_mem hw_mem hvstar_mem)
  have hnorm0 : ‖(w - w₀) - v_star‖ = 0 := by
    have hsq0 : ‖(w - w₀) - v_star‖ ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hsub0 : (w - w₀) - v_star = 0 := norm_eq_zero.mp hnorm0
  have : w = w₀ + v_star := by
    calc w = w₀ + (w - w₀) := (add_sub_cancel w₀ w).symm
      _ = w₀ + v_star := by rw [sub_eq_zero.mp hsub0]
  exact this

/-- **General Hilbert-Space Envelope Theorem for Smoothly Parameterized Coercive Quadratic Families
(ZERO `hmin_exists` assumption; exports existence, uniqueness, Lipschitz minimizer, exact
Envelope derivative, AND continuity of the derivative!):**
The abstract result also admits Laurent polynomial coefficients. No
incompressible displacement or Piola transformation is constructed here. -/
theorem envelope_hasDerivAt_quadratic_family
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {m : ℕ} (V₀ : Submodule ℝ V) (hV₀_closed : IsClosed (V₀ : Set V)) (w₀ : V)
    (B : Fin m → V →L[ℝ] V →L[ℝ] ℝ)
    (hB_symm : ∀ k u v, B k u v = B k v u)
    (c c' : Fin m → ℝ → ℝ) {H₀ α : ℝ} (hα : 0 < α)
    (hc_deriv : ∀ᶠ H in 𝓝 H₀, ∀ k, HasDerivAt (c k) (c' k H) H)
    (hc'_cont : ∀ k, ContinuousAt (c' k) H₀)
    (hcoerc : ∀ᶠ H in 𝓝 H₀, ∀ v ∈ V₀, α * ‖v‖ ^ 2 ≤ ∑ k : Fin m, c k H * B k v v) :
    let Q : ℝ → V → ℝ := fun H w => ∑ k : Fin m, c k H * B k w w
    let E : ℝ → ℝ := fun H => sInf {y : ℝ | ∃ v ∈ V₀, y = Q H (w₀ + v)}
    ∃ (w_star : ℝ → V) (L : ℝ), 0 ≤ L ∧
      (∀ᶠ H in 𝓝 H₀, w_star H - w₀ ∈ V₀ ∧
        (∀ v ∈ V₀, Q H (w_star H) ≤ Q H (w₀ + v)) ∧
        (∀ w : V, w - w₀ ∈ V₀ → (∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v)) → w = w_star H) ∧
        E H = Q H (w_star H) ∧
        ‖w_star H - w_star H₀‖ ≤ L * |H - H₀| ∧
        HasDerivAt E (∑ k : Fin m, c' k H * B k (w_star H) (w_star H)) H) ∧
      ContinuousAt (fun H => ∑ k : Fin m, c' k H * B k (w_star H) (w_star H)) H₀ := by
  intro Q E
  -- Derive existence & uniqueness of w_star(H) on the coercivity neighborhood from coercivity alone!
  have hmin_exists : ∀ᶠ H in 𝓝 H₀, ∃! w : V, w - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v) :=
    hcoerc.mono fun H hH => exists_unique_minimizer_coercive_quadratic V₀ hV₀_closed w₀ B hB_symm (fun k => c k H) hα hH
  -- Define totalized minimizer map w_star : ℝ → V via Classical.choose
  classical
  let w_star : ℝ → V := fun H =>
    if h : ∃ w : V, w - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v) then h.choose else w₀
  have hw_spec : ∀ᶠ H in 𝓝 H₀,
      w_star H - w₀ ∈ V₀ ∧
      (∀ v ∈ V₀, Q H (w_star H) ≤ Q H (w₀ + v)) ∧
      (∀ w : V, w - w₀ ∈ V₀ → (∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v)) → w = w_star H) := by
    filter_upwards [hmin_exists] with H ⟨w, hw, hwu⟩
    have hex : ∃ w : V, w - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v) := ⟨w, hw⟩
    have hch : w_star H = hex.choose := dite_eq_left hex
    rw [hch]
    exact ⟨hex.choose_spec.1, hex.choose_spec.2, fun w' hw'1 hw'2 =>
      (hwu w' ⟨hw'1, hw'2⟩).trans (hwu hex.choose hex.choose_spec).symm⟩
  -- Pointwise Envelope derivative + local Lipschitz bound at ANY H₁ in the open interior where coercivity & deriv hold!
  have hB_add : ∀ k u v z, B k (u + v) z = B k u z + B k v z := fun k u v z => by rw [map_add]; rfl
  have hB_sub : ∀ k u v z, B k (u - v) z = B k u z - B k v z := fun k u v z => by rw [map_sub]; rfl
  have hB_smul : ∀ k (t : ℝ) u z, B k (t • u) z = t * B k u z := fun k t u z => by rw [map_smul]; rfl
  have hB_bound : ∀ k u v, |B k u v| ≤ ‖B k‖ * ‖u‖ * ‖v‖ := fun k u v => by
    calc |B k u v| = ‖B k u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B k u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B k‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  have hEL : ∀ H w, w - w₀ ∈ V₀ →
      (∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v)) →
      ∀ η ∈ V₀, (∑ k : Fin m, c k H * B k w η) = 0 := by
    intro H w hw hmin η hη
    let φ : ℝ → ℝ := fun t => Q H (w + t • η)
    have hφ_eq : ∀ t : ℝ, φ t = Q H w + 2 * t * (∑ k : Fin m, c k H * B k w η) +
        t ^ 2 * Q H η := fun t => by
      dsimp only [φ, Q]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hB_add, hB_smul, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hB_symm k η w]
      ring
    have hmin_t : IsLocalMin φ 0 := by
      refine Eventually.of_forall fun t => ?_
      have hmem_t : w + t • η = w₀ + ((w - w₀) + t • η) := by abel
      have hsub_t : (w - w₀) + t • η ∈ V₀ := V₀.add_mem hw (V₀.smul_mem t hη)
      have := hmin _ hsub_t; rw [← hmem_t] at this; simpa [φ] using this
    have hderiv_φ : HasDerivAt φ (2 * (∑ k : Fin m, c k H * B k w η)) 0 := by
      have hd : HasDerivAt (fun t : ℝ => Q H w + 2 * t * (∑ k : Fin m, c k H * B k w η) +
          t ^ 2 * Q H η) (2 * (∑ k : Fin m, c k H * B k w η)) 0 := by
        have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (∑ k : Fin m, c k H * B k w η)
        have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Q H η)
        have h3 := (h1.const_add (Q H w)).add h2
        convert h3 using 1; norm_num
      exact hd.congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
    have h0 := hmin_t.hasDerivAt_eq_zero hderiv_φ
    linarith
  have hE_eq : ∀ H w, w - w₀ ∈ V₀ → (∀ v ∈ V₀, Q H w ≤ Q H (w₀ + v)) → E H = Q H w := by
    intro H w hw hmin
    have hleast : IsLeast {y : ℝ | ∃ v ∈ V₀, y = Q H (w₀ + v)} (Q H w) :=
      ⟨⟨w - w₀, hw, by rw [add_sub_cancel]⟩, fun y ⟨v, hv, hy⟩ => hy ▸ hmin v hv⟩
    exact hleast.csInf_eq
  -- Helper: at ANY point H₁ where hc_deriv, hcoerc, hw_spec hold locally, we get Lipschitz + HasDerivAt!
  have hpoint : ∀ H₁ : ℝ,
      (∀ k, HasDerivAt (c k) (c' k H₁) H₁) →
      (∀ᶠ H in 𝓝 H₁, ∀ v ∈ V₀, α * ‖v‖ ^ 2 ≤ ∑ k : Fin m, c k H * B k v v) →
      (∀ᶠ H in 𝓝 H₁, w_star H - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q H (w_star H) ≤ Q H (w₀ + v)) →
      let L₁ : ℝ := (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖ * ‖w_star H₁‖) / α
      (∀ᶠ H in 𝓝 H₁, ‖w_star H - w_star H₁‖ ≤ L₁ * |H - H₁|) ∧
      HasDerivAt E (∑ k : Fin m, c' k H₁ * B k (w_star H₁) (w_star H₁)) H₁ := by
    intro H₁ hc_d1 hco1 hw1 L₁
    obtain ⟨hw1_mem, hw1_min⟩ := hw1.self_of_nhds
    have hc_lip : ∀ᶠ H in 𝓝 H₁, ∀ k : Fin m, |c k H - c k H₁| ≤ (|c' k H₁| + 1) * |H - H₁| := by
      refine eventually_all.mpr fun k => ?_
      have hslope := hasDerivAt_iff_tendsto_slope.mp (hc_d1 k)
      have hlt : ∀ᶠ H in 𝓝[≠] H₁, |slope (c k) H₁ H - c' k H₁| < 1 :=
        hslope.eventually (Metric.ball_mem_nhds (c' k H₁) zero_lt_one) |>.mono fun H hH => by
          simpa [Real.dist_eq] using hH
      rw [eventually_nhdsWithin_iff] at hlt
      filter_upwards [hlt] with H hH
      by_cases heq : H = H₁
      · subst heq; simp
      · have h1 := hH heq; rw [slope_def_field] at h1
        have habs : |(c k H - c k H₁) / (H - H₁)| ≤ |c' k H₁| + 1 := by
          have := abs_sub_abs_le_abs_sub ((c k H - c k H₁) / (H - H₁)) (c' k H₁); linarith
        rwa [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))] at habs
    set L_sum : ℝ := ∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖ * ‖w_star H₁‖
    have hlip_w : ∀ᶠ H in 𝓝 H₁, ‖w_star H - w_star H₁‖ ≤ L₁ * |H - H₁| := by
      filter_upwards [hco1, hw1, hc_lip] with H hcoerc_H ⟨hwH_mem, hwH_min⟩ hlip_H
      let δw : V := w_star H - w_star H₁
      have hδw_mem : δw ∈ V₀ := by
        have : δw = (w_star H - w₀) - (w_star H₁ - w₀) := by dsimp only [δw]; abel
        rw [this]; exact V₀.sub_mem hwH_mem hw1_mem
      have h1 : α * ‖δw‖ ^ 2 ≤ Q H δw := hcoerc_H δw hδw_mem
      have hEL_H := hEL H (w_star H) hwH_mem hwH_min δw hδw_mem
      have hEL_1 := hEL H₁ (w_star H₁) hw1_mem hw1_min δw hδw_mem
      have hQ_eq : Q H δw = ∑ k : Fin m, (c k H₁ - c k H) * B k (w_star H₁) δw := by
        have hstep : Q H δw = (∑ k : Fin m, c k H * B k (w_star H) δw) - (∑ k : Fin m, c k H * B k (w_star H₁) δw) := by
          dsimp only [Q, δw]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [hB_sub]; ring
        rw [hstep, hEL_H, zero_sub]
        have hstep2 : -(∑ k : Fin m, c k H * B k (w_star H₁) δw) =
            (∑ k : Fin m, c k H₁ * B k (w_star H₁) δw) - (∑ k : Fin m, c k H * B k (w_star H₁) δw) := by
          rw [hEL_1, zero_sub]
        rw [hstep2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
      have hQ_le : Q H δw ≤ L_sum * |H - H₁| * ‖δw‖ := by
        rw [hQ_eq]
        calc (∑ k : Fin m, (c k H₁ - c k H) * B k (w_star H₁) δw)
            ≤ ∑ k : Fin m, |(c k H₁ - c k H) * B k (w_star H₁) δw| := Finset.sum_le_sum fun k _ => le_abs_self _
          _ ≤ ∑ k : Fin m, ((|c' k H₁| + 1) * |H - H₁|) * (‖B k‖ * ‖w_star H₁‖ * ‖δw‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul (hlip_H k) (hB_bound k (w_star H₁) δw) (abs_nonneg _) (by positivity)
          _ = L_sum * |H - H₁| * ‖δw‖ := by
              unfold L_sum; rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
      by_cases h0 : ‖δw‖ = 0
      · rw [h0]; exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => by positivity) hα.le) (abs_nonneg _)
      · have hpos : 0 < ‖δw‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have h2 : α * ‖δw‖ ≤ L_sum * |H - H₁| := by nlinarith
        dsimp only [L₁]; rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
    refine ⟨hlip_w, ?_⟩
    rw [hasDerivAt_iff_tendsto_slope]
    have hupper_tend : Tendsto
        (fun H : ℝ => (Q H (w_star H₁) - Q H₁ (w_star H₁)) / (H - H₁))
        (𝓝[≠] H₁) (𝓝 (∑ k : Fin m, c' k H₁ * B k (w_star H₁) (w_star H₁))) := by
      have hd : HasDerivAt (fun H => Q H (w_star H₁)) (∑ k : Fin m, c' k H₁ * B k (w_star H₁) (w_star H₁)) H₁ := by
        dsimp only [Q]; exact HasDerivAt.fun_sum fun k _ => (hc_d1 k).mul_const (B k (w_star H₁) (w_star H₁))
      exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun H => by simp [slope_def_field]
    have hdiff_zero : Tendsto
        (fun H : ℝ => (E H - E H₁) / (H - H₁) - (Q H (w_star H₁) - Q H₁ (w_star H₁)) / (H - H₁))
        (𝓝[≠] H₁) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        have hc : Continuous (fun H : ℝ => (L₁ * (2 * L_sum +
            (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * L₁ * |H - H₁|)) * |H - H₁|) := by fun_prop
        simpa using (hc.tendsto H₁).mono_left (nhdsWithin_le_nhds (s := {H₁}ᶜ)))
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hw1, hc_lip, hlip_w] with H ⟨hwH_mem, hwH_min⟩ hlip_H hδw_norm hne
      have hEH : E H = Q H (w_star H) := hE_eq H (w_star H) hwH_mem hwH_min
      have hEH1 : E H₁ = Q H₁ (w_star H₁) := hE_eq H₁ (w_star H₁) hw1_mem hw1_min
      have hle_upper : E H - E H₁ ≤ Q H (w_star H₁) - Q H₁ (w_star H₁) := by
        rw [hEH, hEH1]; have := hwH_min (w_star H₁ - w₀) hw1_mem; rw [add_sub_cancel] at this; linarith
      have hge_lower : Q H (w_star H) - Q H₁ (w_star H) ≤ E H - E H₁ := by
        rw [hEH, hEH1]; have := hw1_min (w_star H - w₀) hwH_mem; rw [add_sub_cancel] at this; linarith
      let δw : V := w_star H - w_star H₁
      have hgap : |(Q H (w_star H) - Q H₁ (w_star H)) - (Q H (w_star H₁) - Q H₁ (w_star H₁))| ≤
          (L₁ * (2 * L_sum + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * L₁ * |H - H₁|)) * |H - H₁| ^ 2 := by
        have hrew : (Q H (w_star H) - Q H₁ (w_star H)) - (Q H (w_star H₁) - Q H₁ (w_star H₁)) =
            ∑ k : Fin m, (c k H - c k H₁) * (2 * B k (w_star H₁) δw + B k δw δw) := by
          have hwH_eq : w_star H = w_star H₁ + δw := by dsimp only [δw]; abel
          dsimp only [Q]
          rw [hwH_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [hB_add, map_add, map_add, hB_symm k δw (w_star H₁)]; ring
        rw [hrew]
        have h1 : |∑ k : Fin m, (c k H - c k H₁) * (2 * B k (w_star H₁) δw + B k δw δw)| ≤
            (2 * L_sum * ‖δw‖ + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * ‖δw‖ ^ 2) * |H - H₁| := by
          calc |∑ k : Fin m, (c k H - c k H₁) * (2 * B k (w_star H₁) δw + B k δw δw)|
              ≤ ∑ k : Fin m, |(c k H - c k H₁) * (2 * B k (w_star H₁) δw + B k δw δw)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, ((|c' k H₁| + 1) * |H - H₁|) *
                  (2 * (‖B k‖ * ‖w_star H₁‖ * ‖δw‖) + ‖B k‖ * ‖δw‖ * ‖δw‖) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul]
                refine mul_le_mul (hlip_H k) ?_ (abs_nonneg _) (by positivity)
                calc |2 * B k (w_star H₁) δw + B k δw δw|
                    ≤ |2 * B k (w_star H₁) δw| + |B k δw δw| := abs_add_le _ _
                  _ = 2 * |B k (w_star H₁) δw| + |B k δw δw| := by rw [abs_mul, abs_of_pos two_pos]
                  _ ≤ 2 * (‖B k‖ * ‖w_star H₁‖ * ‖δw‖) + ‖B k‖ * ‖δw‖ * ‖δw‖ :=
                    add_le_add (mul_le_mul_of_nonneg_left (hB_bound k (w_star H₁) δw) two_pos.le) (hB_bound k δw δw)
            _ = (2 * L_sum * ‖δw‖ + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * ‖δw‖ ^ 2) * |H - H₁| := by
                unfold L_sum
                rw [add_mul, mul_assoc 2, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
                  Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
        have hS_nn : 0 ≤ ∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖ := Finset.sum_nonneg fun k _ => by positivity
        have hL_nn : 0 ≤ L_sum := Finset.sum_nonneg fun k _ => by positivity
        have hsq_le : ‖δw‖ ^ 2 ≤ (L₁ * |H - H₁|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδw_norm 2
        have h2 : 2 * L_sum * ‖δw‖ + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * ‖δw‖ ^ 2 ≤
            2 * L_sum * (L₁ * |H - H₁|) + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * (L₁ * |H - H₁|) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hδw_norm (by positivity)) (mul_le_mul_of_nonneg_left hsq_le hS_nn)
        calc |∑ k : Fin m, (c k H - c k H₁) * (2 * B k (w_star H₁) δw + B k δw δw)|
            ≤ (2 * L_sum * ‖δw‖ + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * ‖δw‖ ^ 2) * |H - H₁| := h1
          _ ≤ (2 * L_sum * (L₁ * |H - H₁|) +
                (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * (L₁ * |H - H₁|) ^ 2) * |H - H₁| :=
              mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ = (L₁ * (2 * L_sum + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * L₁ * |H - H₁|)) * |H - H₁| ^ 2 := by ring
      rw [Real.norm_eq_abs, ← sub_div, abs_div]
      have hdiff_le : |(E H - E H₁) - (Q H (w_star H₁) - Q H₁ (w_star H₁))| ≤
          |(Q H (w_star H) - Q H₁ (w_star H)) - (Q H (w_star H₁) - Q H₁ (w_star H₁))| := by
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hH_pos : 0 < |H - H₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      calc |(E H - E H₁) - (Q H (w_star H₁) - Q H₁ (w_star H₁))| / |H - H₁|
          ≤ |(Q H (w_star H) - Q H₁ (w_star H)) - (Q H (w_star H₁) - Q H₁ (w_star H₁))| / |H - H₁| :=
            div_le_div_of_nonneg_right hdiff_le hH_pos.le
        _ ≤ ((L₁ * (2 * L_sum + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * L₁ * |H - H₁|)) * |H - H₁| ^ 2) / |H - H₁| :=
            div_le_div_of_nonneg_right hgap hH_pos.le
        _ = (L₁ * (2 * L_sum + (∑ k : Fin m, (|c' k H₁| + 1) * ‖B k‖) * L₁ * |H - H₁|)) * |H - H₁| := by
            field_simp [hH_pos.ne']
    have hsum := hdiff_zero.add hupper_tend
    rw [zero_add] at hsum
    exact hsum.congr fun H => by simp only [slope_def_field]; ring
  -- Assemble at H₀ and on a neighborhood of H₀, plus continuity of E'(H) at H₀!
  set L₀ : ℝ := (∑ k : Fin m, (|c' k H₀| + 1) * ‖B k‖ * ‖w_star H₀‖) / α
  have hL₀_nn : 0 ≤ L₀ := div_nonneg (Finset.sum_nonneg fun k _ => by positivity) hα.le
  have h0_res := hpoint H₀ hc_deriv.self_of_nhds hcoerc (hw_spec.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hw_cont : ContinuousAt w_star H₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp h0_res.1
    refine ⟨min δ₁ (ε / (L₀ + 1)), lt_min hδ₁_pos (by positivity), fun H hH => ?_⟩
    rw [dist_eq_norm]
    have h1 := hδ₁ (lt_of_lt_of_le hH (min_le_left _ _))
    have h2 : |H - H₀| < ε / (L₀ + 1) := by simpa [Real.dist_eq] using lt_of_lt_of_le hH (min_le_right _ _)
    calc ‖w_star H - w_star H₀‖ ≤ L₀ * |H - H₀| := h1
      _ ≤ (L₀ + 1) * |H - H₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L₀ + 1) * (ε / (L₀ + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hE'_cont : ContinuousAt (fun H => ∑ k : Fin m, c' k H * B k (w_star H) (w_star H)) H₀ := by
    have hsum_c : ∀ s : Finset (Fin m),
        ContinuousAt (fun H => ∑ k ∈ s, c' k H * B k (w_star H) (w_star H)) H₀ := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hc'_cont a).mul (((B a).continuous₂.continuousAt).comp (hw_cont.prodMk hw_cont))).add ih
    exact hsum_c Finset.univ
  have hw_pair : ∀ᶠ H in 𝓝 H₀, w_star H - w₀ ∈ V₀ ∧ ∀ v ∈ V₀, Q H (w_star H) ≤ Q H (w₀ + v) :=
    hw_spec.mono fun _ h => ⟨h.1, h.2.1⟩
  refine ⟨w_star, L₀, hL₀_nn, ?_, hE'_cont⟩
  filter_upwards [hw_spec, h0_res.1, hc_deriv, eventually_eventually_nhds.mpr hcoerc,
    eventually_eventually_nhds.mpr hw_pair]
    with H hws hlip hcd hco_H hws_H
  exact ⟨hws.1, hws.2.1, hws.2.2, hE_eq H (w_star H) hws.1 hws.2.1, hlip,
    (hpoint H hcd hco_H hws_H).2⟩

/-! ### Part 4: Concrete 3D Slab Integral Scaling & Zero-Extension Preservation -/

/-- **Concrete 3D slab integral scaling (`eq:thm6b_vir`, Step 1):**
For any 3D elastic strain-energy density $e(x, z)$ on $\Omega_H = \mathbb{R}^2 \times (0, H)$
that rescales as $e_\lambda(x, z) = \lambda^2 e(\lambda x, \lambda z)$ under $w_\lambda(x, z) = w(\lambda x, \lambda z)$
(exact for EVERY 21-constant anisotropic linear elastic tensor $\mathbb{C}_{ijkl}$ since $\nabla w_\lambda = \lambda (\nabla w)_\lambda$!),
$$\int_{\mathbb{R}^2} \int_0^H \lambda^2 e(\lambda x, \lambda z)\,dz\,dx
  = \lambda^{-1} \int_{\mathbb{R}^2} \int_0^{\lambda H} e(y, \zeta)\,d\zeta\,dy!$$ -/
theorem slab_integral_3d_scale {H lam : ℝ} (hH : 0 < H) (hlam : 0 < lam) (e : R2 → ℝ → ℝ) :
    (∫ x : R2, ∫ z in Set.Ioo (0 : ℝ) H, lam ^ 2 * e (lam • x) (lam * z)) =
      lam⁻¹ * ∫ y : R2, ∫ ζ in Set.Ioo (0 : ℝ) (lam * H), e y ζ := by
  have hinner : ∀ x : R2,
      (∫ z in Set.Ioo (0 : ℝ) H, lam ^ 2 * e (lam • x) (lam * z)) =
      lam * ∫ ζ in Set.Ioo (0 : ℝ) (lam * H), e (lam • x) ζ := by
    intro x
    rw [integral_const_mul]
    have hchg : (∫ z in Set.Ioo (0 : ℝ) H, e (lam • x) (lam * z)) =
        lam⁻¹ * ∫ ζ in Set.Ioo (0 : ℝ) (lam * H), e (lam • x) ζ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hH.le, ← intervalIntegral.integral_of_le (mul_pos hlam hH).le,
        intervalIntegral.integral_comp_mul_left (fun ζ => e (lam • x) ζ) hlam.ne', mul_zero, smul_eq_mul]
    rw [hchg]
    field_simp [hlam.ne']
  simp_rw [hinner]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (volume : Measure R2)
      (fun y : R2 => ∫ ζ in Set.Ioo (0 : ℝ) (lam * H), e y ζ) lam (hR := hlam.le)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hlam.ne']

/-- **Concrete 3D slab zero-extension energy preservation (`eq:thm6b_vir`, Step 3):**
For any $0 < H_1 \le H_2$ and any 3D strain-energy density $e(x, z)$ on $\mathbb{R}^2 \times (0, H_1)$
extended by $0$ on $\mathbb{R}^2 \times [H_1, H_2)$ (exact when the 3D displacement field $\mathbf{w}$
is extended by $\mathbf{0}$ on $[H_1, H_2)$, since $\nabla\mathbf{0} = \mathbf{0}$!),
the 3D slab strain energy is identically preserved:
$$\int_{\mathbb{R}^2} \int_0^{H_2} \mathbf{1}_{(0, H_1)}(z)\,e(x, z)\,dz\,dx
  = \int_{\mathbb{R}^2} \int_0^{H_1} e(x, z)\,dz\,dx.$$ -/
theorem slab_integral_zero_extension {H₁ H₂ : ℝ} (_hH₁ : 0 < H₁) (hle : H₁ ≤ H₂) (e : R2 → ℝ → ℝ) :
    (∫ x : R2, ∫ z in Set.Ioo (0 : ℝ) H₂, (Set.Ioo (0 : ℝ) H₁).indicator (e x) z) =
      ∫ x : R2, ∫ z in Set.Ioo (0 : ℝ) H₁, e x z := by
  congr 1; ext x
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hle)]

/-! ### Part 5: Concrete 21-Constant 3D Elasticity Tensor & Bonded Slab Variational Energy -/

/-- General 21-constant anisotropic 3D linear elasticity tensor $\mathbb{C}_{ijkl}$ represented
as a symmetric positive-definite bilinear form on $3 \times 3$ displacement-gradient matrices
(21 independent elastic constants in 3D via minor + major symmetries). -/
structure ElasticTensor3D where
  C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  major_symm : ∀ i j k l, C i j k l = C k l i j
  minor_symm_left : ∀ i j k l, C i j k l = C j i k l
  pos_def : ∃ α₀ > 0, ∀ G : Fin 3 → Fin 3 → ℝ,
    α₀ * ∑ i : Fin 3, ∑ j : Fin 3, ((G i j + G j i) / 2) ^ 2 ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * G i j * G k l

/-- Strain-energy density $\frac{1}{2} \mathbb{C}_{ijkl} G_{ij} G_{kl}$ for a 3D displacement
gradient $G : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to \mathbb{R}$. -/
noncomputable def ElasticTensor3D.density (T : ElasticTensor3D) (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G i j * G k l

theorem ElasticTensor3D.density_smul (T : ElasticTensor3D) (lam : ℝ) (G : Fin 3 → Fin 3 → ℝ) :
    T.density (fun i j => lam * G i j) = lam ^ 2 * T.density G := by
  unfold ElasticTensor3D.density
  rw [mul_left_comm (lam ^ 2) (1 / 2 : ℝ)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring

theorem ElasticTensor3D.density_zero (T : ElasticTensor3D) :
    T.density (fun _ _ => (0 : ℝ)) = 0 := by
  unfold ElasticTensor3D.density
  simp only [mul_zero, Finset.sum_const_zero]

/-- Concrete 3D slab strain energy $\frac{1}{2} \int_{\mathbb{R}^2}\int_0^H \mathbb{C} : (\nabla\mathbf{w} \otimes \nabla\mathbf{w})\,dz\,dx$
for a 3D displacement-gradient field $G : \mathbb{R}^2 \to \mathbb{R} \to \mathrm{Fin}\,3 \to \mathrm{Fin}\,3 \to \mathbb{R}$. -/
noncomputable def slab3DEnergy (T : ElasticTensor3D) (H : ℝ)
    (G : R2 → ℝ → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∫ x : R2, ∫ z in Set.Ioo (0 : ℝ) H, T.density (G x z)

/-- **Exact 3D dilation scaling of `slab3DEnergy` (directly via `slab_integral_3d_scale`!):**
Under $\mathbf{w}_\lambda(x, z) = \mathbf{w}(\lambda x, \lambda z)$, the gradient rescales as
$G_\lambda(x, z) = \lambda G(\lambda x, \lambda z)$, so
$U_{\mathrm{slab}}^{(H)}[\mathbf{w}_\lambda] = \lambda^{-1} U_{\mathrm{slab}}^{(\lambda H)}[\mathbf{w}]$. -/
theorem slab3DEnergy_scale (T : ElasticTensor3D) {H lam : ℝ} (hH : 0 < H) (hlam : 0 < lam)
    (G : R2 → ℝ → Fin 3 → Fin 3 → ℝ) :
    slab3DEnergy T H (fun x z i j => lam * G (lam • x) (lam * z) i j) =
      lam⁻¹ * slab3DEnergy T (lam * H) G := by
  unfold slab3DEnergy
  simp_rw [T.density_smul]
  exact slab_integral_3d_scale hH hlam (fun x z => T.density (G x z))

/-- **Exact zero-extension preservation of `slab3DEnergy` (directly via `slab_integral_zero_extension`!):**
Extending a bonded slab field on $\mathbb{R}^2 \times (0, H_1)$ by $\mathbf{0}$ on $[H_1, H_2)$
(so $G = 0$ outside $(0, H_1)$) preserves `slab3DEnergy` identically! -/
theorem slab3DEnergy_zero_ext (T : ElasticTensor3D) {H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hle : H₁ ≤ H₂)
    (G : R2 → ℝ → Fin 3 → Fin 3 → ℝ) :
    slab3DEnergy T H₂ (fun x z => if z ∈ Set.Ioo (0 : ℝ) H₁ then G x z else fun _ _ => 0) =
      slab3DEnergy T H₁ G := by
  unfold slab3DEnergy
  have hrew : ∀ x z,
      T.density (if z ∈ Set.Ioo (0 : ℝ) H₁ then G x z else fun _ _ => 0) =
      (Set.Ioo (0 : ℝ) H₁).indicator (fun ζ => T.density (G x ζ)) z := fun x z => by
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) H₁
    · simp [hz]
    · simp [hz, T.density_zero]
  simp_rw [hrew]
  exact slab_integral_zero_extension hH₁ hle (fun x z => T.density (G x z))

/-- Nonnegativity of `T.density G` derived directly from `T.pos_def`! -/
theorem ElasticTensor3D.density_nonneg (T : ElasticTensor3D) (G : Fin 3 → Fin 3 → ℝ) :
    0 ≤ T.density G := by
  obtain ⟨α₀, hα₀, hpd⟩ := T.pos_def
  unfold ElasticTensor3D.density
  have hsum_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ((G i j + G j i) / 2) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 := hpd G
  have h2 : 0 ≤ α₀ * ∑ i : Fin 3, ∑ j : Fin 3, ((G i j + G j i) / 2) ^ 2 :=
    mul_nonneg hα₀.le hsum_nn
  linarith

/-- Symmetric bilinear strain-energy density $\mathbb{C}_{ijkl} G^{(1)}_{ij} G^{(2)}_{kl}$
(cross-term in the `(H, 1, H⁻¹)` pullback decomposition). -/
noncomputable def ElasticTensor3D.bilinear (T : ElasticTensor3D) (G₁ G₂ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₁ i j * G₂ k l

theorem ElasticTensor3D.density_add_smul (T : ElasticTensor3D) (a : ℝ) (G₁ G₂ : Fin 3 → Fin 3 → ℝ) :
    T.density (fun i j => G₁ i j + a * G₂ i j) =
      T.density G₁ + a * T.bilinear G₁ G₂ + a ^ 2 * T.density G₂ := by
  unfold ElasticTensor3D.density ElasticTensor3D.bilinear
  have hcross :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₂ i j * G₁ k l) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₁ i j * G₂ k l) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₂ i j * G₁ k l)
        = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, T.C p.1 p.2 q.1 q.2 * G₂ p.1 p.2 * G₁ q.1 q.2 := by
          simp [Fintype.sum_prod_type]
      _ = ∑ q : Fin 3 × Fin 3, ∑ p : Fin 3 × Fin 3, T.C p.1 p.2 q.1 q.2 * G₂ p.1 p.2 * G₁ q.1 q.2 :=
          Finset.sum_comm
      _ = ∑ q : Fin 3 × Fin 3, ∑ p : Fin 3 × Fin 3, T.C q.1 q.2 p.1 p.2 * G₁ q.1 q.2 * G₂ p.1 p.2 := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by
            rw [T.major_symm]; ring
      _ = ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, T.C k l i j * G₁ k l * G₂ i j := by
          simp [Fintype.sum_prod_type]
  have hexp :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        T.C i j k l * (G₁ i j + a * G₂ i j) * (G₁ k l + a * G₂ k l)) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₁ i j * G₁ k l) +
      a * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₁ i j * G₂ k l) +
      a * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₂ i j * G₁ k l) +
      a ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G₂ i j * G₂ k l) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hcross]; ring

/-- Iterated integrability on the slab. Representatives on exceptional vertical
lines are chosen so that all the inner integrals exist. -/
structure SlabL1 (H : ℝ) (e : R2 → ℝ → ℝ) : Prop where
  inner : ∀ x, IntegrableOn (e x) (Ioo 0 H) volume
  outer : Integrable (fun x : R2 => ∫ z in Ioo 0 H, e x z) volume

lemma SlabL1.rescale {H K a b : ℝ} (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (hK : b * H = K) {e : R2 → ℝ → ℝ} (h : SlabL1 K e) :
    SlabL1 H (fun x z => e (a • x) (b * z)) := by
  subst K
  constructor
  · intro x
    have hi := (integrable_indicator_iff measurableSet_Ioo).mpr (h.inner (a • x))
    refine ((hi.comp_smul hb.ne').integrableOn (s := Ioo (0 : ℝ) H)).congr_fun
      (fun z hz => ?_) measurableSet_Ioo
    have hz' : b • z ∈ Ioo (0 : ℝ) (b * H) :=
      ⟨mul_pos hb hz.1, mul_lt_mul_of_pos_left hz.2 hb⟩
    exact Set.indicator_of_mem hz' _
  · have hchg : ∀ x : R2, (∫ z in Ioo (0 : ℝ) H, e (a • x) (b * z)) =
        b⁻¹ * ∫ ζ in Ioo (0 : ℝ) (b * H), e (a • x) ζ := by
      intro x
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hH.le, ← intervalIntegral.integral_of_le (mul_pos hb hH).le,
        intervalIntegral.integral_comp_mul_left (e (a • x)) hb.ne', mul_zero, smul_eq_mul]
    simp_rw [hchg]
    exact (h.outer.comp_smul ha.ne').const_mul _

lemma SlabL1.zeroExt {H K : ℝ} (hle : H ≤ K) {e : R2 → ℝ → ℝ} (h : SlabL1 H e) :
    SlabL1 K (fun x => (Ioo (0 : ℝ) H).indicator (e x)) := by
  constructor
  · exact fun x => ((integrable_indicator_iff measurableSet_Ioo).mpr (h.inner x)).integrableOn
  · simp_rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (Ioo_subset_Ioo_right hle)]
    exact h.outer

abbrev SlabMatrix := Fin 3 → Fin 3 → ℝ
abbrev SlabGradient := R2 → ℝ → SlabMatrix

/-- Every continuous degree-two integrand of a square-integrable gradient
is integrable. Conversely these tests include the square of every entry. -/
def SlabMoments (H : ℝ) (G : SlabGradient) : Prop :=
  ∀ P : SlabMatrix → ℝ, Continuous P →
    (∀ (c : ℝ) (M : SlabMatrix), P (fun i j => c * M i j) = c ^ 2 * P M) →
      SlabL1 H (fun x z => P (G x z))

lemma SlabMoments.density {H : ℝ} {G : SlabGradient} (h : SlabMoments H G)
    (T : ElasticTensor3D) : SlabL1 H (fun x z => T.density (G x z)) :=
  h T.density (by unfold ElasticTensor3D.density; fun_prop) T.density_smul

/-- The line integral condition is imposed for each displacement e and
almost every starting point. It is invariant under changing a representative
on a null set. It identifies both horizontal weak derivatives, including
on nonsmooth fields, without relying on classical differentiability. -/
def HorizontalFTC (w : R2 → ℝ → Fin 3 → ℝ) (G : SlabGradient) (z : ℝ) : Prop :=
  ∀ (e : R2) (i : Fin 3), ∀ᵐ x : R2 ∂volume,
    w (x + e) z i - w x z i =
      ∫ t in (0 : ℝ)..1, G (x + t • e) z i 0 * e 0 + G (x + t • e) z i 1 * e 1

/-- Bonded Sobolev fields in line-integral representatives. Vertical lines
use the absolutely continuous representative up to both ends. On exceptional
lines one may interpolate between the prescribed trace and zero. All
square-integrability and horizontal identities are insensitive to those choices.
The admissible space does not depend on the stiffness tensor. -/
structure BondedSlabField (_T : ElasticTensor3D) (H : ℝ) (u : R2 → ℝ) where
  w : R2 → ℝ → Fin 3 → ℝ
  G : SlabGradient
  top_trace : ∀ x : R2, w x 0 2 = u x
  bottom_bonded : ∀ x : R2, ∀ z : ℝ, H ≤ z → ∀ i : Fin 3, w x z i = 0
  meas_w : ∀ i, Measurable (fun p : R2 × ℝ => w p.1 p.2 i)
  meas_G : ∀ i j, Measurable (fun p : R2 × ℝ => G p.1 p.2 i j)
  sq_w : ∀ i, SlabL1 H (fun x z => (w x z i) ^ 2)
  moments : SlabMoments H G
  horizontal_ftc : ∀ᵐ z ∂volume.restrict (Ioo 0 H), HorizontalFTC w G z
  vert_int : ∀ x : R2, ∀ i : Fin 3, IntervalIntegrable (fun z : ℝ => G x z i 2) volume 0 H
  vertical_ftc : ∀ x : R2, ∀ i : Fin 3, ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ H →
    w x z₂ i - w x z₁ i = ∫ z in z₁..z₂, G x z i 2

noncomputable def slabFactor (a b : ℝ) (j : Fin 3) : ℝ := if j = 2 then b else a

/-- Simultaneous horizontal and vertical changes of scale, including the
vertical change alone. Each column of the gradient takes its own factor. -/
noncomputable def BondedSlabField.rescale {T : ElasticTensor3D} {K H a b : ℝ} {u v : R2 → ℝ}
    (F : BondedSlabField T K u) (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (hK : b * H = K) (hv : ∀ x, u (a • x) = v x) : BondedSlabField T H v where
  w := fun x z i => F.w (a • x) (b * z) i
  G := fun x z i j => slabFactor a b j * F.G (a • x) (b * z) i j
  top_trace := fun x => by rw [mul_zero, F.top_trace, hv]
  bottom_bonded := fun x z hz i => F.bottom_bonded (a • x) (b * z)
    (hK ▸ mul_le_mul_of_nonneg_left hz hb.le) i
  meas_w := fun i => (F.meas_w i).comp
    (show Measurable (fun p : R2 × ℝ => (a • p.1, b * p.2)) by fun_prop)
  meas_G := fun i j => measurable_const.mul ((F.meas_G i j).comp
    (show Measurable (fun p : R2 × ℝ => (a • p.1, b * p.2)) by fun_prop))
  sq_w := fun i => (F.sq_w i).rescale hH ha hb hK
  moments := fun P hc hq => by
    let P' : SlabMatrix → ℝ := fun M => P (fun i j => slabFactor a b j * M i j)
    have hc' : Continuous P' := hc.comp (by fun_prop)
    have hq' : ∀ (c : ℝ) (M : SlabMatrix), P' (fun i j => c * M i j) = c ^ 2 * P' M := by
      intro c M
      unfold P'
      rw [← hq]
      congr 1
      funext i j
      ring
    exact (F.moments P' hc' hq').rescale hH ha hb hK
  horizontal_ftc := by
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp F.horizontal_ftc
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hb.ne').ae h1]
      with z hz hm e i
    have hm' : b * z ∈ Ioo (0 : ℝ) K :=
      ⟨mul_pos hb hm.1, (mul_lt_mul_of_pos_left hm.2 hb).trans_eq hK⟩
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure R2) ha.ne').ae
      (hz hm' (a • e) i)] with x hx
    simp only [smul_eq_mul] at hx
    rw [smul_add, hx]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [smul_add, smul_comm t a e]
    simp [slabFactor, smul_eq_mul]
    <;> ring
  vert_int := fun x i => by
    subst K
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_pos hb hH).le).mp (F.vert_int (a • x) i)
    have hind : Integrable ((Set.Ioc (0 : ℝ) (b * H)).indicator (fun ζ => F.G (a • x) ζ i 2)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr h0
    have hcomp := (hind.comp_smul hb.ne').integrableOn (s := Set.Ioc (0 : ℝ) H)
    have hcongr : IntegrableOn (fun z : ℝ => F.G (a • x) (b * z) i 2) (Set.Ioc (0 : ℝ) H) volume := by
      refine hcomp.congr_fun (fun z hz => ?_) measurableSet_Ioc
      have hbz : b • z ∈ Set.Ioc (0 : ℝ) (b * H) :=
        ⟨mul_pos hb hz.1, mul_le_mul_of_nonneg_left hz.2 hb.le⟩
      dsimp only; rw [Set.indicator_of_mem hbz, smul_eq_mul]
    exact hcongr.const_mul b
  vertical_ftc := fun x i z₁ z₂ hz₁ h12 hz₂ => by
    subst K
    simp only [slabFactor, ↓reduceIte]
    have hftc := F.vertical_ftc (a • x) i (b * z₁) (b * z₂)
      (mul_nonneg hb.le hz₁) (mul_le_mul_of_nonneg_left h12 hb.le)
      (mul_le_mul_of_nonneg_left hz₂ hb.le)
    rw [hftc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun ζ => F.G (a • x) ζ i 2) hb.ne', smul_eq_mul]
    field_simp [hb.ne']

/-- **PROVED zero-extension closure of `BondedSlabField`:**
for $0 < H_1 \le H_2$, extending a bonded slab field on $\mathbb{R}^2 \times (0, H_1)$ by
$\mathbf{0}$ on $[H_1, \infty)$ produces a concrete `BondedSlabField T H₂ u` with identical energy! -/
noncomputable def BondedSlabField.zeroExt {T : ElasticTensor3D} {H₁ H₂ : ℝ} {u : R2 → ℝ}
    (hH₁ : 0 < H₁) (hle : H₁ ≤ H₂) (F : BondedSlabField T H₁ u) :
    BondedSlabField T H₂ u where
  w := fun x z i => if z < H₁ then F.w x z i else 0
  G := fun x z => if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0
  top_trace := fun x => by simp [hH₁, F.top_trace x]
  bottom_bonded := fun x z hz i => by
    have hn : ¬ (z < H₁) := not_lt.mpr (hle.trans hz)
    simp [hn]
  meas_w := fun i => Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    (F.meas_w i) measurable_const
  meas_G := fun i j => by
    simp only [ite_apply]
    exact Measurable.ite (measurable_snd measurableSet_Ioo) (F.meas_G i j) measurable_const
  sq_w := fun i => by
    have hs : (fun x z => (if z < H₁ then F.w x z i else 0) ^ 2) =
        (fun x z => if z < H₁ then (F.w x z i) ^ 2 else 0) := by
      funext x z; split <;> simp
    rw [hs]
    have h0 := (F.sq_w i).zeroExt hle
    have he : ∀ x : R2, (fun z => if z < H₁ then (F.w x z i) ^ 2 else 0) =ᵐ[volume.restrict (Ioo 0 H₂)]
        (Ioo (0 : ℝ) H₁).indicator (fun z => (F.w x z i) ^ 2) := fun x => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      simp [Set.indicator, hz.1]
    constructor
    · exact fun x => (h0.inner x).congr (he x).symm
    · simp_rw [fun x => integral_congr_ae (he x)]
      exact h0.outer
  moments := fun P hc hq => by
    have hzero : P (fun _ _ => 0) = 0 := by simpa using hq 0 0
    have he : (fun x z => P (if z ∈ Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0)) =
        fun x => (Ioo (0 : ℝ) H₁).indicator (fun z => P (F.G x z)) := by
      funext x z; by_cases hz : z ∈ Ioo (0 : ℝ) H₁ <;> simp [hz, hzero]
    rw [he]
    exact (F.moments P hc hq).zeroExt hle
  horizontal_ftc := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp F.horizontal_ftc] with z hz hm
    by_cases hlt : z < H₁
    · have hm' : z ∈ Ioo (0 : ℝ) H₁ := ⟨hm.1, hlt⟩
      simpa only [HorizontalFTC, hlt, hm', ↓reduceIte] using hz hm'
    · simp [HorizontalFTC, hlt]
  vert_int := fun x i => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hH₁.trans_le hle).le]
    have h0 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH₁.le).mp (F.vert_int x i)).mono_set
      Set.Ioo_subset_Ioc_self
    have hrew : (fun z : ℝ => (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2) =
        (Set.Ioo (0 : ℝ) H₁).indicator (fun z => F.G x z i 2) := by
      ext z; by_cases hz : z ∈ Set.Ioo (0 : ℝ) H₁ <;> simp [hz]
    rw [hrew]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr h0).integrableOn
  vertical_ftc := fun x i z₁ z₂ hz₁ h12 hz₂ => by
    have hleft : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ H₁ →
        (∫ z in a..b, (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2) =
        ∫ z in a..b, F.G x z i 2 := fun a b ha hab hb => by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hmem : z ∈ Set.Ioo (0 : ℝ) H₁ := ⟨lt_of_le_of_lt ha hz.1, lt_of_lt_of_le hz.2 hb⟩
      simp [hmem]
    have hright : ∀ a b : ℝ, H₁ ≤ a → a ≤ b →
        (∫ z in a..b, (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2) = 0 := fun a b ha hab => by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      have h0 : ∀ z ∈ Set.Ioo a b, (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2 = 0 := by
        intro z hz
        have hnot : z ∉ Set.Ioo (0 : ℝ) H₁ := fun hm => not_lt.mpr (ha.trans hz.1.le) hm.2
        simp [hnot]
      rw [setIntegral_congr_fun measurableSet_Ioo h0, integral_zero]
    have hw_eq : ∀ z : ℝ, z ≤ H₁ → (if z < H₁ then F.w x z i else 0) = F.w x z i := fun z hz => by
      by_cases hlt : z < H₁
      · simp [hlt]
      · simp [hlt, F.bottom_bonded x z (le_of_not_gt hlt) i]
    by_cases h2 : z₂ ≤ H₁
    · rw [hw_eq z₂ h2, hw_eq z₁ (h12.trans h2), hleft z₁ z₂ hz₁ h12 h2]
      exact F.vertical_ftc x i z₁ z₂ hz₁ h12 h2
    · push Not at h2
      by_cases h1 : H₁ ≤ z₁
      · rw [ite_eq_right (not_lt.mpr (h1.trans h12)), ite_eq_right (not_lt.mpr h1), sub_self, hright z₁ z₂ h1 h12]
      · push Not at h1
        have hie : Integrable (fun z : ℝ =>
            (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2) volume := by
          have h0 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH₁.le).mp (F.vert_int x i)).mono_set
            Set.Ioo_subset_Ioc_self
          have hrew : (fun z : ℝ => (if z ∈ Set.Ioo (0 : ℝ) H₁ then F.G x z else fun _ _ => 0) i 2) =
              (Set.Ioo (0 : ℝ) H₁).indicator (fun z => F.G x z i 2) := by
            ext z; by_cases hz : z ∈ Set.Ioo (0 : ℝ) H₁ <;> simp [hz]
          rw [hrew]
          exact (integrable_indicator_iff measurableSet_Ioo).mpr h0
        have hi1 : IntervalIntegrable _ volume z₁ H₁ := hie.intervalIntegrable
        have hi2 : IntervalIntegrable _ volume H₁ z₂ := hie.intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          hleft z₁ H₁ hz₁ h1.le le_rfl, hright H₁ z₂ le_rfl h2.le, add_zero,
          ite_eq_right (not_lt.mpr h2.le), ite_eq_left h1, ← F.bottom_bonded x H₁ le_rfl i]
        exact F.vertical_ftc x i z₁ H₁ hz₁ h1.le le_rfl

/-- Concrete variational 21-constant bonded 3D slab energy $U_{\mathrm{slab}}^{(H)}[u]$
defined directly as the infimum of `slab3DEnergy T H F.G` over ALL concrete `BondedSlabField T H u`
(ZERO arbitrary `Adm` parameter!). -/
noncomputable def U_slab_3D (T : ElasticTensor3D) (H : ℝ) (u : R2 → ℝ) : ℝ :=
  sInf {y : ℝ | ∃ F : BondedSlabField T H u, y = slab3DEnergy T H F.G}

lemma U_slab_3D_bddBelow (T : ElasticTensor3D) (H : ℝ) (u : R2 → ℝ) :
    BddBelow {y : ℝ | ∃ F : BondedSlabField T H u, y = slab3DEnergy T H F.G} :=
  ⟨0, fun _ ⟨F, hy⟩ => hy ▸ integral_nonneg fun x => integral_nonneg fun z => T.density_nonneg _⟩

/-- **PROVED non-degeneracy / vertical Poincaré lower bound for `U_slab_3D`:**
For EVERY positive-definite 21-constant tensor `T` (with coercivity constant `α₀ > 0`),
every thickness `H > 0`, and every trace `u` with `Nonempty (BondedSlabField T H u)` and
`Integrable (fun x => (u x) ^ 2) volume`,
$$\frac{\alpha_0}{2 H} \int_{\mathbb{R}^2} u(x)^2\,dx \le U_{\mathrm{slab}}^{(H)}[u].$$
In particular, $U_{\mathrm{slab}}^{(H)}[u] > 0$ whenever $\int_{\mathbb{R}^2} u(x)^2\,dx > 0$! -/
theorem U_slab_3D_ge_poincare (T : ElasticTensor3D) {H α₀ : ℝ} (hH : 0 < H) (hα₀ : 0 < α₀)
    (hpd : ∀ G : Fin 3 → Fin 3 → ℝ,
      α₀ * ∑ i : Fin 3, ∑ j : Fin 3, ((G i j + G j i) / 2) ^ 2 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, T.C i j k l * G i j * G k l)
    {u : R2 → ℝ} (hu_adm : Nonempty (BondedSlabField T H u))
    (hu_sq : Integrable (fun x : R2 => (u x) ^ 2) volume) :
    (α₀ / (2 * H)) * ∫ x : R2, (u x) ^ 2 ≤ U_slab_3D T H u := by
  obtain ⟨F₀⟩ := hu_adm
  unfold U_slab_3D
  refine le_csInf ⟨_, F₀, rfl⟩ ?_
  rintro _ ⟨F, rfl⟩
  have hpt : ∀ x : R2, (α₀ / (2 * H)) * (u x) ^ 2 ≤ ∫ z in Set.Ioo (0 : ℝ) H, T.density (F.G x z) := by
    intro x
    have hu_eq : -u x = ∫ z in (0 : ℝ)..H, F.G x z 2 2 := by
      have h1 := F.vertical_ftc x 2 0 H le_rfl hH.le le_rfl
      rw [F.bottom_bonded x H le_rfl 2, F.top_trace x, zero_sub] at h1
      exact h1
    have hsq_le : ∀ z : ℝ, (α₀ / 2) * (F.G x z 2 2) ^ 2 ≤ T.density (F.G x z) := fun z => by
      have h1 := hpd (F.G x z)
      have hdiag : (F.G x z 2 2) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ((F.G x z i j + F.G x z j i) / 2) ^ 2 := by
        have hrow : ((F.G x z 2 2 + F.G x z 2 2) / 2) ^ 2 ≤
            ∑ j : Fin 3, ((F.G x z 2 j + F.G x z j 2) / 2) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ((F.G x z 2 j + F.G x z j 2) / 2)) (Finset.mem_univ (2 : Fin 3))
        have htot : (∑ j : Fin 3, ((F.G x z 2 j + F.G x z j 2) / 2) ^ 2) ≤
            ∑ i : Fin 3, ∑ j : Fin 3, ((F.G x z i j + F.G x z j i) / 2) ^ 2 :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
            sq_nonneg ((F.G x z i j + F.G x z j i) / 2)) (Finset.mem_univ (2 : Fin 3))
        have hsimp : ((F.G x z 2 2 + F.G x z 2 2) / 2) ^ 2 = (F.G x z 2 2) ^ 2 := by ring
        linarith
      unfold ElasticTensor3D.density
      nlinarith [mul_le_mul_of_nonneg_left hdiag hα₀.le]
    -- Cauchy-Schwarz on [0, H]: (∫_0^H g)^2 ≤ H * ∫_0^H g^2 via 0 ≤ ∫_0^H (g - c)^2!
    set c : ℝ := (-u x) / H
    have hcs : (u x) ^ 2 ≤ H * ∫ z in Set.Ioo (0 : ℝ) H, (2 / α₀) * T.density (F.G x z) := by
      have hpw : ∀ z : ℝ, 2 * c * F.G x z 2 2 - c ^ 2 ≤ (2 / α₀) * T.density (F.G x z) := fun z => by
        have h1 : 2 * c * F.G x z 2 2 - c ^ 2 ≤ (F.G x z 2 2) ^ 2 := by nlinarith [sq_nonneg (F.G x z 2 2 - c)]
        have h2 : (F.G x z 2 2) ^ 2 ≤ (2 / α₀) * T.density (F.G x z) := by
          have := mul_le_mul_of_nonneg_left (hsq_le z) (by positivity : 0 ≤ 2 / α₀)
          have hcancel : (2 / α₀) * ((α₀ / 2) * (F.G x z 2 2) ^ 2) = (F.G x z 2 2) ^ 2 := by
            field_simp [hα₀.ne']
          linarith
        exact h1.trans h2
      have hi_l : IntegrableOn (fun z : ℝ => 2 * c * F.G x z 2 2 - c ^ 2) (Set.Ioo (0 : ℝ) H) volume := by
        have hg := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp (F.vert_int x 2)).mono_set
          Set.Ioo_subset_Ioc_self
        exact (hg.const_mul (2 * c)).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      have hi_r : IntegrableOn (fun z : ℝ => (2 / α₀) * T.density (F.G x z)) (Set.Ioo (0 : ℝ) H) volume :=
        ((F.moments.density T).inner x).const_mul (2 / α₀)
      have hint_le := setIntegral_mono_on hi_l hi_r measurableSet_Ioo (fun z _ => hpw z)
      have hleft_val : (∫ z in Set.Ioo (0 : ℝ) H, (2 * c * F.G x z 2 2 - c ^ 2)) = (u x) ^ 2 / H := by
        have hg := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH.le).mp (F.vert_int x 2)).mono_set
          Set.Ioo_subset_Ioc_self
        rw [integral_sub (hg.const_mul (2 * c)) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
          integral_const_mul, setIntegral_const, smul_eq_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le, ← hu_eq,
          measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hH.le]
        unfold c; field_simp [hH.ne']; ring
      rw [hleft_val] at hint_le
      have hmul := mul_le_mul_of_nonneg_left hint_le hH.le
      rwa [mul_div_cancel₀ _ hH.ne'] at hmul
    rw [integral_const_mul] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ α₀ / (2 * H))
    have hcancel : (α₀ / (2 * H)) * (H * ((2 / α₀) * ∫ z in Set.Ioo (0 : ℝ) H, T.density (F.G x z))) =
        ∫ z in Set.Ioo (0 : ℝ) H, T.density (F.G x z) := by
      field_simp [hH.ne', hα₀.ne']
    linarith
  rw [← integral_const_mul]
  exact integral_mono (hu_sq.const_mul (α₀ / (2 * H))) (F.moments.density T).outer hpt

/-- **Non-degeneracy corollary:** `U_slab_3D T H u > 0` for every trace `u` with `0 < ∫ u²`! -/
theorem U_slab_3D_pos_of_L2_pos (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H)
    {u : R2 → ℝ} (hu_adm : Nonempty (BondedSlabField T H u))
    (hu_sq : Integrable (fun x : R2 => (u x) ^ 2) volume)
    (hu_pos : 0 < ∫ x : R2, (u x) ^ 2) :
    0 < U_slab_3D T H u := by
  obtain ⟨α₀, hα₀, hpd⟩ := T.pos_def
  exact lt_of_lt_of_le (mul_pos (by positivity) hu_pos)
    (U_slab_3D_ge_poincare T hH hα₀ hpd hu_adm hu_sq)

/-- **PROVED concrete 3D dilation scaling and antitone thickness monotonicity of `U_slab_3D`
(ZERO `hAdm_scale`, ZERO `hAdm_zero_ext`, ZERO `hAdm_bdd`, and nonemptiness ONLY for the given `u`!):** -/
theorem U_slab_3D_scale_and_antitone (T : ElasticTensor3D) :
    (∀ {H lam : ℝ} {u : R2 → ℝ}, 0 < H → 0 < lam →
      Nonempty (BondedSlabField T (lam * H) u) →
      U_slab_3D T H (dilate lam u) = lam⁻¹ * U_slab_3D T (lam * H) u) ∧
    (∀ {H₁ H₂ : ℝ} {u : R2 → ℝ}, 0 < H₁ → H₁ ≤ H₂ →
      Nonempty (BondedSlabField T H₁ u) →
      U_slab_3D T H₂ u ≤ U_slab_3D T H₁ u) := by
  constructor
  · intro H lam u hH hlam ⟨F₀⟩
    have hset : {y : ℝ | ∃ F : BondedSlabField T H (dilate lam u), y = slab3DEnergy T H F.G} =
        (fun z => lam⁻¹ * z) '' {z : ℝ | ∃ F : BondedSlabField T (lam * H) u, z = slab3DEnergy T (lam * H) F.G} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨F, rfl⟩
        let F₁ : BondedSlabField T (lam * H) u :=
          F.rescale (mul_pos hlam hH) (inv_pos.mpr hlam) (inv_pos.mpr hlam)
            (inv_mul_cancel_left₀ hlam.ne' H) (fun x => by simp [dilate, smul_inv_smul₀ hlam.ne'])
        have hG_eq : F.G = fun x z i j => lam * F₁.G (lam • x) (lam * z) i j := by
          funext x z i j
          simp [F₁, BondedSlabField.rescale, slabFactor, inv_smul_smul₀ hlam.ne',
            inv_mul_cancel_left₀ hlam.ne', mul_inv_cancel_left₀ hlam.ne']
        refine ⟨slab3DEnergy T (lam * H) F₁.G, ⟨F₁, rfl⟩, ?_⟩
        conv_rhs => rw [hG_eq]
        exact (slab3DEnergy_scale T hH hlam F₁.G).symm
      · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
        let F' : BondedSlabField T H (dilate lam u) :=
          F.rescale hH hlam hlam rfl (fun _ => rfl)
        refine ⟨F', ?_⟩
        simpa [F', BondedSlabField.rescale, slabFactor] using (slab3DEnergy_scale T hH hlam F.G).symm
    unfold U_slab_3D; rw [hset]
    have hmono : Monotone (fun z : ℝ => lam⁻¹ * z) := fun _ _ hab =>
      mul_le_mul_of_nonneg_left hab (inv_pos.mpr hlam).le
    have hne : {z : ℝ | ∃ F : BondedSlabField T (lam * H) u, z = slab3DEnergy T (lam * H) F.G}.Nonempty :=
      ⟨_, F₀, rfl⟩
    have hbdd := U_slab_3D_bddBelow T (lam * H) u
    have hbdd_im : BddBelow ((fun z : ℝ => lam⁻¹ * z) ''
        {z : ℝ | ∃ F : BondedSlabField T (lam * H) u, z = slab3DEnergy T (lam * H) F.G}) := by
      obtain ⟨b, hb⟩ := hbdd; exact ⟨lam⁻¹ * b, fun _ ⟨w, hw, he⟩ => he ▸ hmono (hb hw)⟩
    apply le_antisymm
    · have hinv : lam * sInf ((fun z : ℝ => lam⁻¹ * z) ''
          {z : ℝ | ∃ F : BondedSlabField T (lam * H) u, z = slab3DEnergy T (lam * H) F.G}) ≤
          sInf {z : ℝ | ∃ F : BondedSlabField T (lam * H) u, z = slab3DEnergy T (lam * H) F.G} := by
        refine le_csInf hne fun z hz => ?_
        have h1 := csInf_le hbdd_im ⟨z, hz, rfl⟩
        have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
        rwa [mul_inv_cancel_left₀ hlam.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hlam).le
      rwa [inv_mul_cancel_left₀ hlam.ne'] at h3
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩; exact hmono (csInf_le hbdd hz)
  · intro H₁ H₂ u hH₁ hle ⟨F₀⟩
    unfold U_slab_3D
    refine le_csInf ⟨_, F₀, rfl⟩ ?_
    rintro _ ⟨F, rfl⟩
    have h1 := slab3DEnergy_zero_ext T hH₁ hle F.G
    exact h1 ▸ csInf_le (U_slab_3D_bddBelow T H₂ u) ⟨F.zeroExt hH₁ hle, rfl⟩


/-- Columns with horizontal derivatives and with the vertical derivative. -/
def slabHorizontal (M : SlabMatrix) : SlabMatrix := fun i j => if j = 2 then 0 else M i j
def slabVertical (M : SlabMatrix) : SlabMatrix := fun i j => if j = 2 then M i j else 0

noncomputable def unitStrainArg (H : ℝ) (G : SlabGradient) : SlabGradient :=
  fun x z i j => slabHorizontal (G x z) i j + H⁻¹ * slabVertical (G x z) i j

noncomputable def unitCross (T : ElasticTensor3D) (G : SlabGradient) : ℝ :=
  ∫ x : R2, ∫ z in Ioo (0 : ℝ) 1, T.bilinear (slabHorizontal (G x z)) (slabVertical (G x z))

/-- Change of variables in the full integral, prior to expansion. -/
noncomputable def BondedSlabField.toUnit {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T H u) (hH : 0 < H) : BondedSlabField T 1 u :=
  F.rescale zero_lt_one zero_lt_one hH (mul_one _) (by simp)

noncomputable def BondedSlabField.fromUnit {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T 1 u) (hH : 0 < H) : BondedSlabField T H u :=
  F.rescale hH zero_lt_one (inv_pos.mpr hH) (inv_mul_cancel₀ hH.ne') (by simp)

lemma BondedSlabField.toUnit_fromUnit {T : ElasticTensor3D} {H : ℝ} {u : R2 → ℝ}
    (F : BondedSlabField T 1 u) (hH : 0 < H) : ((F.fromUnit hH).toUnit hH).G = F.G := by
  funext x z i j
  by_cases hj : j = 2 <;>
    simp [fromUnit, toUnit, rescale, slabFactor, hj, inv_mul_cancel_left₀ hH.ne',
      mul_inv_cancel_left₀ hH.ne']

theorem slab3DEnergy_unit_pullback (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H)
    {u : R2 → ℝ} (F : BondedSlabField T H u) :
    slab3DEnergy T H F.G = H * slab3DEnergy T 1 (unitStrainArg H (F.toUnit hH).G) := by
  have hG : unitStrainArg H (F.toUnit hH).G = fun x z => F.G x (H * z) := by
    funext x z i j
    by_cases hj : j = 2 <;>
      simp [unitStrainArg, slabHorizontal, slabVertical, BondedSlabField.toUnit,
        BondedSlabField.rescale, slabFactor, hj, inv_mul_cancel_left₀ hH.ne']
  rw [hG]
  unfold slab3DEnergy
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hH.le, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (fun z => T.density (F.G x z)) hH.ne',
      mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hH.ne']

lemma unitStrain_integrable (T : ElasticTensor3D) {G : SlabGradient} (hG : SlabMoments 1 G)
    (H : ℝ) : SlabL1 1 (fun x z => T.density (unitStrainArg H G x z)) := by
  let L : SlabMatrix → SlabMatrix :=
    fun M i j => slabHorizontal M i j + H⁻¹ * slabVertical M i j
  have hc : Continuous L := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases hj : j = 2 <;> simp [L, slabHorizontal, slabVertical, hj] <;> fun_prop
  refine hG (fun M => T.density (L M)) ((show Continuous T.density by
    unfold ElasticTensor3D.density; fun_prop).comp hc) ?_
  intro c M
  rw [← T.density_smul]
  congr 1
  funext i j
  by_cases hj : j = 2 <;> simp [L, slabHorizontal, slabVertical, hj] <;> ring

/-- The three coefficients of the energy on the unit slab. All integrability
conditions follow from square-integrability, including the mixed term. -/
theorem unitStrain_expand (T : ElasticTensor3D) {H : ℝ} (hH : 0 < H)
    {G : SlabGradient} (hG : SlabMoments 1 G) :
    H * slab3DEnergy T 1 (unitStrainArg H G) =
      H * slab3DEnergy T 1 (fun x z => slabHorizontal (G x z)) + unitCross T G +
      H⁻¹ * slab3DEnergy T 1 (fun x z => slabVertical (G x z)) := by
  have hc : Continuous T.density := by unfold ElasticTensor3D.density; fun_prop
  have ch : Continuous slabHorizontal := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases hj : j = 2 <;> simp [slabHorizontal, hj] <;> fun_prop
  have cv : Continuous slabVertical := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    by_cases hj : j = 2 <;> simp [slabVertical, hj] <;> fun_prop
  have hh : SlabL1 1 (fun x z => T.density (slabHorizontal (G x z))) := by
    refine hG (fun M => T.density (slabHorizontal M)) (hc.comp ch) ?_
    intro c M
    rw [← T.density_smul]
    congr 1
    funext i j
    by_cases hj : j = 2 <;> simp [slabHorizontal, hj]
  have hv : SlabL1 1 (fun x z => T.density (slabVertical (G x z))) := by
    refine hG (fun M => T.density (slabVertical M)) (hc.comp cv) ?_
    intro c M
    rw [← T.density_smul]
    congr 1
    funext i j
    by_cases hj : j = 2 <;> simp [slabVertical, hj]
  have he : ∀ M : SlabMatrix, T.bilinear (slabHorizontal M) (slabVertical M) =
      T.density M - T.density (slabHorizontal M) - T.density (slabVertical M) := by
    intro M
    have hx := T.density_add_smul 1 (slabHorizontal M) (slabVertical M)
    have hm : (fun i j => slabHorizontal M i j + 1 * slabVertical M i j) = M := by
      funext i j; by_cases hj : j = 2 <;> simp [slabHorizontal, slabVertical, hj]
    rw [hm] at hx
    linarith
  have hb : SlabL1 1 (fun x z => T.bilinear (slabHorizontal (G x z)) (slabVertical (G x z))) := by
    simp_rw [he]
    refine hG (fun M => T.density M - T.density (slabHorizontal M) - T.density (slabVertical M))
      ((hc.sub (hc.comp ch)).sub (hc.comp cv)) ?_
    intro c M
    have eh : slabHorizontal (fun i j => c * M i j) = fun i j => c * slabHorizontal M i j := by
      funext i j; by_cases hj : j = 2 <;> simp [slabHorizontal, hj]
    have ev : slabVertical (fun i j => c * M i j) = fun i j => c * slabVertical M i j := by
      funext i j; by_cases hj : j = 2 <;> simp [slabVertical, hj]
    rw [eh, ev, T.density_smul, T.density_smul, T.density_smul]
    ring
  let A := fun x z => T.density (slabHorizontal (G x z))
  let B := fun x z => T.bilinear (slabHorizontal (G x z)) (slabVertical (G x z))
  let C := fun x z => T.density (slabVertical (G x z))
  let J := fun (f : R2 → ℝ → ℝ) x => ∫ z in Ioo (0 : ℝ) 1, f x z
  have hi : (fun x => ∫ z in Ioo (0 : ℝ) 1, T.density (unitStrainArg H G x z)) =
      fun x => J A x + H⁻¹ * J B x + H⁻¹ ^ 2 * J C x := by
    funext x
    have ihb : IntegrableOn (fun z => A x z + H⁻¹ * B x z) (Ioo (0 : ℝ) 1) volume :=
      (hh.inner x).add ((hb.inner x).const_mul _)
    unfold unitStrainArg
    simp_rw [T.density_add_smul]
    rw [integral_add ihb ((hv.inner x).const_mul (H⁻¹ ^ 2)),
      integral_add (hh.inner x) ((hb.inner x).const_mul H⁻¹), integral_const_mul, integral_const_mul]
  have ihb : Integrable (fun x => J A x + H⁻¹ * J B x) volume :=
    hh.outer.add (hb.outer.const_mul _)
  unfold slab3DEnergy unitCross
  rw [hi, integral_add ihb (hv.outer.const_mul (H⁻¹ ^ 2)),
    integral_add hh.outer (hb.outer.const_mul H⁻¹), integral_const_mul, integral_const_mul]
  field_simp [hH.ne']

/-- Standard geometric Korn and Poincaré estimate in a unit-slab
Hilbert realization. No elastic coefficients occur in this input. -/
structure UnitSlabKornInput {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (V₀ : Submodule ℝ V) (H₀ : ℝ) where
  grad : V → SlabGradient
  moments : ∀ v, SlabMoments 1 (grad v)
  c_korn : ℝ
  hc_korn_pos : 0 < c_korn
  sym_inner_int : ∀ (H' : ℝ), 0 < H' → ∀ v ∈ V₀, ∀ x : R2,
    Integrable (fun ζ : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
      ((unitStrainArg H' (grad v) x ζ i j + (unitStrainArg H' (grad v) x ζ j i)) / 2) ^ 2)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
  sym_outer_int : ∀ (H' : ℝ), 0 < H' → ∀ v ∈ V₀,
    Integrable (fun x : R2 => ∫ ζ in Set.Ioo (0 : ℝ) 1, ∑ i : Fin 3, ∑ j : Fin 3,
      ((unitStrainArg H' (grad v) x ζ i j + (unitStrainArg H' (grad v) x ζ j i)) / 2) ^ 2)
      volume
  korn_bound : ∀ᶠ H' in 𝓝 H₀, ∀ v ∈ V₀,
    c_korn * ‖v‖ ^ 2 ≤ (H' / 2) * ∫ x : R2, ∫ ζ in Set.Ioo (0 : ℝ) 1,
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((unitStrainArg H' (grad v) x ζ i j + (unitStrainArg H' (grad v) x ζ j i)) / 2) ^ 2

/-- Equality of representatives, up to iterated null sets on the unit slab. -/
def SameUnitGradient (G D : SlabGradient) : Prop :=
  ∀ᵐ x : R2 ∂volume, ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1), G x z = D x z

/-- The usual trace-space identification at thickness **one**. No
energy, change of thickness, minimizing value or elastic estimate
appears here. Representatives can differ on exceptional sets. -/
structure UnitSlabTrace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {V₀ : Submodule ℝ V} {H₀ : ℝ}
    (Korn : UnitSlabKornInput V₀ H₀) (w₀ : V) (u : R2 → ℝ) : Prop where
  lift : ∀ (T : ElasticTensor3D) v, v ∈ V₀ → ∃ F : BondedSlabField T 1 u,
    SameUnitGradient F.G (Korn.grad (w₀ + v))
  represent : ∀ (T : ElasticTensor3D) (F : BondedSlabField T 1 u),
    ∃ v ∈ V₀, SameUnitGradient F.G (Korn.grad (w₀ + v))

/-- Representation of the three continuous quadratic forms by the separate
horizontal, mixed and vertical integrals, all at thickness one. -/
structure UnitSlabForms (T : ElasticTensor3D) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {V₀ : Submodule ℝ V} {H₀ : ℝ}
    (Korn : UnitSlabKornInput V₀ H₀) (A B C : V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  hh : ∀ v, A v v = slab3DEnergy T 1 (fun x z => slabHorizontal (Korn.grad v x z))
  hv : ∀ v, B v v = unitCross T (Korn.grad v)
  vv : ∀ v, C v v = slab3DEnergy T 1 (fun x z => slabVertical (Korn.grad v x z))

section SlabRealization
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {V₀ : Submodule ℝ V} {H₀ H : ℝ} {w₀ : V} {u : R2 → ℝ}
  {T : ElasticTensor3D} {Korn : UnitSlabKornInput V₀ H₀}
  {A B C : V →L[ℝ] V →L[ℝ] ℝ}

theorem UnitSlabTrace.admissible (R : UnitSlabTrace Korn w₀ u) (T : ElasticTensor3D)
    (hH : 0 < H) : Nonempty (BondedSlabField T H u) := by
  obtain ⟨F, _⟩ := R.lift T 0 V₀.zero_mem
  exact ⟨F.fromUnit hH⟩

lemma UnitSlabForms.expand (Q : UnitSlabForms T Korn A B C) (hH : 0 < H) (v : V) :
    H * slab3DEnergy T 1 (unitStrainArg H (Korn.grad v)) =
    H * A v v + 1 * B v v + H⁻¹ * C v v := by
  rw [unitStrain_expand T hH (Korn.moments v), Q.hh, Q.hv, Q.vv, one_mul]

theorem slab3DEnergy_unit_pullback_double (Q : UnitSlabForms T Korn A B C)
    (hH : 0 < H) (F : BondedSlabField T H u) {v : V}
    (he : SameUnitGradient (F.toUnit hH).G (Korn.grad v)) :
    slab3DEnergy T H F.G = H * A v v + 1 * B v v + H⁻¹ * C v v := by
  rw [slab3DEnergy_unit_pullback T hH F, ← Q.expand hH v]
  congr 1
  unfold slab3DEnergy
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with z hz
  change T.density (unitStrainArg H (F.toUnit hH).G x z) =
    T.density (unitStrainArg H (Korn.grad v) x z)
  change (F.toUnit hH).G x z = Korn.grad v x z at hz
  apply congrArg T.density
  funext i j
  simp only [unitStrainArg, hz]

/-- Both inclusions in the attainable energy sets are proved by vertical
rescaling. In particular no identification of infima is assumed. -/
theorem U_slab_3D_eq_unit_inf (R : UnitSlabTrace Korn w₀ u)
    (Q : UnitSlabForms T Korn A B C) (hH : 0 < H) :
    U_slab_3D T H u = sInf {y : ℝ | ∃ v ∈ V₀, y =
      H * A (w₀ + v) (w₀ + v) + 1 * B (w₀ + v) (w₀ + v) + H⁻¹ * C (w₀ + v) (w₀ + v)} := by
  unfold U_slab_3D
  congr 1
  ext y
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨v, hv, he⟩ := R.represent T (F.toUnit hH)
    exact ⟨v, hv, slab3DEnergy_unit_pullback_double Q hH F he⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨F, he⟩ := R.lift T v hv
    refine ⟨F.fromUnit hH, (slab3DEnergy_unit_pullback_double Q hH _ ?_).symm⟩
    rwa [BondedSlabField.toUnit_fromUnit]

end SlabRealization

/-- Coercivity of the physical quadratic form from the tensor lower bound
and the geometric Korn estimate. -/
theorem slab_coercivity_of_pos_def (T : ElasticTensor3D) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {V₀ : Submodule ℝ V} {H₀ : ℝ} (hH₀ : 0 < H₀)
    (Korn : UnitSlabKornInput V₀ H₀)
    {B_hh B_hv B_vv : V →L[ℝ] V →L[ℝ] ℝ}
    (Q : UnitSlabForms T Korn B_hh B_hv B_vv) :
    ∃ α > 0, ∀ᶠ H' in 𝓝 H₀, ∀ v ∈ V₀,
      α * ‖v‖ ^ 2 ≤ H' * B_hh v v + 1 * B_hv v v + H'⁻¹ * B_vv v v := by
  obtain ⟨α₀, hα₀, hpd⟩ := T.pos_def
  refine ⟨α₀ * Korn.c_korn, mul_pos hα₀ Korn.hc_korn_pos, ?_⟩
  filter_upwards [Ioi_mem_nhds hH₀, Korn.korn_bound] with H' hH' hkorn v hv
  rw [← Q.expand hH' v]
  have hd := unitStrain_integrable T (Korn.moments v) H'
  have hinner_le : ∀ x : R2,
      (α₀ / 2) * (∫ ζ in Set.Ioo (0 : ℝ) 1, ∑ i : Fin 3, ∑ j : Fin 3,
        ((unitStrainArg H' (Korn.grad v) x ζ i j +
          (unitStrainArg H' (Korn.grad v) x ζ j i)) / 2) ^ 2) ≤
      ∫ ζ in Set.Ioo (0 : ℝ) 1,
        T.density (unitStrainArg H' (Korn.grad v) x ζ) := fun x => by
    rw [← integral_const_mul]
    refine integral_mono ((Korn.sym_inner_int H' hH' v hv x).const_mul (α₀ / 2)) (hd.inner x) fun ζ => ?_
    have h1 := hpd (unitStrainArg H' (Korn.grad v) x ζ)
    unfold ElasticTensor3D.density; linarith
  have houter_le : (α₀ / 2) * (∫ x : R2, ∫ ζ in Set.Ioo (0 : ℝ) 1, ∑ i : Fin 3, ∑ j : Fin 3,
        ((unitStrainArg H' (Korn.grad v) x ζ i j +
          (unitStrainArg H' (Korn.grad v) x ζ j i)) / 2) ^ 2) ≤
      ∫ x : R2, ∫ ζ in Set.Ioo (0 : ℝ) 1,
        T.density (unitStrainArg H' (Korn.grad v) x ζ) := by
    rw [← integral_const_mul]
    exact integral_mono ((Korn.sym_outer_int H' hH' v hv).const_mul (α₀ / 2)) hd.outer hinner_le
  have h1 := mul_le_mul_of_nonneg_left (hkorn v hv) hα₀.le
  have h2 := mul_le_mul_of_nonneg_left houter_le hH'.le
  unfold slab3DEnergy
  linarith


/-- **Continuity of $H' \mapsto \partial_H U_{\mathrm{el}}^{(H')}$ for isotropic layers via DCT!**
Uses the EXACT same $H/2$ dominating bound as `hasDerivAt_U_el_layer_of_bound`! -/
theorem continuousAt_dU_dH_of_bound {E_star H C : ℝ} {Φ : ℝ → ℝ} {u_hat : R2 → ℂ}
    (hH : 0 < H) (hC : 0 ≤ C)
    (hΦ_nn : ∀ ξ > 0, 0 ≤ Φ ξ)
    (hΦ_anti : AntitoneOn Φ (Set.Ioi 0))
    (hΦ'_cont : ContinuousOn (deriv Φ) (Set.Ioi 0))
    (hΦ_bound : ∀ ξ > 0, |ξ * deriv Φ ξ| ≤ C * Φ ξ)
    (hu_meas : AEStronglyMeasurable (fun q : R2 => ‖u_hat q‖ ^ 2) volume)
    (hint_half : Integrable (fun q : R2 =>
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) volume) :
    ContinuousAt (fun H' : ℝ => (E_star / 4) * ∫ q : R2,
      (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2) H := by
  apply ContinuousAt.mul continuousAt_const
  let F : ℝ → R2 → ℝ := fun H' q =>
    (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * deriv Φ (‖q‖ * H') * ‖u_hat q‖ ^ 2
  let bound : R2 → ℝ := fun q =>
    (2 * C / H) * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2)
  have hΦ'_meas : Measurable (deriv Φ) := measurable_deriv Φ
  have hF_meas : ∀ᶠ H' in 𝓝 H, AEStronglyMeasurable (F H') volume := by
    refine Eventually.of_forall fun H' => ?_
    exact (((measurable_const.mul (continuous_norm.measurable.pow_const 2)).mul
      (hΦ'_meas.comp (continuous_norm.measurable.mul measurable_const))).aestronglyMeasurable).mul hu_meas
  have hF_bound : ∀ᶠ H' in 𝓝 H, ∀ᵐ q : R2 ∂volume, ‖F H' q‖ ≤ bound q := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hH) (lt_add_of_pos_right H hH)] with H' hH'
    have hH'_half : H / 2 < H' := hH'.1
    have hH'_pos : 0 < H' := lt_trans (half_pos hH) hH'_half
    have hnz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hnz] with q hq
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hξ : 0 < ‖q‖ * H' := mul_pos hq_pos hH'_pos
    have hξ_half : 0 < ‖q‖ * (H / 2) := mul_pos hq_pos (half_pos hH)
    have hanti : Φ (‖q‖ * H') ≤ Φ (‖q‖ * (H / 2)) :=
      hΦ_anti hξ_half hξ (mul_le_mul_of_nonneg_left hH'_half.le hq_pos.le)
    have hbd := hΦ_bound (‖q‖ * H') hξ
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi) ^ 2),
      abs_of_nonneg (sq_nonneg ‖q‖), abs_of_nonneg (sq_nonneg ‖u_hat q‖)]
    have h1 : ‖q‖ * |deriv Φ (‖q‖ * H')| ≤ (C / H') * Φ (‖q‖ * H') := by
      have hmul : H' * (‖q‖ * |deriv Φ (‖q‖ * H')|) = |(‖q‖ * H') * deriv Φ (‖q‖ * H')| := by
        rw [abs_mul, abs_of_pos hξ]; ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hH'_pos]
      linarith
    have h2 : C / H' ≤ 2 * C / H := by
      rw [div_le_div_iff₀ hH'_pos hH]; nlinarith
    have h3 : (C / H') * Φ (‖q‖ * H') ≤ (2 * C / H) * Φ (‖q‖ * (H / 2)) :=
      (mul_le_mul_of_nonneg_right h2 (hΦ_nn _ hξ)).trans
        (mul_le_mul_of_nonneg_left hanti (by positivity))
    have h4 : (1 / (2 * Real.pi) ^ 2) * ‖q‖ ^ 2 * |deriv Φ (‖q‖ * H')| * ‖u_hat q‖ ^ 2 =
        ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2) * (‖q‖ * |deriv Φ (‖q‖ * H')|) := by ring
    have h5 : (2 * C / H) * ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * Φ (‖q‖ * (H / 2)) * ‖u_hat q‖ ^ 2) =
        ((1 / (2 * Real.pi) ^ 2) * ‖q‖ * ‖u_hat q‖ ^ 2) * ((2 * C / H) * Φ (‖q‖ * (H / 2))) := by ring
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
  have hF_cont : ∀ᵐ q : R2 ∂volume, ContinuousAt (fun H' => F H' q) H := by
    have hnz : ∀ᵐ q : R2 ∂volume, q ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hnz] with q hq
    have hξ : 0 < ‖q‖ * H := mul_pos (norm_pos_iff.mpr hq) hH
    have hc1 : ContinuousAt (deriv Φ) (‖q‖ * H) :=
      hΦ'_cont.continuousAt (Ioi_mem_nhds hξ)
    have hc2 : ContinuousAt (fun H' => deriv Φ (‖q‖ * H')) H :=
      hc1.comp (continuousAt_const.mul continuousAt_id)
    exact ((continuousAt_const.mul hc2).mul continuousAt_const)
  exact MeasureTheory.continuousAt_of_dominated hF_meas hF_bound (hint_half.const_mul (2 * C / H)) hF_cont

end AdhesionContactLaw
