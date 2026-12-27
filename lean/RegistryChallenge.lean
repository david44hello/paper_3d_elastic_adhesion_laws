-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified since the earlier Apache-licensed version listed in NOTICE.
module

public import AdhesionContactLaw.Defs.Ellipse
public import AdhesionContactLaw.Defs.Annulus
public import AdhesionContactLaw.Defs.EllipseLoad
public import AdhesionContactLaw.Defs.PlanarTrace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper

/-- Theorem 2(c), radial variational model. A quantitative comparison
under area-preserving transport holds for every positive shift. At every
hole ratio the stiffness is differentiable and the derivative of the
area-normalized stiffness is positive. The inner rate is strictly positive
and smaller than the outer rate. The force lies strictly between the two
area bounds. Thin-ring asymptotics are derived from the energy infimum.
The additional field and rim-opening implication uses the named planar
capacity, Coulomb duality, potential trace and shape derivative inputs. -/
theorem thm_2c_variational_annulus {E_star : ℝ} (hE : 0 < E_star) :
    (∀ b a : ℝ, 0 < b → b < a → 0 < K_ringInvENN b a ∧ K_ringInvENN b a < ⊤) ∧
    (∀ b a lam : ℝ, 0 < b → b < a → 0 < lam →
      let c := (ellipticK (b ^ 2 / a ^ 2) - ellipticE (b ^ 2 / a ^ 2)) /
        (Real.pi ^ 2 * (a ^ 2 + lam) * Real.sqrt (a ^ 2 + lam))
      K_ringInvENN (Real.sqrt (b ^ 2 + lam)) (Real.sqrt (a ^ 2 + lam)) +
        ENNReal.ofReal (lam * c) ≤ K_ringInvENN b a) ∧
    StrictMonoOn (K_tilde_ring E_star) (Set.Ioo 0 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] ρ,
      c ≤ (K_tilde_ring E_star r - K_tilde_ring E_star ρ) / (r - ρ)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      DifferentiableAt ℝ (fun r => K_ring E_star r 1) ρ ∧
      DifferentiableAt ℝ (K_tilde_ring E_star) ρ ∧ 0 < deriv (K_tilde_ring E_star) ρ) ∧
    (∀ b a : ℝ, 0 < b → b < a →
      let ρ := b / a
      let κ := fun r : ℝ => K_ring E_star r 1
      let Gout := (κ ρ - ρ * deriv κ ρ) / (4 * Real.pi * a)
      let Gin := -deriv κ ρ / (4 * Real.pi * b)
      HasDerivAt (fun t => K_ring E_star b t) (4 * Real.pi * a * Gout) a ∧
      HasDerivAt (fun t => K_ring E_star t a) (-(4 * Real.pi * b * Gin)) b ∧
      0 < Gin ∧ Gin < Gout ∧
      ∀ w : ℝ, 0 < w →
        let d := Real.sqrt (w / Gout)
        let F := K_ring E_star b a * d
        max (d ^ 2 * Gout) (d ^ 2 * Gin) = w ∧
        F_EB w (K_ring E_star b a) (Real.pi * (a ^ 2 - b ^ 2)) < F ∧
        F < Real.sqrt (4 * w * K_ring E_star b a * (Real.pi * a^2)) ∧
        F = Real.sqrt (4 * w * K_ring E_star b a *
          (Real.pi * a ^ 2 - Real.pi * b ^ 2 * (Gin / Gout)))) ∧
    (∀ b a : ℝ, 0 < b → b < a →
      volume.real (openRing b a) = Real.pi*(a^2-b^2) ∧
      (1/2) * ((∫ θ in (0:ℝ)..2*Real.pi,
          a * max (inner ℝ (rimPoint a θ) (rimPoint 1 θ)) 0) +
        (∫ θ in (0:ℝ)..2*Real.pi, b * max (inner ℝ (rimPoint b θ) (-rimPoint 1 θ)) 0)) =
          Real.pi*a^2) ∧
    (∀ r R : ℝ, 0 < r → r < R →
      (1/(2*Real.pi^2)) * (∫ θ in (0:ℝ)..(2*Real.pi),
        (√(r^2+R^2-2*r*R*cos θ))⁻¹) = G_axi r R) ∧
    (∀ b a : ℝ, 0 < b → b < a →
      (∀ x y : ℝ, 0 < x → x < y → PlanarCapacityInput x y) →
      CoulombDualEstimate → PlanarTraceInput (planarRing b a) → PlanarShapeInput b a →
      let K := K_ring E_star b a
      planarInf (planarRing b a) = ENNReal.ofReal Real.pi * K_ringInvENN b a ∧
      K_varENN E_star (openRing b a) = ENNReal.ofReal K ∧
      ∃ (μ : Measure R2) (Ko Ki : ℝ), IsProbabilityMeasure μ ∧ μ (planarRing b a)ᶜ = 0 ∧
        planarEnergy μ = planarInf (planarRing b a) ∧
        ∀ d : ℝ, let u := fun x => -d * normalizedPotential μ x
                 FiniteField u ∧ (∀ᵐ x ∂volume.restrict (openRing b a), u x = -d) ∧
                 IsLeast (traceValues E_star (openRing b a) 0 (-d)) (K/2*d^2) ∧
                 (∀ f : R2 → ℝ, FiniteField f → B_el E_star u f = -(d*K) * ∫ x, f x ∂μ) ∧
                 (∀ θ, Tendsto (openingQuotient u a 1 θ)
                   (𝓝[>] 0) (𝓝 (4*(d*Ko)/(E_star*√(2*Real.pi))))) ∧
                 (∀ θ, Tendsto (openingQuotient u b (-1) θ)
                   (𝓝[>] 0) (𝓝 (4*(d*Ki)/(E_star*√(2*Real.pi))))) ∧
                 (d*Ko)^2/(2*E_star) = d^2 * outerRate E_star b a ∧
                 (d*Ki)^2/(2*E_star) = d^2 * innerRate E_star b a) ∧
    Tendsto (K_tilde_ring E_star) (𝓝[<] (1:ℝ)) atTop ∧
    (∀ a w : ℝ, 0 < a → 0 < w →
      let K := fun t => K_ring E_star (a-t) a
      let G := fun t => outerRate E_star (a-t) a
      let F := fun t => ringForce E_star w (a-t) a
      let B := fun t => F_EB w (K t) (Real.pi*(a^2-(a-t)^2))
      Tendsto (fun t => K t / (Real.pi^2*E_star*a/Real.log (32*a/t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => G t / (K t^2/(4*Real.pi^3*E_star*a^2*t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (F t / B t) / √((1/2:ℝ)*Real.log (32*a/t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => F t / B t) (𝓝[>] 0) atTop ∧
      Tendsto (fun t => F t / √t) (𝓝[>] 0) (𝓝 (√(4*Real.pi^3*E_star*w*a^2))) ∧
      Tendsto F (𝓝[>] 0) (𝓝 0)) := by sorry

/-- Theorem 3(b) for the two-mode Galin pressure family and the reduced
fixed-displacement energy. The maximum of the complementary energy is
computed from the physical-space work and the Fourier integral. The
ceiling is attained as a function of aspect ratio and is strictly below the
geometric-mean sphere value for unequal radii. The formulas include spheres.
The two model cases use, respectively, local minimization over scale and
the critical intensity sqrt(2 E* w) on both axes. Given the general
Riesz representation, the unrestricted minimum equals the Galin maximum,
and a maximizing pressure gives the elastic reaction and normal limits. -/
theorem thm_3b_galin_ceiling {E_star w r1 r2 : ℝ}
    (hE : 0 < E_star) (hw : 0 < w) (hr2 : 0 < r2) (hr : r2 ≤ r1) :
    (∀ a g c d : ℝ, 0 < a → 0 < g → g ≤ 1 →
      let p := galinPressure a (g * a) c d
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      (∫ x : R2, p x) = 0 ∧
      (∫ x : R2, p x * (0 - ellipsoidProfile r1 r2 x)) =
        -(4 * Real.pi * a ^ 2 / 15) * (c * k1 + d * k2) ∧
      (1 / E_star) * ∫ k : R2, (1 / (2 * Real.pi) ^ 2) *
          (‖fourierTransform2D p k‖ ^ 2 / ‖k‖) =
        (Real.pi / (10 * E_star * a)) *
          (M0_closed m * c ^ 2 + 2 * M1_closed m * c * d + M2_closed m * d ^ 2)) ∧
    (∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 →
      let m := 1 - g ^ 2
      let k1 := (1 / 2) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let k2 := (1 / 2) * (r1⁻¹ - g ^ 2 * r2⁻¹)
      let K := Real.pi * E_star * a / ellipticK m
      let A := Real.pi * g * a ^ 2
      let d0 := (a ^ 2 / 6) * (r1⁻¹ + g ^ 2 * r2⁻¹)
      let U := sSup (galinValues E_star r1 r2 a g)
      IsGreatest (galinValues E_star r1 r2 a g) U ∧
      U = (8 * Real.pi * E_star * a ^ 5 / 45) * ellipQuadForm m k1 k2 ∧
      0 < U ∧ B_alpha w 2 K A d0 U = B2_ellipsoid w r1 r2 g ∧
      ∀ d : ℝ, let F := K * (d0 - d)
               let P := ellipsePotential E_star w r1 r2 a g d
               HasDerivAt P (5 * U + 2 * F * d0 + F ^ 2 / (2 * K) - 2 * w * A) 1 ∧
               (deriv P 1 ≤ 0 → F ≤ B2_ellipsoid w r1 r2 g ∧
                 (F = B2_ellipsoid w r1 r2 g ↔ F = S_alpha 2 K U ∧ deriv P 1 = 0))) ∧
    (∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 → ∀ d : ℝ,
      let K := Real.pi * E_star * a / ellipticK (1-g^2)
      let d0 := (a^2/6) * (r1⁻¹ + g^2*r2⁻¹)
      let F := K*(d0-d)
      let P := ellipsePotential E_star w r1 r2 a g d
      (IsLocalMin P 1 → deriv P 1 = 0 ∧ F ≤ B2_ellipsoid w r1 r2 g) ∧
      (∀ c : ℝ × ℝ, galinValue E_star r1 r2 a g c = sSup (galinValues E_star r1 r2 a g) →
        deriv P 1 = g*a^2 * ((∫ θ in (0 : ℝ)..2*Real.pi,
          edgeRate E_star a g F c θ) - 2*Real.pi*w) ∧
        (edgeIntensity a g F c 0 = √(2*E_star*w) →
         edgeIntensity a g F c 1 = √(2*E_star*w) →
          (∀ θ : ℝ, edgeRate E_star a g F c θ ≤ w) ∧
          deriv P 1 ≤ 0 ∧ F ≤ B2_ellipsoid w r1 r2 g ∧
          (g < 1 → deriv P 1 < 0 ∧ F < B2_ellipsoid w r1 r2 g)))) ∧
    (∀ j n : ℕ, ContDiffOn ℝ n (M_int j) (Iio 1)) ∧
    (∀ m : ℝ, 0 ≤ m → m < 1 → M_int 0 m = M0_closed m ∧
      M_int 1 m = M1_closed m ∧ M_int 2 m = M2_closed m) ∧
    M0_closed 0 = 2*Real.pi ∧ M1_closed 0 = 0 ∧ M2_closed 0 = Real.pi ∧
    (RieszHalfSpace → ∀ a g : ℝ, 0 < a → 0 < g → g ≤ 1 →
      let Ω := closedEllipse a (g*a)
      let h := ellipsoidProfile r1 r2
      let K := Real.pi*E_star*a/ellipticK (1-g^2)
      let d₀ := a^2/6*(r1⁻¹+g^2*r2⁻¹)
      let U := sSup (galinValues E_star r1 r2 a g)
      let σ := Galin.unitPressure E_star a g
      (∫ x, σ x) = K ∧ (∫ x, σ x*h x) / K = d₀ ∧
      volume.real Ω = Real.pi*g*a^2 ∧ K_varENN E_star Ω = ENNReal.ofReal K ∧
      unrestrictedEnergy E_star Ω h = ENNReal.ofReal U ∧
      ∀ d : ℝ, let F := K*(d₀-d)
               let P := fun t => patchPotential E_star w (closedEllipse (t*a) (g*(t*a))) h d
               IsLeast (traceValues E_star Ω h d) (U+K/2*(d-d₀)^2) ∧
               HasDerivAt (patchPotential E_star w Ω h) (-F) d ∧
               (∀ t : ℝ, 0 < t → P t = ellipsePotential E_star w r1 r2 a g d t) ∧
               (deriv P 1 ≤ 0 → F ≤ B2_ellipsoid w r1 r2 g) ∧
               ∀ c : ℝ × ℝ, galinValue E_star r1 r2 a g c = U →
                 let p := Galin.load a (g*a) (-F/(2*Real.pi)) c.1 c.2
                 (∫ x, p x) = -F ∧
                 (∀ θ, Tendsto (fun t => -√(2*Real.pi*t)*p (Galin.inwardPoint a g θ t))
                   (𝓝[>] (0:ℝ)) (𝓝 (edgeIntensity a g F c (cos θ^2)))) ∧
                 ∃ u : R2 → ℝ, FiniteField u ∧ (∀ᵐ x ∂volume.restrict Ω, u x = d-h x) ∧
                   IsLeast (traceValues E_star Ω h d) (U_el E_star u) ∧
                   ∀ v : R2 → ℝ, FiniteField v → B_el E_star u v = ∫ y, p y * v y) ∧
    (∃ g₀ ∈ Set.Ioc (0 : ℝ) 1,
      IsMaxOn (B2_ellipsoid w r1 r2) (Set.Ioc 0 1) g₀ ∧
      (r2 < r1 → B2_ellipsoid w r1 r2 g₀ <
        (3 / 2) * Real.pi * w * Real.sqrt (r1 * r2))) := by sorry

end AdhesionContactLaw.Paper
