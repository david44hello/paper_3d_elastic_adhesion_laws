-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.PlaneChords

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Chords

private theorem integrate {l r : ℝ} (hlr : l < r) (f F : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ x ∈ Ioo l r, 0 ≤ f x) (hd : ∀ x : ℝ, HasDerivAt F (f x) x) :
    (∫⁻ x in Ioo l r, ENNReal.ofReal (f x)) = ENNReal.ofReal (F r - F l) := by
  have hi : IntegrableOn f (Ioo l r) := (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioo).mono hn),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hf.intervalIntegrable _ _)]

theorem first_moment {s L : ℝ} (hs : s < L) (R : ℝ) :
    (∫⁻ r in Ioo 0 (L-s), ENNReal.ofReal ((2*s+r)^2/(4*R^2))) =
      ENNReal.ofReal (((s+L)^3-8*s^3)/(12*R^2)) := by
  rw [integrate (sub_pos.mpr hs) _ (fun r => (2*s+r)^3/(12*R^2)) (by fun_prop)
    (fun _ _ => by positivity) (fun x => by
      convert ((((hasDerivAt_id' x).const_add (2*s)).pow 3).div_const (12*R^2)) using 1
      ring)]
  congr 1
  ring

theorem second_moment {L : ℝ} (hL : 0 < L) (R : ℝ) :
    (∫⁻ s in Ioo (-L) L, ENNReal.ofReal (((s+L)^3-8*s^3)/(12*R^2))) =
      ENNReal.ofReal (L^4/(3*R^2)) := by
  have hn (s : ℝ) (hs : s ∈ Ioo (-L) L) : 0 ≤ ((s+L)^3-8*s^3)/(12*R^2) := by
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    rw [show 8*s^3=(2*s)^3 by ring]
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone (by linarith [hs.2])
  rw [integrate (by linarith : -L < L) _ (fun s => ((s+L)^4/4-2*s^4)/(12*R^2))
    (by fun_prop) hn (fun x => by
      convert (((((hasDerivAt_id' x).add_const L).pow 4).div_const 4).sub
        ((hasDerivAt_pow 4 x).const_mul 2)).div_const (12*R^2) using 1
      ring)]
  congr 1
  ring

theorem third_moment {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (∫⁻ y in Ioo (-a) a, ENNReal.ofReal ((a^2-y^2)^2/(3*R^2))) =
      ENNReal.ofReal (16*a^5/(45*R^2)) := by
  rw [integrate (by linarith : -a < a) _
    (fun y => (a^4*y-2*a^2*y^3/3+y^5/5)/(3*R^2)) (by fun_prop)
    (fun _ _ => by positivity) (fun x => by
      convert (((((hasDerivAt_id' x).const_mul (a^4)).sub
        (((hasDerivAt_pow 3 x).const_mul (2*a^2)).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).div_const (3*R^2)) using 1
      ring)]
  congr 1
  ring

end AdhesionContactLaw.Chords
