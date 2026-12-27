-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.LayerMultipliers
public import Mathlib.Analysis.Calculus.LHopital
@[expose] public section

open Filter Topology Real
namespace AdhesionContactLaw

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo 0 b, 0 ≤ f' x) : 0 ≤ f b := by
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact hf0
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    have h1 : 0 ≤ (f b - f 0) / (b - 0) := by
      rw [← hce, (hderiv c).deriv]
      exact hnonneg c hc
    have h2 : 0 ≤ f b - f 0 := by
      have hmul := mul_nonneg h1 (sub_nonneg.mpr hb)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    linarith

private lemma hasDerivAt_pow_nat (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hmul := ih.mul (hasDerivAt_id' x)
    have hfn : ((fun t : ℝ => t ^ k) * (fun t : ℝ => t)) = (fun t : ℝ => t ^ (k + 1)) := by
      funext t
      simp only [Pi.mul_apply]
      exact (pow_succ t k).symm
    rw [hfn] at hmul
    have hderiv_eq : ((k : ℝ) * x ^ (k - 1) * x + x ^ k * 1) =
        ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : m + 1 + 1 - 1 = m + 1 := by omega
        have h2 : m + 1 - 1 = m := by omega
        simp only [Nat.succ_eq_add_one, h1, h2, pow_succ]
        push_cast
        ring
    rwa [hderiv_eq] at hmul

private lemma cosh_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.cosh x ≤ 2 := by
  have hexp_neg_ge : 1 / 2 ≤ Real.exp (-x) := by
    have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    linarith
  have hexp_ge : 1 ≤ Real.exp x := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    linarith
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, show x + -x = 0 by ring, Real.exp_zero]
  have hpos_neg : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hexp_neg_le : Real.exp (-x) ≤ 1 := by nlinarith
  have hexp_le : Real.exp x ≤ 2 := by nlinarith
  rw [Real.cosh_eq]
  linarith

private lemma sinh_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.sinh x ≤ 2 * x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => 2 * t - Real.sinh t)
    (f' := fun t => 2 - Real.cosh t) hx0 (by rw [Real.sinh_zero]; norm_num)
    (fun t => by
      have h1 := ((hasDerivAt_id' t).const_mul 2).sub (Real.hasDerivAt_sinh t)
      convert h1 using 1
      ring)
    (fun t ht => by
      have := cosh_le_two ht.1.le (ht.2.le.trans hx1)
      linarith)
  linarith

private lemma cosh_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cosh x ≤ 1 + x ^ 2 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => 1 + t ^ 2 - Real.cosh t)
    (f' := fun t => 2 * t - Real.sinh t) hx0 (by rw [Real.cosh_zero]; norm_num)
    (fun t => by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow_nat 2 t)).sub
        (Real.hasDerivAt_cosh t)
      convert h1 using 1
      norm_num <;> ring)
    (fun t ht => by
      have := sinh_le_two_mul ht.1.le (ht.2.le.trans hx1)
      linarith)
  linarith

private lemma sinh_le_add_cube_div_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.sinh x ≤ x + 1 / 3 * x ^ 3 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t + 1 / 3 * t ^ 3 - Real.sinh t)
    (f' := fun t => 1 + t ^ 2 - Real.cosh t) hx0 (by rw [Real.sinh_zero]; norm_num)
    (fun t => by
      have h1 := ((hasDerivAt_id' t).add ((hasDerivAt_pow_nat 3 t).const_mul (1 / 3))).sub
        (Real.hasDerivAt_sinh t)
      convert h1 using 1
      norm_num <;> ring)
    (fun t ht => by
      have := cosh_le_one_add_sq ht.1.le (ht.2.le.trans hx1)
      linarith)
  linarith

private lemma cosh_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.cosh x ≤ 1 + 1 / 2 * x ^ 2 + 1 / 12 * x ^ 4 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => 1 + 1 / 2 * t ^ 2 + 1 / 12 * t ^ 4 - Real.cosh t)
    (f' := fun t => t + 1 / 3 * t ^ 3 - Real.sinh t) hx0 (by rw [Real.cosh_zero]; norm_num)
    (fun t => by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow_nat 2 t).const_mul (1 / 2))).add
        ((hasDerivAt_pow_nat 4 t).const_mul (1 / 12))).sub (Real.hasDerivAt_cosh t)
      convert h1 using 1
      norm_num <;> ring)
    (fun t ht => by
      have := sinh_le_add_cube_div_three ht.1.le (ht.2.le.trans hx1)
      linarith)
  linarith

private lemma sinh_le_cubic_add_quintic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.sinh x ≤ x + 1 / 6 * x ^ 3 + 1 / 60 * x ^ 5 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => t + 1 / 6 * t ^ 3 + 1 / 60 * t ^ 5 - Real.sinh t)
    (f' := fun t => 1 + 1 / 2 * t ^ 2 + 1 / 12 * t ^ 4 - Real.cosh t) hx0
    (by rw [Real.sinh_zero]; norm_num)
    (fun t => by
      have h1 := (((hasDerivAt_id' t).add ((hasDerivAt_pow_nat 3 t).const_mul (1 / 6))).add
        ((hasDerivAt_pow_nat 5 t).const_mul (1 / 60))).sub (Real.hasDerivAt_sinh t)
      convert h1 using 1
      norm_num <;> ring)
    (fun t ht => by
      have := cosh_le_quartic ht.1.le (ht.2.le.trans hx1)
      linarith)
  linarith

private lemma eventually_Ioo_zero {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x ∧ x < b := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < b := nhdsWithin_le_nhds (Iio_mem_nhds hb)
  exact h1.and h2

private lemma tendsto_sinh_div_self :
    Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have htid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun x : ℝ => 1 + 1 / 6 * x ^ 2 + 1 / 60 * x ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 + 1 / 6 * x ^ 2 + 1 / 60 * x ^ 4) (𝓝[>] (0 : ℝ))
        (𝓝 (1 + 1 / 6 * (0 : ℝ) ^ 2 + 1 / 60 * (0 : ℝ) ^ 4)) :=
      (tendsto_const_nhds.add ((htid.pow 2).const_mul (1 / 6))).add
        ((htid.pow 4).const_mul (1 / 60))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x ⟨hx0, _⟩ => by
      have h1 : x < Real.sinh x := lt_sinh_of_pos hx0
      rw [le_div_iff₀ hx0]
      linarith
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x ⟨hx0, hx1⟩ => by
      have h1 : Real.sinh x ≤ x + 1 / 6 * x ^ 3 + 1 / 60 * x ^ 5 :=
        sinh_le_cubic_add_quintic hx0.le hx1.le
      have hring : (1 + 1 / 6 * x ^ 2 + 1 / 60 * x ^ 4) * x =
          x + 1 / 6 * x ^ 3 + 1 / 60 * x ^ 5 := by ring
      rw [div_le_iff₀ hx0, hring]
      exact h1

private lemma tendsto_sinh_two_mul_div_self :
    Tendsto (fun x : ℝ => Real.sinh (2 * x) / x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have htid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun x : ℝ => 2 + 4 / 3 * x ^ 2 + 8 / 15 * x ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h : Tendsto (fun x : ℝ => 2 + 4 / 3 * x ^ 2 + 8 / 15 * x ^ 4) (𝓝[>] (0 : ℝ))
        (𝓝 (2 + 4 / 3 * (0 : ℝ) ^ 2 + 8 / 15 * (0 : ℝ) ^ 4)) :=
      (tendsto_const_nhds.add ((htid.pow 2).const_mul (4 / 3))).add
        ((htid.pow 4).const_mul (8 / 15))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 4)).mono fun x ⟨hx0, _⟩ => by
      have h1 : 2 * x < Real.sinh (2 * x) := lt_sinh_of_pos (by linarith)
      rw [le_div_iff₀ hx0]
      linarith
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 4)).mono fun x ⟨hx0, hx1⟩ => by
      have h1 : Real.sinh (2 * x) ≤ 2 * x + 1 / 6 * (2 * x) ^ 3 + 1 / 60 * (2 * x) ^ 5 :=
        sinh_le_cubic_add_quintic (by linarith) (by linarith)
      have hring : (2 + 4 / 3 * x ^ 2 + 8 / 15 * x ^ 4) * x =
          2 * x + 1 / 6 * (2 * x) ^ 3 + 1 / 60 * (2 * x) ^ 5 := by ring
      rw [div_le_iff₀ hx0, hring]
      exact h1

private lemma tendsto_sinh_two_mul_sub_div_cube :
    Tendsto (fun x : ℝ => (Real.sinh (2 * x) - 2 * x) / x ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (4 / 3 : ℝ)) := by
  have htid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun x : ℝ => (4 / 3 : ℝ) + 8 / 15 * x ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (4 / 3 : ℝ)) := by
    have h : Tendsto (fun x : ℝ => (4 / 3 : ℝ) + 8 / 15 * x ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 ((4 / 3 : ℝ) + 8 / 15 * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.add ((htid.pow 2).const_mul (8 / 15))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 4)).mono fun x ⟨hx0, _⟩ => by
      have h1 : 2 * x + (2 * x) ^ 3 / 6 ≤ Real.sinh (2 * x) :=
        cubic_le_sinh_of_nonneg (by linarith)
      have hx3 : 0 < x ^ 3 := pow_pos hx0 3
      have hring : (4 / 3 : ℝ) * x ^ 3 = (2 * x) ^ 3 / 6 := by ring
      rw [le_div_iff₀ hx3, hring]
      linarith
  · exact (eventually_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 4)).mono fun x ⟨hx0, hx1⟩ => by
      have h1 : Real.sinh (2 * x) ≤ 2 * x + 1 / 6 * (2 * x) ^ 3 + 1 / 60 * (2 * x) ^ 5 :=
        sinh_le_cubic_add_quintic (by linarith) (by linarith)
      have hx3 : 0 < x ^ 3 := pow_pos hx0 3
      have hring : ((4 / 3 : ℝ) + 8 / 15 * x ^ 2) * x ^ 3 =
          1 / 6 * (2 * x) ^ 3 + 1 / 60 * (2 * x) ^ 5 := by ring
      rw [div_le_iff₀ hx3, hring]
      linarith

theorem frictionless_low_frequency :
    Tendsto (fun x : ℝ => x * Phi_fric x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have heq : (fun x : ℝ => (Real.sinh (2 * x) / x + 2) / (2 * (Real.sinh x / x) ^ 2))
      =ᶠ[𝓝[>] (0 : ℝ)] (fun x : ℝ => x * Phi_fric x) := by
    refine Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x) ?_
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hs : 0 < Real.sinh x := sinh_pos_of_pos hx
    have hs2 : 2 * Real.sinh x ^ 2 ≠ 0 := by positivity
    have hx2 : x ^ 2 ≠ 0 := by positivity
    have hd : 2 * (Real.sinh x / x) ^ 2 ≠ 0 := by positivity
    unfold Phi_fric
    rw [div_eq_iff hd]
    apply mul_right_cancel₀ hx2
    have hL : (Real.sinh (2 * x) / x + 2) * x ^ 2 = (Real.sinh (2 * x) + 2 * x) * x := by
      calc (Real.sinh (2 * x) / x + 2) * x ^ 2
          = (Real.sinh (2 * x) / x * x) * x + 2 * x ^ 2 := by ring
        _ = Real.sinh (2 * x) * x + 2 * x ^ 2 := by rw [div_mul_cancel₀ _ hx_ne]
        _ = (Real.sinh (2 * x) + 2 * x) * x := by ring
    have hR1 : 2 * (Real.sinh x / x) ^ 2 * x ^ 2 = 2 * Real.sinh x ^ 2 := by
      calc 2 * (Real.sinh x / x) ^ 2 * x ^ 2
          = 2 * ((Real.sinh x / x) * x) ^ 2 := by ring
        _ = 2 * Real.sinh x ^ 2 := by rw [div_mul_cancel₀ _ hx_ne]
    have hR : x * ((Real.sinh (2 * x) + 2 * x) / (2 * Real.sinh x ^ 2)) *
        (2 * (Real.sinh x / x) ^ 2) * x ^ 2 = (Real.sinh (2 * x) + 2 * x) * x := by
      calc x * ((Real.sinh (2 * x) + 2 * x) / (2 * Real.sinh x ^ 2)) *
            (2 * (Real.sinh x / x) ^ 2) * x ^ 2
          = x * (((Real.sinh (2 * x) + 2 * x) / (2 * Real.sinh x ^ 2)) *
            (2 * (Real.sinh x / x) ^ 2 * x ^ 2)) := by ring
        _ = x * (((Real.sinh (2 * x) + 2 * x) / (2 * Real.sinh x ^ 2)) *
            (2 * Real.sinh x ^ 2)) := by rw [hR1]
        _ = x * (Real.sinh (2 * x) + 2 * x) := by rw [div_mul_cancel₀ _ hs2]
        _ = (Real.sinh (2 * x) + 2 * x) * x := by ring
    rw [hL, hR]
  have hnum : Tendsto (fun x : ℝ => Real.sinh (2 * x) / x + 2) (𝓝[>] (0 : ℝ)) (𝓝 (2 + 2)) :=
    tendsto_sinh_two_mul_div_self.add tendsto_const_nhds
  have hden : Tendsto (fun x : ℝ => 2 * (Real.sinh x / x) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (1 : ℝ) ^ 2)) :=
    (tendsto_sinh_div_self.pow 2).const_mul 2
  have hquot : Tendsto (fun x : ℝ => (Real.sinh (2 * x) / x + 2) / (2 * (Real.sinh x / x) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 + 2 : ℝ) / (2 * (1 : ℝ) ^ 2))) :=
    hnum.div hden (by norm_num)
  have hval : (2 + 2 : ℝ) / (2 * (1 : ℝ) ^ 2) = 2 := by norm_num
  rw [hval] at hquot
  exact hquot.congr' heq

theorem bonded_low_frequency :
    Tendsto (fun x : ℝ => x ^ 3 * Phi_bond 1 x) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
  have heq : (fun x : ℝ => (Real.cosh (2 * x) + 2 * x ^ 2 + 1) /
        ((Real.sinh (2 * x) - 2 * x) / x ^ 3))
      =ᶠ[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ 3 * Phi_bond 1 x) := by
    refine Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x) ?_
    intro x hx
    dsimp only
    have hx3 : 0 < x ^ 3 := pow_pos hx 3
    have hx3_ne : x ^ 3 ≠ 0 := hx3.ne'
    have hden_pos : 0 < (1 : ℝ) * Real.sinh (2 * x) - 2 * x := bond_denom_pos le_rfl hx
    have hden' : Real.sinh (2 * x) - 2 * x ≠ 0 := by linarith
    have hd : (Real.sinh (2 * x) - 2 * x) / x ^ 3 ≠ 0 := div_ne_zero hden' hx3_ne
    unfold Phi_bond
    have hnum_eq : (1 : ℝ) * Real.cosh (2 * x) + 2 * x ^ 2 + ((1 : ℝ) ^ 2 + 1) / 2 =
        Real.cosh (2 * x) + 2 * x ^ 2 + 1 := by ring
    have hden_eq : (1 : ℝ) * Real.sinh (2 * x) - 2 * x = Real.sinh (2 * x) - 2 * x := by ring
    rw [hnum_eq, hden_eq, div_eq_iff hd]
    have h1 : x ^ 3 * ((Real.sinh (2 * x) - 2 * x) / x ^ 3) =
        Real.sinh (2 * x) - 2 * x := by
      rw [mul_comm, div_mul_cancel₀ _ hx3_ne]
    calc Real.cosh (2 * x) + 2 * x ^ 2 + 1
        = (Real.cosh (2 * x) + 2 * x ^ 2 + 1) / (Real.sinh (2 * x) - 2 * x) *
            (Real.sinh (2 * x) - 2 * x) := (div_mul_cancel₀ _ hden').symm
      _ = (Real.cosh (2 * x) + 2 * x ^ 2 + 1) / (Real.sinh (2 * x) - 2 * x) *
            (x ^ 3 * ((Real.sinh (2 * x) - 2 * x) / x ^ 3)) := by rw [h1]
      _ = x ^ 3 * ((Real.cosh (2 * x) + 2 * x ^ 2 + 1) / (Real.sinh (2 * x) - 2 * x)) *
            ((Real.sinh (2 * x) - 2 * x) / x ^ 3) := by ring
  have htid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using htid.const_mul 2
  have hcosh0 : Tendsto Real.cosh (𝓝 (0 : ℝ)) (𝓝 1) := by
    have h := (Real.hasDerivAt_cosh 0).continuousAt.tendsto
    rwa [Real.cosh_zero] at h
  have hcosh : Tendsto (fun x : ℝ => Real.cosh (2 * x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hcosh0.comp ht2
    have hfn : (Real.cosh ∘ fun x : ℝ => 2 * x) = (fun x : ℝ => Real.cosh (2 * x)) := by
      funext x
      simp only [Function.comp_apply]
    rwa [hfn] at h
  have hnum : Tendsto (fun x : ℝ => Real.cosh (2 * x) + 2 * x ^ 2 + 1) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have h : Tendsto (fun x : ℝ => Real.cosh (2 * x) + 2 * x ^ 2 + 1) (𝓝[>] (0 : ℝ))
        (𝓝 (1 + 2 * (0 : ℝ) ^ 2 + 1)) :=
      (hcosh.add ((htid.pow 2).const_mul 2)).add tendsto_const_nhds
    have hval : (1 : ℝ) + 2 * (0 : ℝ) ^ 2 + 1 = 2 := by norm_num
    rwa [hval] at h
  have hquot : Tendsto (fun x : ℝ => (Real.cosh (2 * x) + 2 * x ^ 2 + 1) /
        ((Real.sinh (2 * x) - 2 * x) / x ^ 3))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) / (4 / 3 : ℝ))) :=
    hnum.div tendsto_sinh_two_mul_sub_div_cube (by norm_num)
  have hval : (2 : ℝ) / (4 / 3 : ℝ) = 3 / 2 := by norm_num
  rw [hval] at hquot
  exact hquot.congr' heq

end AdhesionContactLaw
