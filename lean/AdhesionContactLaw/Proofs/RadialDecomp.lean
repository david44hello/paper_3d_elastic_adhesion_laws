-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.DiskKelvin
public import AdhesionContactLaw.Proofs.RadialKernel
public import AdhesionContactLaw.Proofs.PlanarReduction
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

/-!
# Radial Decomposition of Bounded $C^2$-Regular Open Sets and Circular-Disk Edge $G_{\mathrm{loc}}$

1. `radial_open_disk_or_outer_rings`: Pure Mathlib topological theorem: if $\Omega \subset \mathbb{R}^2$
   is nonempty, open, bounded, regular open ($\Omega = \mathrm{int}(\overline{\Omega})$), radially
   symmetric about $x_0$, with $x_0 \notin \partial\Omega$ and finitely many radial boundary circles,
   then EITHER $\Omega = B(x_0, a)$ is a single circular disk, OR there exist $0 \le a_0 < b < a$
   separating an optional central disk $B(x_0, a_0)$ from nonempty outer rings inside $\{b < \|x - x_0\| < a\}$.
2. `disk_edge_stress_intensity_and_G_loc`: Direct edge-limit computation on the exact Galin flat-disk
   charge density $\sigma(x) = \mathrm{load}_{a,a}(l, 0, 0)(x)$ ($l = F_{\mathrm{pull}} / (2\pi)$),
   proving $\lim_{\delta \to 0^+} \sqrt{2\pi\delta}\,\sigma((a - \delta)\mathbf{u}) = F_{\mathrm{pull}} / (2\sqrt{\pi a^3})$
   and hence $G_{\mathrm{loc}}(\mathbf{u}) = K_I(\mathbf{u})^2 / (2 E^*) = F_{\mathrm{pull}}^2 / (8\pi E^* a^3)$
   is identically uniform on $\partial D_a$, equaling $w$ at $F_{\mathrm{pull}} = F_{\mathrm{Kendall}}(a)$.
-/

/-- **Pure Mathlib radial decomposition of bounded regular open sets:**
Any nonempty bounded open set $\Omega \subset \mathbb{R}^2$ that is radially symmetric about $x_0$,
regular open ($\Omega = \mathrm{int}(\overline{\Omega})$), avoids having $x_0 \in \partial\Omega$,
and has finitely many radial boundary radii is EITHER a single circular disk $B(x_0, a)$ OR
decomposes cleanly into an optional central disk $B(x_0, a_0)$ ($a_0 = 0$ if $x_0 \notin \Omega$)
and nonempty outer rings strictly separated in $\{b < \|x - x_0\| < a\}$ with $a_0 < b < a$. -/
theorem radial_open_disk_or_outer_rings {Ω : Set R2} {x₀ : R2}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hreg : Ω = interior (closure Ω))
    (hrad : ∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω))
    (hx₀_not_fr : x₀ ∉ frontier Ω)
    (hfin_fr : {r : ℝ | 0 ≤ r ∧ x₀ + WithLp.toLp 2 ![r, 0] ∈ frontier Ω}.Finite) :
    (∃ a : ℝ, 0 < a ∧ Ω = Metric.ball x₀ a) ∨
    (∃ a₀ b a : ℝ, 0 ≤ a₀ ∧ a₀ < b ∧ b < a ∧
      (a₀ = 0 ∨ Metric.ball x₀ a₀ ⊆ Ω) ∧
      Ω ⊆ Metric.ball x₀ a₀ ∪ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a} ∧
      (Ω ∩ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a}).Nonempty) := by
  let e₁ : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₁, Fin.sum_univ_two]
  have hray : ∀ r : ℝ, x₀ + r • e₁ = x₀ + WithLp.toLp 2 ![r, 0] := fun r => by
    congr 1; ext i; fin_cases i <;> simp [e₁]
  have hnorm_ray : ∀ r : ℝ, 0 ≤ r → ‖(x₀ + r • e₁) - x₀‖ = r := fun r hr => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he₁_norm, mul_one]
  have hmem_iff : ∀ x : R2, x ∈ Ω ↔ x₀ + ‖x - x₀‖ • e₁ ∈ Ω := fun x =>
    hrad x (x₀ + ‖x - x₀‖ • e₁) (hnorm_ray ‖x - x₀‖ (norm_nonneg _)).symm
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall x₀
  set R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by unfold R; linarith [le_max_right R₀ 1]
  have hΩ_sub_R : Ω ⊆ Metric.ball x₀ R := fun x hx => by
    have h1 : dist x x₀ ≤ R₀ := hR₀ hx
    rw [Metric.mem_ball]
    unfold R; linarith [le_max_left R₀ 1]
  by_cases hx₀ : x₀ ∈ Ω
  · -- Case 1: x₀ ∈ Ω. Look at the finite set B_rad of boundary radii in (0, ∞).
    let B_rad : Set ℝ := {r : ℝ | 0 ≤ r ∧ x₀ + r • e₁ ∈ frontier Ω}
    have hB_fin : B_rad.Finite := by
      convert hfin_fr using 1; ext r; simp [B_rad, hray]
    have h0_not_B : (0 : ℝ) ∉ B_rad := fun h => by
      have : x₀ + (0 : ℝ) • e₁ = x₀ := by simp
      exact hx₀_not_fr (this ▸ h.2)
    -- Show B_rad is nonempty using connectedness of [0, R]: 0 ∈ S, R ∉ S
    let S : Set ℝ := {r : ℝ | x₀ + r • e₁ ∈ Ω}
    have hS_open : IsOpen S :=
      hopen.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using hx₀
    have hRS : R ∉ S := fun h => by
      have hlt : ‖(x₀ + R • e₁) - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub_R h
      rw [hnorm_ray R hR_pos.le] at hlt
      exact lt_irrefl R hlt
    have hB_ne : B_rad.Nonempty := by
      -- sSup {r ∈ [0, R] | [0, r] ⊆ S} lies in (0, R] ∩ B_rad!
      let A : Set ℝ := {r : ℝ | 0 ≤ r ∧ r ≤ R ∧ Set.Icc 0 r ⊆ S}
      have hA_ne : A.Nonempty := ⟨0, le_rfl, hR_pos.le, fun t ht => by
        have : t = 0 := le_antisymm ht.2 ht.1; subst this; exact h0S⟩
      have hA_bdd : BddAbove A := ⟨R, fun _ hr => hr.2.1⟩
      set a₀ := sSup A
      have ha₀_nn : 0 ≤ a₀ := le_csSup hA_bdd ⟨le_rfl, hR_pos.le, fun t ht => by
        have : t = 0 := le_antisymm ht.2 ht.1; subst this; exact h0S⟩
      have ha₀_leR : a₀ ≤ R := csSup_le hA_ne fun _ hr => hr.2.1
      have ha₀_not_S : a₀ ∉ S := by
        intro haS
        have ha₀_ltR : a₀ < R := lt_of_le_of_ne ha₀_leR (fun heq => hRS (heq ▸ haS))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open a₀ haS
        set a₁ := min R (a₀ + δ / 2)
        have ha₁_gt : a₀ < a₁ := lt_min ha₀_ltR (by linarith)
        have ha₁_mem : a₁ ∈ A := by
          refine ⟨by linarith, min_le_left _ _, fun t ⟨ht0, hta₁⟩ => ?_⟩
          by_cases ht_lt : t < a₀
          · obtain ⟨r, hrA, htr⟩ := exists_lt_of_lt_csSup hA_ne ht_lt
            exact hrA.2.2 ⟨ht0, htr.le⟩
          · push_neg at ht_lt
            apply hδ_sub
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [min_le_right R (a₀ + δ / 2)]
        exact not_lt_of_ge (le_csSup hA_bdd ha₁_mem) ha₁_gt
      have ha₀_cl : x₀ + a₀ • e₁ ∈ closure Ω := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_cases ha₀0 : a₀ = 0
        · exfalso; exact ha₀_not_S (ha₀0.symm ▸ h0S)
        have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀_nn (Ne.symm ha₀0)
        set t := max 0 (a₀ - ε / 2)
        have ht_lt : t < a₀ := max_lt ha₀_pos (by linarith)
        obtain ⟨r, hrA, htr⟩ := exists_lt_of_lt_csSup hA_ne ht_lt
        refine ⟨x₀ + t • e₁, hrA.2.2 ⟨le_max_left _ _, htr.le⟩, ?_⟩
        rw [dist_eq_norm, show (x₀ + a₀ • e₁) - (x₀ + t • e₁) = (a₀ - t) • e₁ by module,
          norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
        linarith [le_max_right (0 : ℝ) (a₀ - ε / 2)]
      refine ⟨a₀, ha₀_nn, ha₀_cl, ?_⟩
      rwa [hopen.interior_eq]
    -- Let a₀ be the smallest boundary radius in B_rad
    let B_fin := hB_fin.toFinset
    have hB_fin_ne : B_fin.Nonempty := by
      obtain ⟨r, hr⟩ := hB_ne; exact ⟨r, hB_fin.mem_toFinset.mpr hr⟩
    set a₀ : ℝ := B_fin.min' hB_fin_ne
    have ha₀_mem : a₀ ∈ B_rad := hB_fin.mem_toFinset.mp (Finset.min'_mem B_fin hB_fin_ne)
    have ha₀_pos : 0 < a₀ := lt_of_le_of_ne ha₀_mem.1 (fun h => h0_not_B (h ▸ ha₀_mem))
    have ha₀_min : ∀ r ∈ B_rad, a₀ ≤ r := fun r hr =>
      Finset.min'_le B_fin r (hB_fin.mem_toFinset.mpr hr)
    -- Every r ∈ [0, a₀) is in S (by connectedness, since no boundary point in [0, a₀))!
    have hIco_sub_S : Set.Ico 0 a₀ ⊆ S := by
      intro r ⟨hr0, hra₀⟩
      by_contra hr_not
      -- Connectedness on [0, r]: 0 ∈ S, r ∉ S ⇒ ∃ t ∈ [0, r] with x₀ + t e₁ ∈ frontier Ω, contradicting t < a₀!
      let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ r ∧ Set.Icc 0 s ⊆ S}
      have hA_ne : A.Nonempty := ⟨0, le_rfl, hr0, fun u hu => by
        have : u = 0 := le_antisymm hu.2 hu.1; subst this; exact h0S⟩
      have hA_bdd : BddAbove A := ⟨r, fun _ hs => hs.2.1⟩
      set t := sSup A
      have ht_nn : 0 ≤ t := le_csSup hA_bdd ⟨le_rfl, hr0, fun u hu => by
        have : u = 0 := le_antisymm hu.2 hu.1; subst this; exact h0S⟩
      have ht_ler : t ≤ r := csSup_le hA_ne fun _ hs => hs.2.1
      have ht_notS : t ∉ S := by
        intro htS
        have ht_ltr : t < r := lt_of_le_of_ne ht_ler (fun heq => hr_not (heq ▸ htS))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open t htS
        set t₁ := min r (t + δ / 2)
        have ht₁_gt : t < t₁ := lt_min ht_ltr (by linarith)
        have ht₁_mem : t₁ ∈ A := by
          refine ⟨by linarith, min_le_left _ _, fun u ⟨hu0, hut₁⟩ => ?_⟩
          by_cases hu_lt : u < t
          · obtain ⟨s, hsA, hus⟩ := exists_lt_of_lt_csSup hA_ne hu_lt
            exact hsA.2.2 ⟨hu0, hus.le⟩
          · push_neg at hu_lt
            apply hδ_sub
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [min_le_right r (t + δ / 2)]
        exact not_lt_of_ge (le_csSup hA_bdd ht₁_mem) ht₁_gt
      have ht_cl : x₀ + t • e₁ ∈ closure Ω := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_cases ht0 : t = 0
        · exfalso; exact ht_notS (ht0.symm ▸ h0S)
        have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        set u := max 0 (t - ε / 2)
        have hu_lt : u < t := max_lt ht_pos (by linarith)
        obtain ⟨s, hsA, hus⟩ := exists_lt_of_lt_csSup hA_ne hu_lt
        refine ⟨x₀ + u • e₁, hsA.2.2 ⟨le_max_left _ _, hus.le⟩, ?_⟩
        rw [dist_eq_norm, show (x₀ + t • e₁) - (x₀ + u • e₁) = (t - u) • e₁ by module,
          norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
        linarith [le_max_right (0 : ℝ) (t - ε / 2)]
      have ht_B : t ∈ B_rad := ⟨ht_nn, ht_cl, by rwa [hopen.interior_eq]⟩
      linarith [ha₀_min t ht_B]
    have hball_sub : Metric.ball x₀ a₀ ⊆ Ω := fun x hx => by
      have hlt : ‖x - x₀‖ < a₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      exact (hmem_iff x).mpr (hIco_sub_S ⟨norm_nonneg _, hlt⟩)
    have ha₀_not_S : a₀ ∉ S := by
      have hnot := ha₀_mem.2.2
      rwa [hopen.interior_eq] at hnot
    -- Now test whether Ω = Metric.ball x₀ a₀!
    by_cases hdisk : Ω ⊆ Metric.ball x₀ a₀
    · exact Or.inl ⟨a₀, ha₀_pos, Set.Subset.antisymm hdisk hball_sub⟩
    · right
      -- Find a gap (a₀, c) above a₀ disjoint from B_rad
      let B_gt := B_fin.filter (fun r => a₀ < r)
      set c : ℝ := if h : B_gt.Nonempty then B_gt.min' h else R + 1
      have hc_gt : a₀ < c := by
        unfold c
        split_ifs with h
        · exact (Finset.mem_filter.mp (Finset.min'_mem B_gt h)).2
        · have ha₀_leR : a₀ ≤ R := by
            by_contra hgt; push_neg at hgt
            have : x₀ + a₀ • e₁ ∈ closure (Metric.ball x₀ R) :=
              closure_mono hΩ_sub_R ha₀_mem.2.1
            have hcl : closure (Metric.ball x₀ R) ⊆ Metric.closedBall x₀ R :=
              Metric.closure_ball_subset_closedBall
            have hle : ‖(x₀ + a₀ • e₁) - x₀‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hcl this
            rw [hnorm_ray a₀ ha₀_pos.le] at hle
            linarith
          linarith
      have hno_B_gap : ∀ r : ℝ, a₀ < r → r < c → r ∉ B_rad := by
        intro r hr1 hr2 hrB
        have hr_mem : r ∈ B_gt := Finset.mem_filter.mpr ⟨hB_fin.mem_toFinset.mpr hrB, hr1⟩
        have hne_gt : B_gt.Nonempty := ⟨r, hr_mem⟩
        have hc_eq : c = B_gt.min' hne_gt := dif_pos hne_gt
        have hle : B_gt.min' hne_gt ≤ r := Finset.min'_le B_gt r hr_mem
        linarith
      -- On the connected interval (a₀, c), either ALL points are in S or NO points are in S!
      have hgap_disj : ∀ r : ℝ, a₀ < r → r < c → r ∉ S := by
        by_contra hex
        push_neg at hex
        obtain ⟨r₀, hr₀1, hr₀2, hr₀S⟩ := hex
        -- Then ALL of (a₀, c) ⊆ S (otherwise connected interval (a₀, c) hits frontier Ω)
        have hall_gap : ∀ r : ℝ, a₀ < r → r < c → r ∈ S := by
          intro r hr1 hr2
          by_contra hr_not
          -- Connectedness between r₀ and r inside (a₀, c)
          rcases lt_or_gt_of_ne (show r ≠ r₀ from fun heq => hr_not (heq ▸ hr₀S)) with hlt | hgt
          · -- r < r₀: look at A = {s ∈ [r, r₀] | [s, r₀] ⊆ S}, infimum hits frontier
            let A := {s : ℝ | r ≤ s ∧ s ≤ r₀ ∧ Set.Icc s r₀ ⊆ S}
            have hA_ne : A.Nonempty := ⟨r₀, hlt.le, le_rfl, fun u hu => by
              have : u = r₀ := le_antisymm hu.2 hu.1; subst this; exact hr₀S⟩
            have hA_bdd : BddBelow A := ⟨r, fun _ hs => hs.1⟩
            set t := sInf A
            have hrt : r ≤ t := le_csInf hA_ne fun _ hs => hs.1
            have htr₀ : t ≤ r₀ := csInf_le hA_bdd ⟨hlt.le, le_rfl, fun u hu => by
              have : u = r₀ := le_antisymm hu.2 hu.1; subst this; exact hr₀S⟩
            have ht_notS : t ∉ S := by
              intro htS
              have hrt_lt : r < t := lt_of_le_of_ne hrt (fun heq => hr_not (heq ▸ htS))
              obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open t htS
              set t₁ := max r (t - δ / 2)
              have ht₁_lt : t₁ < t := max_lt hrt_lt (by linarith)
              have ht₁_mem : t₁ ∈ A := by
                refine ⟨le_max_left _ _, by linarith, fun u ⟨hut₁, hur₀⟩ => ?_⟩
                by_cases hu_gt : t < u
                · obtain ⟨s, hsA, hsu⟩ := exists_lt_of_csInf_lt hA_ne hu_gt
                  exact hsA.2.2 ⟨hsu.le, hur₀⟩
                · push_neg at hu_gt
                  apply hδ_sub
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
                  linarith [le_max_right r (t - δ / 2)]
              exact not_lt_of_ge (csInf_le hA_bdd ht₁_mem) ht₁_lt
            have ht_cl : x₀ + t • e₁ ∈ closure Ω := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              have ht_ltr₀ : t < r₀ := lt_of_le_of_ne htr₀ (fun heq => ht_notS (heq ▸ hr₀S))
              set u := min r₀ (t + ε / 2)
              have htu : t < u := lt_min ht_ltr₀ (by linarith)
              obtain ⟨s, hsA, hsu⟩ := exists_lt_of_csInf_lt hA_ne htu
              refine ⟨x₀ + u • e₁, hsA.2.2 ⟨hsu.le, min_le_left _ _⟩, ?_⟩
              rw [dist_eq_norm, show (x₀ + t • e₁) - (x₀ + u • e₁) = (t - u) • e₁ by module,
                norm_smul, Real.norm_of_nonpos (by linarith), he₁_norm, mul_one]
              linarith [min_le_right r₀ (t + ε / 2)]
            exact hno_B_gap t (lt_of_lt_of_le hr1 hrt) (lt_of_le_of_lt htr₀ hr₀2)
              ⟨by linarith, ht_cl, by rwa [hopen.interior_eq]⟩
          · -- r₀ < r: look at A = {s ∈ [r₀, r] | [r₀, s] ⊆ S}, supremum hits frontier
            let A := {s : ℝ | r₀ ≤ s ∧ s ≤ r ∧ Set.Icc r₀ s ⊆ S}
            have hA_ne : A.Nonempty := ⟨r₀, le_rfl, hgt.le, fun u hu => by
              have : u = r₀ := le_antisymm hu.2 hu.1; subst this; exact hr₀S⟩
            have hA_bdd : BddAbove A := ⟨r, fun _ hs => hs.2.1⟩
            set t := sSup A
            have hr₀t : r₀ ≤ t := le_csSup hA_bdd ⟨le_rfl, hgt.le, fun u hu => by
              have : u = r₀ := le_antisymm hu.2 hu.1; subst this; exact hr₀S⟩
            have htr : t ≤ r := csSup_le hA_ne fun _ hs => hs.2.1
            have ht_notS : t ∉ S := by
              intro htS
              have htr_lt : t < r := lt_of_le_of_ne htr (fun heq => hr_not (heq ▸ htS))
              obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hS_open t htS
              set t₁ := min r (t + δ / 2)
              have ht₁_gt : t < t₁ := lt_min htr_lt (by linarith)
              have ht₁_mem : t₁ ∈ A := by
                refine ⟨by linarith, min_le_left _ _, fun u ⟨hur₀, hut₁⟩ => ?_⟩
                by_cases hu_lt : u < t
                · obtain ⟨s, hsA, hus⟩ := exists_lt_of_lt_csSup hA_ne hu_lt
                  exact hsA.2.2 ⟨hur₀, hus.le⟩
                · push_neg at hu_lt
                  apply hδ_sub
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
                  linarith [min_le_right r (t + δ / 2)]
              exact not_lt_of_ge (le_csSup hA_bdd ht₁_mem) ht₁_gt
            have ht_cl : x₀ + t • e₁ ∈ closure Ω := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              have hr₀_ltt : r₀ < t := lt_of_le_of_ne hr₀t (fun heq => ht_notS (heq.symm ▸ hr₀S))
              set u := max r₀ (t - ε / 2)
              have hut : u < t := max_lt hr₀_ltt (by linarith)
              obtain ⟨s, hsA, hus⟩ := exists_lt_of_lt_csSup hA_ne hut
              refine ⟨x₀ + u • e₁, hsA.2.2 ⟨le_max_left _ _, hus.le⟩, ?_⟩
              rw [dist_eq_norm, show (x₀ + t • e₁) - (x₀ + u • e₁) = (t - u) • e₁ by module,
                norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
              linarith [le_max_right r₀ (t - ε / 2)]
            exact hno_B_gap t (lt_of_lt_of_le hr₀1 hr₀t) (lt_of_le_of_lt htr hr2)
              ⟨by linarith, ht_cl, by rwa [hopen.interior_eq]⟩
        -- Since [0, a₀) ∪ (a₀, c) ⊆ S, Metric.ball x₀ c ⊆ closure Ω, so x₀ + a₀ e₁ ∈ interior (closure Ω) = Ω!
        have hball_c_cl : Metric.ball x₀ c ⊆ closure Ω := fun x hx => by
          have hxlt : ‖x - x₀‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          by_cases hlt : ‖x - x₀‖ < a₀
          · exact subset_closure (hball_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hlt))
          · by_cases hgt : a₀ < ‖x - x₀‖
            · exact subset_closure ((hmem_iff x).mpr (hall_gap ‖x - x₀‖ hgt hxlt))
            · have heq : ‖x - x₀‖ = a₀ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
              have hball_cl : x ∈ closure (Metric.ball x₀ a₀) := by
                rw [closure_ball x₀ ha₀_pos.ne']
                simpa [Metric.mem_closedBall, dist_eq_norm] using heq.le
              exact closure_mono hball_sub hball_cl
        have ha₀_int : x₀ + a₀ • e₁ ∈ interior (closure Ω) :=
          interior_maximal hball_c_cl Metric.isOpen_ball
            (by simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ha₀_pos.le, he₁_norm] using hc_gt)
        have ha₀_Ω : x₀ + a₀ • e₁ ∈ Ω := hreg.symm ▸ ha₀_int
        exact ha₀_not_S ha₀_Ω
      -- Now set b := (a₀ + c) / 2 and a := max R (c + 1)!
      set b : ℝ := (a₀ + c) / 2
      set a : ℝ := max R (c + 1)
      have hab : a₀ < b := by unfold b; linarith
      have hba : b < a := by unfold b a; linarith [le_max_right R (c + 1)]
      have hsub : Ω ⊆ Metric.ball x₀ a₀ ∪ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a} := by
        intro x hx
        have hlt_a : ‖x - x₀‖ < a := lt_of_lt_of_le
          (by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub_R hx) (le_max_left R (c + 1))
        by_cases h1 : ‖x - x₀‖ < a₀
        · exact Or.inl (by simpa [Metric.mem_ball, dist_eq_norm] using h1)
        · push_neg at h1
          have hne_a₀ : ‖x - x₀‖ ≠ a₀ := fun heq => ha₀_not_S (heq ▸ (hmem_iff x).mp hx)
          have hgt_a₀ : a₀ < ‖x - x₀‖ := lt_of_le_of_ne h1 (Ne.symm hne_a₀)
          have hge_c : c ≤ ‖x - x₀‖ := by
            by_contra hlt_c; push_neg at hlt_c
            exact hgap_disj ‖x - x₀‖ hgt_a₀ hlt_c ((hmem_iff x).mp hx)
          exact Or.inr ⟨by unfold b; linarith, hlt_a⟩
      obtain ⟨x_out, hx_outΩ, hx_out_not⟩ := Set.not_subset.mp hdisk
      have hx_out_mem : x_out ∈ Ω ∩ {x : R2 | b < ‖x - x₀‖ ∧ ‖x - x₀‖ < a} :=
        ⟨hx_outΩ, (hsub hx_outΩ).resolve_left hx_out_not⟩
      exact ⟨a₀, b, a, ha₀_pos.le, hab, hba, Or.inr hball_sub, hsub, ⟨x_out, hx_out_mem⟩⟩
  · -- Case 2: x₀ ∉ Ω. Since x₀ ∉ frontier Ω, x₀ ∉ closure Ω!
    right
    have hx₀_not_cl : x₀ ∉ closure Ω := fun hcl => hx₀_not_fr ⟨hcl, by rwa [hopen.interior_eq]⟩
    obtain ⟨b, hb_pos, hb_disj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx₀_not_cl
    set a : ℝ := max R (b + 1)
    refine ⟨0, b / 2, a, le_rfl, half_pos hb_pos, by unfold a; linarith [le_max_right R (b + 1)],
      Or.inl rfl, ?_, ?_⟩
    · intro x hx
      have hge_b : b ≤ ‖x - x₀‖ := by
        by_contra hlt; push_neg at hlt
        exact hb_disj (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) (subset_closure hx)
      have hlt_a : ‖x - x₀‖ < a := lt_of_lt_of_le
        (by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub_R hx) (le_max_left R (b + 1))
      exact Or.inr ⟨by linarith, hlt_a⟩
    · obtain ⟨x, hx⟩ := hne
      have hge_b : b ≤ ‖x - x₀‖ := by
        by_contra hlt; push_neg at hlt
        exact hb_disj (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) (subset_closure hx)
      have hlt_a : ‖x - x₀‖ < a := lt_of_lt_of_le
        (by simpa [Metric.mem_ball, dist_eq_norm] using hΩ_sub_R hx) (le_max_left R (b + 1))
      exact ⟨x, hx, by linarith, hlt_a⟩

/-- **Exact circular-disk edge stress-intensity factor and uniform $G_{\mathrm{loc}} \equiv w$
("If a disk" direction of Theorem 2(b)(ii)):**
For the exact Galin flat-disk equilibrium pressure $\sigma(x) = \mathrm{load}_{a,a}(F_{\mathrm{pull}}/(2\pi), 0, 0)(x)$
on $D_a = B(0, a)$, approaching any boundary point $a \mathbf{u}$ ($\|\mathbf{u}\| = 1$) radially
at distance $\delta \to 0^+$ yields the exact Irwin Mode-I stress-intensity factor
$K_I(\mathbf{u}) = \lim_{\delta \to 0^+} \sqrt{2\pi\delta}\,\sigma((a - \delta)\mathbf{u})
= F_{\mathrm{pull}} / (2\sqrt{\pi a^3})$ (independent of $\mathbf{u} \in S^1$),
and therefore the uniform local energy release rate
$G_{\mathrm{loc}}(\mathbf{u}) = K_I(\mathbf{u})^2 / (2 E^*) = F_{\mathrm{pull}}^2 / (8\pi E^* a^3)$,
which equals $w$ identically for all $\mathbf{u} \in S^1$ when $F_{\mathrm{pull}} = F_{\mathrm{Kendall}}(a)$! -/
theorem disk_edge_stress_intensity_and_G_loc {E w a F_pull : ℝ}
    (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) (hF : 0 ≤ F_pull) :
    let l : ℝ := F_pull / (2 * Real.pi)
    let K_I : ℝ := F_pull / (2 * Real.sqrt (Real.pi * a ^ 3))
    let G_loc_val : ℝ := K_I ^ 2 / (2 * E)
    (∀ u : R2, ‖u‖ = 1 →
      Tendsto (fun δ : ℝ => Real.sqrt (2 * Real.pi * δ) *
          Galin.load a (1 * a) l 0 0 ((a - δ) • u))
        (𝓝[>] (0 : ℝ)) (𝓝 K_I)) ∧
    G_loc_val = F_pull ^ 2 / (8 * Real.pi * E * a ^ 3) ∧
    (F_pull = Real.sqrt (8 * Real.pi * E * w * a ^ 3) → G_loc_val = w) := by
  intro l K_I G_loc_val
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · -- For δ ∈ (0, a), simplify load((a - δ) • u) explicitly!
    have hev : (fun δ : ℝ => Real.sqrt (2 * Real.pi * δ) *
          Galin.load a (1 * a) l 0 0 ((a - δ) • u)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ => Real.sqrt (2 * Real.pi) * l / (a * Real.sqrt (2 * a - δ))) := by
      filter_upwards [Ioo_mem_nhdsGT ha] with δ ⟨hδ0, hδa⟩
      have hsub_pos : 0 < a - δ := sub_pos.mpr hδa
      have hnorm_sq : ((a - δ) * u 0 / a) ^ 2 + ((a - δ) * u 1 / (1 * a)) ^ 2 =
          ((a - δ) / a) ^ 2 := by
        have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
          rw [hu, one_pow] at h1; exact h1.symm
        calc ((a - δ) * u 0 / a) ^ 2 + ((a - δ) * u 1 / (1 * a)) ^ 2
            = ((a - δ) / a) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
          _ = ((a - δ) / a) ^ 2 := by rw [hu_sq, mul_one]
      have hlt1 : ((a - δ) / a) ^ 2 < 1 := by
        have h1 : (a - δ) / a < 1 := (div_lt_one ha).mpr (by linarith)
        have h2 : 0 < (a - δ) / a := div_pos hsub_pos ha
        nlinarith
      have hload_eq : Galin.load a (1 * a) l 0 0 ((a - δ) • u) =
          l / (a * Real.sqrt (δ * (2 * a - δ))) := by
        unfold Galin.load Galin.disk
        simp only [PiLp.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]
        rw [hnorm_sq, if_pos hlt1]
        have h1sub : 1 - ((a - δ) / a) ^ 2 = δ * (2 * a - δ) / a ^ 2 := by
          field_simp [ha.ne']; ring
        rw [h1sub, Real.sqrt_div (by nlinarith : 0 ≤ δ * (2 * a - δ)),
          Real.sqrt_sq ha.le]
        field_simp [ha.ne', (Real.sqrt_pos.mpr (show 0 < δ * (2 * a - δ) by nlinarith)).ne']
      rw [hload_eq, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
        Real.sqrt_mul hδ0.le]
      have hsqδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
      have hsq2 : Real.sqrt (2 * a - δ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [ha.ne', hsqδ, hsq2]
    have hcont : ContinuousAt
        (fun δ : ℝ => Real.sqrt (2 * Real.pi) * l / (a * Real.sqrt (2 * a - δ))) 0 := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).sqrt)) ?_
      simp only [sub_zero]
      exact (mul_pos ha (Real.sqrt_pos.mpr (by positivity))).ne'
    have hlim : Tendsto
        (fun δ : ℝ => Real.sqrt (2 * Real.pi) * l / (a * Real.sqrt (2 * a - δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 * Real.pi) * l / (a * Real.sqrt (2 * a - 0)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : Real.sqrt (2 * Real.pi) * l / (a * Real.sqrt (2 * a - 0)) = K_I := by
      simp only [sub_zero, l, K_I]
      have hnum : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) _
      have hden : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a :=
        Real.sqrt_mul (by norm_num) _
      have hpi3 : Real.sqrt (Real.pi * a ^ 3) = Real.sqrt Real.pi * (a * Real.sqrt a) := by
        rw [Real.sqrt_mul Real.pi_pos.le, show a ^ 3 = a ^ 2 * a by ring,
          Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
      rw [hnum, hden, hpi3]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      field_simp [ha.ne', Real.pi_ne_zero, hsq2, hsqpi, hsqa]
      nlinarith [hpi_sq]
    rw [← hval]
    exact hlim.congr' hev.symm
  · dsimp only [G_loc_val, K_I]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
    ring
  · intro hFK
    dsimp only [G_loc_val, K_I]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hFK, Real.sq_sqrt (by positivity)]
    field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
    ring

/-! ### Exact Equilibrium Reaction Link for `Galin.load` on the Circular Disk -/

/-- **Exact circular-disk flat-punch equilibrium displacement & reaction link ("If a disk"):**
For any disk $D_a = B(x_0, a)$ ($a > 0$) and pull-off load $F_{\mathrm{pull}} \ge 0$, the shifted
Galin flat-disk density $\sigma(x) = \mathrm{Galin.load}\,a\,a\,(F_{\mathrm{pull}}/(2\pi))\,0\,0\,(x - x_0)$
IS the exact equilibrium contact pressure for the uniform flat-punch displacement
$u_D = (F_{\mathrm{pull}} / (2 E^* a)) \cdot v_D(\cdot - x_0)$ (`FiniteField u_D`):
1. $u_D(x) = F_{\mathrm{pull}} / (2 E^* a)$ a.e. on $B(x_0, a)$ (uniform flat-punch indentation $d = F_{\mathrm{pull}} / K(D_a)$);
2. Total reaction force $\int_{\mathbb{R}^2} \sigma(x)\,dx = F_{\mathrm{pull}}$;
3. Exact Riesz weak equilibrium equation $B_{\mathrm{el}}(u_D, \varphi) = \int \sigma\,\varphi$ for EVERY `FiniteField φ`;
4. Uniform edge stress-intensity factor $K_I(\mathbf{u}) = F_{\mathrm{pull}} / (2\sqrt{\pi a^3})$ and
   uniform local energy release rate $G_{\mathrm{loc}}(\mathbf{u}) = w$ at $F_{\mathrm{pull}} = F_{\mathrm{Kendall}}(a)$! -/
theorem disk_equilibrium_load_and_G_loc {E w a F_pull : ℝ}
    (hE : 0 < E) (hw : 0 < w) (ha : 0 < a) (hF : 0 ≤ F_pull)
    (R : RieszHalfSpace) (x₀ : R2) :
    let l : ℝ := F_pull / (2 * Real.pi)
    let σ : R2 → ℝ := fun x => Galin.load a (1 * a) l 0 0 (x - x₀)
    let K_I : ℝ := F_pull / (2 * Real.sqrt (Real.pi * a ^ 3))
    ∃ u_D : R2 → ℝ, FiniteField u_D ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ a), u_D x = F_pull / (2 * E * a)) ∧
      (∫ x : R2, σ x) = F_pull ∧
      (∀ φ : R2 → ℝ, FiniteField φ → B_el E u_D φ = ∫ x : R2, σ x * φ x) ∧
      (∀ u : R2, ‖u‖ = 1 →
        Tendsto (fun δ : ℝ => Real.sqrt (2 * Real.pi * δ) * σ (x₀ + (a - δ) • u))
          (𝓝[>] (0 : ℝ)) (𝓝 K_I)) ∧
      (F_pull = Real.sqrt (8 * Real.pi * E * w * a ^ 3) → K_I ^ 2 / (2 * E) = w) := by
  intro l σ K_I
  have hK_ell : ellipticK (1 - (1 : ℝ) ^ 2) = Real.pi / 2 := by
    rw [one_pow, sub_self, ellipticK_zero]
  have hp := Galin.load_four_thirds ha (mul_pos zero_lt_one ha) l 0 0
  obtain ⟨u₀, hu₀, hpot, hweak⟩ := R E hE _ (Galin.load_meas a (1 * a) l 0 0) hp
  let u_D : R2 → ℝ := fun x => u₀ (x - x₀)
  have huD_fin : FiniteField u_D := by
    have heq : u_D = translate (-x₀) u₀ := by ext x; simp [u_D, translate, sub_eq_add_neg]
    rw [heq]; exact (translation_motion (-x₀)).finite hu₀
  have hu₀_tr : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : R2) a), u₀ y = F_pull / (2 * E * a) := by
    rw [← Paper.disk_eq ha]
    filter_upwards [ae_restrict_mem (Galin.ellipse_meas a (1 * a)), ae_restrict_of_ae hpot] with y hy he
    rw [he, Galin.evaluate ha zero_lt_one le_rfl l 0 0 y hy]
    simp only [Galin.tracePoly, mul_zero, add_zero, M0_closed, l]
    rw [hK_ell]
    field_simp [hE.ne', ha.ne', Real.pi_ne_zero]
  have huD_tr : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ a), u_D x = F_pull / (2 * E * a) := by
    rw [ae_iff]
    have hm_bad : MeasurableSet {x : R2 | ¬ (u_D x = F_pull / (2 * E * a))} :=
      (measurableSet_eq_fun huD_fin.1 measurable_const).compl
    rw [Measure.restrict_apply hm_bad]
    have hpre : {x : R2 | ¬ (u_D x = F_pull / (2 * E * a))} ∩ Metric.ball x₀ a =
        (fun x : R2 => x - x₀) ⁻¹' ({y : R2 | ¬ (u₀ y = F_pull / (2 * E * a))} ∩ Metric.ball (0 : R2) a) := by
      ext x; simp [u_D, Metric.mem_ball, dist_eq_norm]
    rw [hpre, (measurePreserving_sub_right (volume : Measure R2) x₀).measure_preimage_emb
      (MeasurableEquiv.subRight x₀).measurableEmbedding]
    have h0 := ae_iff.mp hu₀_tr
    have hm0 : MeasurableSet {y : R2 | ¬ (u₀ y = F_pull / (2 * E * a))} :=
      (measurableSet_eq_fun hu₀.1 measurable_const).compl
    rwa [Measure.restrict_apply hm0] at h0
  have hint_σ : (∫ x : R2, σ x) = F_pull := by
    change (∫ x : R2, Galin.load a (1 * a) l 0 0 (x - x₀)) = F_pull
    rw [integral_sub_right_eq_self (fun y => Galin.load a (1 * a) l 0 0 y) x₀,
      Galin.flat_load ha (mul_pos zero_lt_one ha)]
    unfold l; field_simp [Real.pi_ne_zero]
  have hweak_D : ∀ φ : R2 → ℝ, FiniteField φ → B_el E u_D φ = ∫ x : R2, σ x * φ x := by
    intro φ hφ
    let φ₀ : R2 → ℝ := fun y => φ (y + x₀)
    have hφ₀_fin : FiniteField φ₀ := (translation_motion x₀).finite hφ
    have hB_eq : B_el E u_D φ = B_el E u₀ φ₀ := by
      unfold B_el; congr 1
      have hinner : ∀ x : R2,
          (∫ y : R2, ((u_D x - u_D y) * (φ x - φ y)) / ‖x - y‖ ^ 3) =
          ∫ y : R2, ((u₀ (x - x₀) - u₀ y) * (φ x - φ (y + x₀))) / ‖(x - x₀) - y‖ ^ 3 := by
        intro x
        have h := integral_sub_right_eq_self (μ := (volume : Measure R2))
          (fun y : R2 => ((u₀ (x - x₀) - u₀ y) * (φ x - φ (y + x₀))) / ‖(x - x₀) - y‖ ^ 3) x₀
        convert h using 2; ext y
        simp only [u_D, sub_add_cancel, show (x - x₀) - (y - x₀) = x - y by abel]
      simp_rw [hinner]
      have h := integral_sub_right_eq_self (μ := (volume : Measure R2))
        (fun x : R2 => ∫ y : R2, ((u₀ x - u₀ y) * (φ₀ x - φ₀ y)) / ‖x - y‖ ^ 3) x₀
      convert h using 2; ext x; congr 1; ext y; simp only [φ₀, sub_add_cancel]
    rw [hB_eq, hweak φ₀ hφ₀_fin]
    have h := integral_sub_right_eq_self (μ := (volume : Measure R2))
      (fun y : R2 => Galin.load a (1 * a) l 0 0 y * φ (y + x₀)) x₀
    simpa only [σ, sub_add_cancel] using h.symm
  have hedge := disk_edge_stress_intensity_and_G_loc hE hw ha hF
  refine ⟨u_D, huD_fin, huD_tr, hint_σ, hweak_D, ?_, hedge.2.2⟩
  intro u hu
  simpa only [σ, add_sub_cancel_left] using hedge.1 u hu

/-! ### Regular $C^1$/$C^2$ Boundary Properties for Radially Symmetric Open Sets -/

/-- Standard $C^1$-regular boundary definition (regular zero level set $\partial\Omega = \{\varphi = 0\}$
with $\nabla\varphi \ne 0$ on $\partial\Omega$, automatic for every bounded $C^2$ open domain!). -/
def RegularC1Boundary (Ω : Set R2) : Prop :=
  ∃ φ : R2 → ℝ, ContDiff ℝ 1 φ ∧
    (∀ x : R2, x ∈ Ω ↔ 0 < φ x) ∧
    (∀ x ∈ frontier Ω, φ x = 0 ∧ fderiv ℝ φ x ≠ 0)

/-- **Pure Mathlib proof of ALL geometric regularity hypotheses (`hreg`, `hx₀_not_fr`, `hfin_fr`)
from `RegularC1Boundary Ω`:**
For any bounded radially symmetric open set $\Omega$ about $x_0$ with `RegularC1Boundary Ω`:
1. $\Omega = \mathrm{interior}(\overline{\Omega})$ (regular open);
2. $x_0 \notin \partial\Omega$ (radial symmetry forces $\varphi(x_0 + t v)$ and $\varphi(x_0 - t v)$
   to have the same sign, contradicting $\nabla\varphi(x_0) \ne 0$!);
3. $\{r \ge 0 : x_0 + r e_1 \in \partial\Omega\}$ is **finite** (radial symmetry kills the tangential
   derivative $\partial_\theta \varphi = 0$, forcing $|\partial_r \varphi| = \|\nabla\varphi\| > 0$
   at every boundary radius, so boundary radii are isolated in compact $[0, R]$, hence finite!). -/
theorem radial_C1_boundary_properties {Ω : Set R2} {x₀ : R2}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hC1 : RegularC1Boundary Ω)
    (hrad : ∀ x y : R2, ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω)) :
    Ω = interior (closure Ω) ∧
    x₀ ∉ frontier Ω ∧
    {r : ℝ | 0 ≤ r ∧ x₀ + WithLp.toLp 2 ![r, 0] ∈ frontier Ω}.Finite := by
  obtain ⟨φ, hφ_c1, hφ_iff, hφ_fr⟩ := hC1
  have hφ_diff : ∀ x : R2, DifferentiableAt ℝ φ x := fun x => hφ_c1.differentiable one_ne_zero x
  have hφ_cont : Continuous φ := hφ_c1.continuous
  -- (1) Regular open: Ω = interior (closure Ω)
  have hreg : Ω = interior (closure Ω) := by
    apply Set.Subset.antisymm (interior_maximal subset_closure hopen)
    intro x hx
    by_contra hxΩ
    have hx_fr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hopen.interior_eq]⟩
    obtain ⟨hφx0, hfd_ne⟩ := hφ_fr x hx_fr
    -- Pick v with fderiv ℝ φ x v < 0
    have hex_v : ∃ v : R2, fderiv ℝ φ x v < 0 := by
      by_contra hall; push Not at hall
      apply hfd_ne; ext v
      have h1 := hall v
      have h2 := hall (-v)
      rw [map_neg] at h2
      change (fderiv ℝ φ x) v = 0; linarith
    obtain ⟨v, hv_neg⟩ := hex_v
    have hd : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hf : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by
        simpa using (hφ_diff x).hasFDerivAt
      exact hf.comp_hasDerivAt 0 h1
    have hslope := hd.tendsto_slope_zero_right
    have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x + t • v) < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hv_neg), self_mem_nhdsWithin] with t ht ht0
      have ht_pos : 0 < t := ht0
      simp only [zero_add, zero_smul, add_zero, hφx0, sub_zero, smul_eq_mul] at ht
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    have hmem_int : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ interior (closure Ω) := by
      have hc : Continuous (fun t : ℝ => x + t • v) := continuous_const.add (continuous_id.smul continuous_const)
      have h0 : x + (0 : ℝ) • v ∈ interior (closure Ω) := by simpa using hx
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds h0)
    obtain ⟨t, ht_neg, ht_int⟩ := (hev_neg.and hmem_int).exists
    -- {y | φ y < 0} is open and disjoint from Ω, hence disjoint from closure Ω!
    have hdisj_cl : x + t • v ∉ closure Ω := by
      intro hcl
      have hU_open : IsOpen {y : R2 | φ y < 0} := isOpen_lt hφ_cont continuous_const
      obtain ⟨z, hzU, hzΩ⟩ := (mem_closure_iff.mp hcl) {y : R2 | φ y < 0} hU_open ht_neg
      have hpos : 0 < φ z := (hφ_iff z).mp hzΩ
      exact not_lt_of_ge hpos.le hzU
    exact hdisj_cl (interior_subset ht_int)
  -- (2) x₀ ∉ frontier Ω
  have hx₀_not_fr : x₀ ∉ frontier Ω := by
    intro hx₀_fr
    obtain ⟨hφ0, hfd_ne⟩ := hφ_fr x₀ hx₀_fr
    have hex_v : ∃ v : R2, 0 < fderiv ℝ φ x₀ v := by
      by_contra hall; push Not at hall
      apply hfd_ne; ext v
      have h1 := hall v; have h2 := hall (-v); rw [map_neg] at h2
      change (fderiv ℝ φ x₀) v = 0; linarith
    obtain ⟨v, hv_pos⟩ := hex_v
    have hd : HasDerivAt (fun t : ℝ => φ (x₀ + t • v)) (fderiv ℝ φ x₀ v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hf : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • v) := by
        simpa using (hφ_diff x₀).hasFDerivAt
      exact hf.comp_hasDerivAt 0 h1
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ (x₀ + t • v) := by
      filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hv_pos), self_mem_nhdsWithin]
        with t ht ht0
      have ht_pos : 0 < t := ht0
      simp only [zero_add, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at ht
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (x₀ + (-t) • v) < 0 := by
      have hneg_d : HasDerivAt (fun t : ℝ => φ (x₀ + (-t) • v)) (-(fderiv ℝ φ x₀ v)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x₀ + (-t) • v) (-v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.smul_const v).const_add x₀
        have hf : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (-0 : ℝ) • v) := by
          simpa using (hφ_diff x₀).hasFDerivAt
        have hc := hf.comp_hasDerivAt 0 h1
        rw [map_neg] at hc
        exact hc
      filter_upwards [hneg_d.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_lt_zero.mpr hv_pos)),
        self_mem_nhdsWithin] with t ht ht0
      have ht_pos : 0 < t := ht0
      simp only [zero_add, neg_zero, zero_smul, add_zero, hφ0, sub_zero, smul_eq_mul] at ht
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    obtain ⟨t, hpos_t, hneg_t⟩ := (hev_pos.and hev_neg).exists
    have hnorm_eq : ‖(x₀ + t • v) - x₀‖ = ‖(x₀ + (-t) • v) - x₀‖ := by
      simp [norm_smul]
    have hmem1 : x₀ + t • v ∈ Ω := (hφ_iff _).mpr hpos_t
    have hmem2 : x₀ + (-t) • v ∈ Ω := (hrad _ _ hnorm_eq).mp hmem1
    exact not_lt_of_ge ((hφ_iff _).mp hmem2).le hneg_t
  -- (3) Finitely many radial boundary radii
  have hfin_fr : {r : ℝ | 0 ≤ r ∧ x₀ + WithLp.toLp 2 ![r, 0] ∈ frontier Ω}.Finite := by
    let e₁ : R2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e₂ : R2 := WithLp.toLp 2 ![(0 : ℝ), 1]
    let Z : Set ℝ := {r : ℝ | 0 ≤ r ∧ x₀ + WithLp.toLp 2 ![r, 0] ∈ frontier Ω}
    have hray : ∀ r : ℝ, x₀ + r • e₁ = x₀ + WithLp.toLp 2 ![r, 0] := fun r => by
      congr 1; ext i; fin_cases i <;> simp [e₁]
    -- Show Z is bounded (hence compact since frontier Ω is closed!)
    obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall x₀
    have hZ_sub : Z ⊆ Set.Icc 0 (max R₀ 0) := by
      intro r ⟨hr0, hr_fr⟩
      refine ⟨hr0, ?_⟩
      have hcl : x₀ + WithLp.toLp 2 ![r, 0] ∈ Metric.closedBall x₀ R₀ :=
        (Metric.isClosed_closedBall.closure_subset_iff.mpr hR₀) hr_fr.1
      have hnorm : ‖(x₀ + WithLp.toLp 2 ![r, 0]) - x₀‖ = r := by
        rw [add_sub_cancel_left, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.sqrt_sq hr0]
      have hle : r ≤ R₀ := by rw [Metric.mem_closedBall, dist_eq_norm, hnorm] at hcl; exact hcl
      exact hle.trans (le_max_left R₀ 0)
    have hZ_closed : IsClosed Z := by
      have hc : Continuous (fun r : ℝ => x₀ + WithLp.toLp 2 ![r, 0]) := by
        refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
        fin_cases i <;> [exact continuous_id; exact continuous_const]
      exact isClosed_Ici.inter (isClosed_frontier.preimage hc)
    have hZ_compact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed hZ_sub
    -- Show every r ∈ Z is isolated in Z because fderiv ℝ φ (x₀ + r e₁) e₁ ≠ 0!
    have hisol : ∀ r ∈ Z, ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧ U ∩ Z = {r} := by
      intro r ⟨hr0, hr_fr⟩
      have hr_pos : 0 < r := lt_of_le_of_ne hr0 (fun h0 => hx₀_not_fr (by
        have heq : x₀ + WithLp.toLp 2 ![r, 0] = x₀ := by
          subst h0; ext i; fin_cases i <;> simp
        exact heq ▸ hr_fr))
      set p : R2 := x₀ + r • e₁
      have hp_eq : p = x₀ + WithLp.toLp 2 ![r, 0] := hray r
      have hp_fr : p ∈ frontier Ω := hp_eq ▸ hr_fr
      -- Rotation about x₀ preserves Ω and hence frontier Ω!
      have hrot_fr : ∀ θ : ℝ, x₀ + rot2Equiv θ (r • e₁) ∈ frontier Ω := by
        intro θ
        let T : R2 ≃ₜ R2 :=
          ((Homeomorph.subRight x₀).trans (rot2Equiv θ).toHomeomorph).trans (Homeomorph.addRight x₀)
        have hT_eq : ∀ x : R2, T x = x₀ + rot2Equiv θ (x - x₀) := fun x => by
          simp [T, add_comm]
        have hT_Ω : T ⁻¹' Ω = Ω := by
          ext x; simp only [Set.mem_preimage, hT_eq]
          refine hrad (x₀ + rot2Equiv θ (x - x₀)) x ?_
          rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
        have hfr_pre : T ⁻¹' frontier Ω = frontier (T ⁻¹' Ω) := T.preimage_frontier Ω
        have hp_in : p ∈ T ⁻¹' frontier Ω := by rwa [hfr_pre, hT_Ω]
        simpa [hT_eq, p, add_sub_cancel_left] using hp_in
      -- Circle curve γ(θ) = x₀ + (r cos θ) e₁ + (r sin θ) e₂ lies in frontier Ω, so φ(γ(θ)) = 0!
      have hγ_zero : ∀ θ : ℝ, φ (x₀ + rot2Equiv θ (r • e₁)) = 0 := fun θ =>
        (hφ_fr _ (hrot_fr θ)).1
      have hγ_deriv : HasDerivAt (fun θ : ℝ => x₀ + rot2Equiv θ (r • e₁)) (r • e₂) 0 := by
        have hrew : (fun θ : ℝ => x₀ + rot2Equiv θ (r • e₁)) =
            fun θ => x₀ + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂ := by
          ext θ i
          rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, rot2Equiv_apply]
          fin_cases i <;> (simp [e₁, e₂]; try ring)
        rw [hrew]
        have h1 : HasDerivAt (fun θ : ℝ => (r * Real.cos θ) • e₁) ((r * (-Real.sin 0)) • e₁) 0 :=
          ((Real.hasDerivAt_cos 0).const_mul r).smul_const e₁
        have h2 : HasDerivAt (fun θ : ℝ => (r * Real.sin θ) • e₂) ((r * Real.cos 0) • e₂) 0 :=
          ((Real.hasDerivAt_sin 0).const_mul r).smul_const e₂
        have h3 := HasDerivAt.fun_add (h1.const_add x₀) h2
        simpa using h3
      have hcomp0 : HasDerivAt (fun θ : ℝ => φ (x₀ + rot2Equiv θ (r • e₁)))
          (fderiv ℝ φ p (r • e₂)) 0 := by
        have hp0 : x₀ + rot2Equiv 0 (r • e₁) = p := by
          ext i; rw [PiLp.add_apply, rot2Equiv_apply]; fin_cases i <;> simp [p, e₁]
        have hf : HasFDerivAt φ (fderiv ℝ φ p) (x₀ + rot2Equiv 0 (r • e₁)) := by
          rw [hp0]; exact (hφ_diff p).hasFDerivAt
        exact hf.comp_hasDerivAt 0 hγ_deriv
      have htang0 : fderiv ℝ φ p e₂ = 0 := by
        have hconst0 : HasDerivAt (fun θ : ℝ => φ (x₀ + rot2Equiv θ (r • e₁))) 0 0 := by
          simpa only [hγ_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        have huniq := hcomp0.unique hconst0
        rw [map_smul, smul_eq_mul] at huniq
        exact (mul_eq_zero.mp huniq).resolve_left hr_pos.ne'
      have hrad_ne0 : fderiv ℝ φ p e₁ ≠ 0 := by
        intro h1
        apply (hφ_fr p hp_fr).2
        ext v
        have hv_eq : v = (v 0) • e₁ + (v 1) • e₂ := by
          ext i; fin_cases i <;> simp [e₁, e₂]
        rw [hv_eq, map_add, map_smul, map_smul, h1, htang0, smul_zero, smul_zero, add_zero]
        rfl
      -- Now g(s) = φ(x₀ + s e₁) has g(r) = 0 and g'(r) ≠ 0, so g(s) ≠ 0 for s near r (s ≠ r)!
      have hg_deriv : HasDerivAt (fun s : ℝ => φ (x₀ + s • e₁)) (fderiv ℝ φ p e₁) r := by
        have h1 : HasDerivAt (fun s : ℝ => x₀ + s • e₁) e₁ r := by
          simpa using ((hasDerivAt_id r).smul_const e₁).const_add x₀
        exact (hφ_diff p).hasFDerivAt.comp_hasDerivAt r h1
      have hslope := hg_deriv.tendsto_slope
      have hev_ne0 : ∀ᶠ s in 𝓝[≠] r, φ (x₀ + s • e₁) ≠ 0 := by
        filter_upwards [hslope.eventually (isOpen_ne.mem_nhds hrad_ne0), self_mem_nhdsWithin]
          with s hs hne
        intro hφs0
        rw [slope_def_field, hφs0, (hφ_fr p hp_fr).1, sub_self, zero_div] at hs
        exact hs rfl
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne0
      obtain ⟨δ, hδ_pos, hδ⟩ := hev_ne0
      refine ⟨Metric.ball r δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
      ext s
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs_ball, hs_Z⟩
        by_contra hs_ne
        have hne0 := hδ (Metric.mem_ball.mp hs_ball) hs_ne
        exact hne0 ((hφ_fr _ (hray s ▸ hs_Z.2)).1)
      · rintro rfl
        exact ⟨Metric.mem_ball_self hδ_pos, ⟨hr0, hr_fr⟩⟩
    -- Compact + every point isolated ⇒ finite!
    choose U hU_open hrU hU_inter using fun (r : Z) => hisol r.1 r.2
    have hcov : Z ⊆ ⋃ r : Z, U r := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hrU ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover U hU_open hcov
    have hsub_fin : Z ⊆ (t.image Subtype.val : Set ℝ) := by
      intro x hx
      obtain ⟨r, hrt, hxr⟩ := Set.mem_iUnion₂.mp (ht hx)
      have hx_eq : x = r.1 := by
        have hmem : x ∈ U r ∩ Z := ⟨hxr, hx⟩
        rw [hU_inter r] at hmem
        exact Set.mem_singleton_iff.mp hmem
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hrt, hx_eq.symm⟩)
    exact (t.image Subtype.val).finite_toSet.subset hsub_fin
  exact ⟨hreg, hx₀_not_fr, hfin_fr⟩

/-! ### Area-Preserving Outer-Ring Flow Map & Null-Set / Equivariance Properties -/

/-- Exact 2D area-preserving outward flow on the outer rings $\{ \|x - x_0\| > b \}$
leaving the central disk $\{ \|x - x_0\| \le b \}$ fixed:
$T_{x_0, b, \lambda}(x) = x_0 + \frac{\sqrt{\|x - x_0\|^2 + \lambda}}{\|x - x_0\|} (x - x_0)$
for $\|x - x_0\| > b$, and $x$ otherwise. -/
noncomputable def outerRingFlow (x₀ : R2) (b lam : ℝ) (x : R2) : R2 :=
  if b < ‖x - x₀‖ then
    x₀ + (Real.sqrt (‖x - x₀‖ ^ 2 + lam) / ‖x - x₀‖) • (x - x₀)
  else x

theorem outerRingFlow_zero (x₀ : R2) {b : ℝ} (hb : 0 < b) (x : R2) :
    outerRingFlow x₀ b 0 x = x := by
  unfold outerRingFlow
  split_ifs with h
  · have hpos : 0 < ‖x - x₀‖ := lt_trans hb h
    rw [add_zero, Real.sqrt_sq hpos.le, div_self hpos.ne', one_smul, add_sub_cancel]
  · rfl

theorem outerRingFlow_measurable (x₀ : R2) (b lam : ℝ) :
    Measurable (outerRingFlow x₀ b lam) := by
  unfold outerRingFlow
  refine Measurable.ite (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable)
    ?_ measurable_id
  have hnorm : Measurable (fun x : R2 => ‖x - x₀‖) := (continuous_id.sub continuous_const).norm.measurable
  exact measurable_const.add
    ((((hnorm.pow_const 2).add measurable_const).sqrt.div hnorm).smul (measurable_id.sub measurable_const))

/-- Centered outer-ring flow ($x_0 = 0$) is rotation-equivariant! -/
theorem outerRingFlow_zero_rot (b lam θ : ℝ) (x : R2) :
    outerRingFlow 0 b lam (rot2Equiv θ x) = rot2Equiv θ (outerRingFlow 0 b lam x) := by
  unfold outerRingFlow
  simp only [sub_zero, zero_add, LinearIsometryEquiv.norm_map]
  split_ifs with h
  · rw [map_smul]
  · rfl

/-- Centered outer-ring flow preserves Lebesgue null sets on $\{ \|x\| \le b \} \cup \{ \|x\| > b \}$
for every $\lambda \ge 0$ (via `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`
applied to the smooth explicit inverse $y \mapsto \frac{\sqrt{\|y\|^2 - \lambda}}{\|y\|} y$!). -/
theorem outerRingFlow_zero_preimage_null {b lam : ℝ} (hb : 0 < b) (hlam : 0 ≤ lam)
    {s : Set R2} (hs : volume s = 0) :
    volume (outerRingFlow 0 b lam ⁻¹' s) = 0 := by
  -- Split preimage into {‖x‖ ≤ b} (where map = id) and {‖x‖ > b} (mapped by explicit smooth inverse!)
  have hsplit : outerRingFlow 0 b lam ⁻¹' s ⊆
      (s ∩ {x : R2 | ‖x‖ ≤ b}) ∪
      ((fun y : R2 => (Real.sqrt (‖y‖ ^ 2 - lam) / ‖y‖) • y) '' (s ∩ {y : R2 | Real.sqrt (b ^ 2 + lam) < ‖y‖})) := by
    intro x hx
    by_cases hgt : b < ‖x‖
    · right
      have hx_pos : 0 < ‖x‖ := lt_trans hb hgt
      set y : R2 := outerRingFlow 0 b lam x
      have hy_eq : y = (Real.sqrt (‖x‖ ^ 2 + lam) / ‖x‖) • x := by
        simp [y, outerRingFlow, ite_eq_left hgt]
      have hy_norm : ‖y‖ = Real.sqrt (‖x‖ ^ 2 + lam) := by
        rw [hy_eq, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hx_pos.ne']
      have hy_gt : Real.sqrt (b ^ 2 + lam) < ‖y‖ := by
        rw [hy_norm]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      refine ⟨y, ⟨hx, hy_gt⟩, ?_⟩
      have hy_pos : 0 < ‖y‖ := lt_trans (Real.sqrt_pos.mpr (by positivity)) hy_gt
      have hy_sq : ‖y‖ ^ 2 - lam = ‖x‖ ^ 2 := by
        rw [hy_norm, Real.sq_sqrt (by positivity)]; ring
      dsimp only
      rw [hy_sq, Real.sqrt_sq hx_pos.le, hy_norm, hy_eq, smul_smul]
      have hfac : ‖x‖ / Real.sqrt (‖x‖ ^ 2 + lam) * (Real.sqrt (‖x‖ ^ 2 + lam) / ‖x‖) = 1 := by
        have hsq_pos : 0 < Real.sqrt (‖x‖ ^ 2 + lam) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hx_pos.ne', hsq_pos.ne']
      rw [hfac, one_smul]
    · left
      have hfx : outerRingFlow 0 b lam x = x := by simp [outerRingFlow, ite_eq_right hgt]
      exact ⟨hfx ▸ hx, le_of_not_gt hgt⟩
  refine measure_mono_null hsplit (measure_union_null (measure_mono_null Set.inter_subset_left hs) ?_)
  -- Apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero to the smooth inverse!
  let invF : R2 → R2 := fun y => (Real.sqrt (‖y‖ ^ 2 - lam) / ‖y‖) • y
  let U_out : Set R2 := {y : R2 | Real.sqrt (b ^ 2 + lam) < ‖y‖}
  have hdiff : DifferentiableOn ℝ invF (s ∩ U_out) := by
    intro y ⟨_, hyU⟩
    have hy_gt : Real.sqrt (b ^ 2 + lam) < ‖y‖ := hyU
    have hy_pos : 0 < ‖y‖ := lt_trans (Real.sqrt_pos.mpr (by positivity)) hy_gt
    have hsub_pos : 0 < ‖y‖ ^ 2 - lam := by
      have h1 : b ^ 2 + lam < ‖y‖ ^ 2 := by
        have := pow_lt_pow_left₀ hy_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at this
      nlinarith
    have hd_coord : ∀ i : Fin 2, DifferentiableAt ℝ (fun z : R2 => z i) y := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    have hd_inner : DifferentiableAt ℝ (fun z : R2 => ‖z‖ ^ 2) y := by
      have heq : (fun z : R2 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 := funext fun z => by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      rw [heq]; exact ((hd_coord 0).pow 2).add ((hd_coord 1).pow 2)
    have hd_norm : DifferentiableAt ℝ (fun z : R2 => ‖z‖) y := by
      have heq : (fun z : R2 => ‖z‖) = fun z => (‖z‖ ^ 2) ^ ((1 : ℝ) / 2) := funext fun z => by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]
      rw [heq]
      exact (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl (sq_pos_of_pos hy_pos).ne')).differentiableAt.comp y hd_inner
    have hd_sq : DifferentiableAt ℝ (fun z : R2 => ‖z‖ ^ 2 - lam) y :=
      hd_inner.sub (differentiableAt_const lam)
    have hd_sqrt : DifferentiableAt ℝ (fun z : R2 => Real.sqrt (‖z‖ ^ 2 - lam)) y := by
      have heq : (fun z : R2 => Real.sqrt (‖z‖ ^ 2 - lam)) = fun z => (‖z‖ ^ 2 - lam) ^ ((1 : ℝ) / 2) :=
        funext fun z => Real.sqrt_eq_rpow _
      rw [heq]
      exact (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hsub_pos.ne')).differentiableAt.comp y hd_sq
    have hd_inv : DifferentiableAt ℝ (fun z : R2 => ‖z‖⁻¹) y :=
      (differentiableAt_inv hy_pos.ne').comp y hd_norm
    have hd_div : DifferentiableAt ℝ (fun z : R2 => Real.sqrt (‖z‖ ^ 2 - lam) / ‖z‖) y := by
      have heq : (fun z : R2 => Real.sqrt (‖z‖ ^ 2 - lam) / ‖z‖) =
          fun z => Real.sqrt (‖z‖ ^ 2 - lam) * ‖z‖⁻¹ := funext fun z => div_eq_mul_inv _ _
      rw [heq]; exact hd_sqrt.mul hd_inv
    exact (hd_div.smul differentiableAt_id).differentiableWithinAt
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
    (measure_mono_null Set.inter_subset_left hs)

end AdhesionContactLaw
