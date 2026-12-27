-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Proofs.GalinAngular
public import AdhesionContactLaw.Proofs.GalinDensity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw

namespace Galin

noncomputable def ray (X Y m l c d t θ : ℝ) : ℝ :=
  disk l c d (X-t*sin θ) (Y+t*cos θ) / √(1-m*cos θ^2)

private lemma disk_meas {α : Type*} [MeasurableSpace α] {U V : α → ℝ}
    (hU : Measurable U) (hV : Measurable V) (l c d : ℝ) :
    Measurable (fun z => disk l c d (U z) (V z)) := by
  unfold disk
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

private lemma flat_nonneg (x y : ℝ) : 0 ≤ disk 1 0 0 x y := by
  unfold disk
  split_ifs <;> simp

private lemma flat_integrable {X Y : ℝ} (h : X^2+Y^2 < 1) (s : ℝ) (hs : |s| = 1) :
    Integrable (fun p : ℝ × ℝ => disk 1 0 0 (X-s*p.1*sin p.2) (Y+s*p.1*cos p.2))
      (volume.prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
  apply (integrable_prod_iff' (disk_meas (by fun_prop) (by fun_prop) _ _ _).aestronglyMeasurable).mpr
  have hf (θ : ℝ) :
      Integrable (fun t => disk 1 0 0 (X-s*t*sin θ) (Y+s*t*cos θ)) volume ∧
      (∫ t, ‖disk 1 0 0 (X-s*t*sin θ) (Y+s*t*cos θ)‖) = Real.pi := by
    simp_rw [Real.norm_of_nonneg (flat_nonneg _ _)]
    have ht := chord h θ 1 0 0
    rcases eq_or_eq_neg_of_abs_eq (show |s| = |(1:ℝ)| by simpa using hs) with rfl|rfl
    · simpa using ht
    · let f := fun t => disk 1 0 0 (X-t*sin θ) (Y+t*cos θ)
      have hi : Integrable (fun t => f (-t)) volume := (show Integrable f volume from ht.1).comp_neg
      have he : (∫ t, f (-t)) = Real.pi := by
        rw [integral_neg_eq_self]
        simpa [f] using ht.2
      simpa [f] using And.intro hi he
  refine ⟨Eventually.of_forall fun θ => (hf θ).1, ?_⟩
  simp_rw [fun θ => (hf θ).2]
  exact integrableOn_const (by simp [Real.volume_Ioo])

private lemma ray_integrable {X Y m : ℝ} (h : X^2+Y^2 < 1) (hm : 0 ≤ m) (hm1 : m < 1)
    (l c d s : ℝ) (hs : |s| = 1) :
    Integrable (fun p : ℝ × ℝ => ray X Y m l c d (s*p.1) p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
  let C := |l| + 3*|c| + |d|
  have hC : 0 ≤ C := by unfold C; positivity
  have hint := flat_integrable h s hs
  have hle : (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) ≤
      volume.prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict]
    have hr : volume.prod (volume.restrict (Ioo (-Real.pi) Real.pi)) =
        ((volume:Measure ℝ).prod volume).restrict (univ ×ˢ Ioo (-Real.pi) Real.pi) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [hr]
    exact Measure.restrict_mono (Set.prod_mono (subset_univ _) (Subset.refl _)) le_rfl
  refine ((hint.mono_measure hle).const_mul (C/√(1-m))).mono' ?_ ?_
  · unfold ray
    apply Measurable.aestronglyMeasurable
    exact (disk_meas (by fun_prop) (by fun_prop) l c d).div (by fun_prop)
  filter_upwards with p
  let x := X-s*p.1*sin p.2
  let y := Y+s*p.1*cos p.2
  have hbase : 0 < √(1-m) := Real.sqrt_pos.mpr (by linarith)
  have hden : √(1-m) ≤ √(1-m*cos p.2^2) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.cos_sq_le_one p.2])
  change ‖disk l c d x y / √(1-m*cos p.2^2)‖ ≤ C/√(1-m)*disk 1 0 0 x y
  rw [Real.norm_eq_abs, abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdisk : |disk l c d x y| ≤ C*disk 1 0 0 x y := by
    unfold disk
    split_ifs with hp
    · simp only [mul_zero,zero_mul,add_zero,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h₁ : |x^2+y^2-2/3| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
      have h₂ : |x^2-y^2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
        exact mul_le_of_le_one_right (by positivity) h₁
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) h₂
    · simp
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hdisk (Real.sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hC (flat_nonneg _ _)) hbase hden)

noncomputable def planeIntegrand (X Y g l c d : ℝ) (p : ℝ × ℝ) :=
  disk l c d (X-p.2) (Y+p.1) / √(p.2^2 + g^2*p.1^2)

private theorem half_plane {X Y g : ℝ} (h : X^2+Y^2 < 1) (hg : 0 < g) (hg1 : g ≤ 1)
    (l c d s : ℝ) (hs : |s| = 1) :
    let line := fun θ => ∫ t in Ioi (0:ℝ), ray X Y (1-g^2) l c d (s*t) θ
    IntegrableOn line (Ioo (-Real.pi) Real.pi) ∧
      (∫ p : ℝ × ℝ, planeIntegrand X Y g l c d (s*p.1,s*p.2)) =
        ∫ θ in Ioo (-Real.pi) Real.pi, line θ := by
  intro line
  have hr := ray_integrable h (show 0 ≤ 1-g^2 by nlinarith) (by nlinarith) l c d s hs
  refine ⟨hr.integral_prod_right,?_⟩
  rw [← integral_comp_polarCoord_symm, polarCoord_target,Measure.volume_eq_prod]
  unfold line
  rw [← integral_prod_symm _ hr, Measure.prod_restrict]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  have ht : 0 < p.1 := hp.1
  have hs2 : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have heq : (s*(p.1*sin p.2))^2 + g^2*(s*(p.1*cos p.2))^2 =
      p.1^2 * (1-(1-g^2)*cos p.2^2) := by
    simp only [mul_pow,hs2,one_mul]
    linear_combination p.1^2 * Real.sin_sq_add_cos_sq p.2
  simp only [planeIntegrand,polarCoord_symm_apply,ray,smul_eq_mul]
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  simp only [mul_assoc,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem plane_integral {X Y g : ℝ} (h : X^2+Y^2 < 1) (hg : 0 < g) (hg1 : g ≤ 1)
    (l c d : ℝ) :
    (∫ p : ℝ × ℝ, planeIntegrand X Y g l c d p) =
      (Real.pi/4)*tracePoly (1-g^2) l c d X Y := by
  let m := 1-g^2
  let f := ray X Y m l c d
  let F := planeIntegrand X Y g l c d
  have hplus := half_plane h hg hg1 l c d 1 (by norm_num)
  have hminus := half_plane h hg hg1 l c d (-1) (by norm_num)
  have h₁ : (∫ θ in Ioo (-Real.pi) Real.pi, ∫ t in Ioi (0:ℝ), f (1*t) θ) =
      ∫ p, F p := by simpa only [one_mul,Prod.mk.eta,F,f,m] using hplus.2.symm
  have h₂ : (∫ θ in Ioo (-Real.pi) Real.pi, ∫ t in Ioi (0:ℝ), f (-1*t) θ) =
      ∫ p, F p := by
    rw [← integral_neg_eq_self F volume]
    change _ = ∫ p : ℝ × ℝ, F (-p.1,-p.2)
    simpa only [neg_one_mul,F,f,m] using hminus.2.symm
  have hsum (θ : ℝ) :
      (∫ t in Ioi (0:ℝ), f (1*t) θ) + (∫ t in Ioi (0:ℝ), f (-1*t) θ) =
        Real.pi * chordWeight m l c d X Y θ := by
    have hi : Integrable (fun t => f t θ) volume :=
      (chord h θ l c d).1.div_const _
    have hsplit := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi
    rw [compl_Ioi] at hsplit
    simp only [one_mul, neg_one_mul]
    rw [integral_comp_neg_Ioi 0 (fun t => f t θ),neg_zero,hsplit]
    unfold f ray
    rw [integral_div,(chord h θ l c d).2]
    unfold chordWeight
    ring
  have htot : (∫ θ in Ioo (-Real.pi) Real.pi,
        (∫ t in Ioi (0:ℝ), f (1*t) θ) + (∫ t in Ioi (0:ℝ), f (-1*t) θ)) =
      (∫ p, F p) + (∫ p, F p) := by
    rw [integral_add hplus.1 hminus.1,h₁,h₂]
  simp_rw [hsum] at htot
  rw [integral_const_mul] at htot
  have he := chord_integral (show 0 ≤ m by unfold m; nlinarith)
    (by unfold m; nlinarith) l c d X Y
  change (∫ p, F p) = (Real.pi/4)*tracePoly m l c d X Y
  rw [← he]
  linarith

end Galin
end AdhesionContactLaw
