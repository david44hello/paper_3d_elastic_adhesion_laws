-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Paper.StretchedPunch
@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Paper.Stretch

noncomputable def axes (s : ℝ) : Fin 3 → ℝ := ![s,s⁻¹,1]

noncomputable def transform (d : Fin 3 → ℝ) (G : SlabMatrix) : SlabMatrix :=
  fun i j => d i * d j * G i j

noncomputable def stretchedC (s : ℝ) (i j k l : Fin 3) :=
  axes s i * axes s j * axes s k * axes s l * symmetricStrainTensor.C i j k l

theorem contraction (s : ℝ) (G : SlabMatrix) :
    (∑ i, ∑ j, ∑ k, ∑ l, stretchedC s i j k l * G i j * G k l) =
      ∑ i, ∑ j, (axes s i * axes s j)^2 * ((G i j + G j i)/2)^2 := by
  norm_num [Fin.sum_univ_three,stretchedC,symmetricStrainTensor]
  ring

theorem axes_lower {s : ℝ} (hs : 1 < s) (i : Fin 3) : s⁻¹ ≤ axes s i := by
  have hl : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs.le
  fin_cases i
  · exact hl.trans hs.le
  · exact le_rfl
  · exact hl

/-- Pushforward of the symmetric-strain tensor under diag(s,1/s,1).
Displacement is transformed as a covector, preserving strain symmetry. -/
noncomputable def tensor {s : ℝ} (hs : 1 < s) : ElasticTensor3D where
  C := stretchedC s
  major_symm := by
    intro i j k l
    unfold stretchedC
    rw [symmetricStrainTensor.major_symm]
    ring
  minor_symm_left := by
    intro i j k l
    unfold stretchedC
    rw [symmetricStrainTensor.minor_symm_left]
    ring
  pos_def := by
    have hp := zero_lt_one.trans hs
    refine ⟨(s⁻¹*s⁻¹)^2,by positivity,fun G => ?_⟩
    rw [contraction,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (axes_lower hs i) (axes_lower hs j)
      (by positivity) ((inv_pos.mpr hp).le.trans (axes_lower hs i))) _

theorem density_transform {s : ℝ} (hs : 1 < s) (G : SlabMatrix) :
    (tensor hs).density G = symmetricStrainTensor.density (transform (axes s) G) := by
  unfold ElasticTensor3D.density
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [tensor,transform,stretchedC]
  ring

/-- Invariance under independent reflections in all three coordinate
planes, and unequal moduli on the first two axes. -/
theorem orthotropic {s : ℝ} (hs : 1 < s) :
    (∀ d : Fin 3 → ℝ, (∀ i, d i ^ 2 = 1) → ∀ G : SlabMatrix,
      (tensor hs).density (transform d G) = (tensor hs).density G) ∧
    (tensor hs).C 1 1 1 1 < (tensor hs).C 0 0 0 0 := by
  constructor
  · intro d hd G
    unfold ElasticTensor3D.density
    simp only [tensor,contraction]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : (transform d G i j + transform d G j i) / 2 = d i * d j * ((G i j + G j i) / 2) := by
      unfold transform
      ring
    simp only [he,mul_pow,hd,one_mul]
  · have h0 := zero_lt_one.trans hs
    have hi : s⁻¹ < s := (inv_le_one_of_one_le₀ hs.le).trans_lt hs
    norm_num [tensor,stretchedC,symmetricStrainTensor,axes]
    gcongr

/-- The two real phases of a horizontal plane wave. The trace of the
normal displacement is a unit cosine. Both tangential traces are free. -/
structure Wave where
  w : Bool → ℝ → Fin 3 → ℝ
  D : Bool → ℝ → Fin 3 → ℝ
  derivative : ∀ t z i, HasDerivAt (fun r => w t r i) (D t z i) z
  square : ∀ t i, MemLp (fun r => w t r i) 2 (volume.restrict (Ioi 0))
  grad : ∀ t i, MemLp (fun r => D t r i) 2 (volume.restrict (Ioi 0))
  top : ∀ t, w t 0 2 = if t then 1 else 0

noncomputable def wavevector (q : R2) : Fin 3 → ℝ := ![q 0,q 1,0]

noncomputable def Wave.G (W : Wave) (q : R2) (t : Bool) (z : ℝ) : SlabMatrix :=
  fun i j => if j = 2 then W.D t z i
    else (if t then 1 else -1) * W.w (!t) z i * wavevector q j

noncomputable def Wave.rescale (W : Wave) (s : ℝ) : Wave where
  w := fun t z i => axes s i * W.w t z i
  D := fun t z i => axes s i * W.D t z i
  derivative := fun t z i => (W.derivative t z i).const_mul _
  square := fun t i => (W.square t i).const_mul _
  grad := fun t i => (W.grad t i).const_mul _
  top := fun t => by simp [axes,W.top]

theorem undo {s : ℝ} (hs : 0 < s) (W : Wave) :
    (W.rescale s⁻¹).rescale s = W := by
  have hd (i : Fin 3) : axes s i * axes s⁻¹ i = 1 := by
    fin_cases i <;> simp [axes,hs.ne']
  cases W with
  | mk w D deriv sq grad top =>
    simp only [Wave.rescale,← mul_assoc,hd,one_mul]

theorem gradient_rule (s : ℝ) (W : Wave) (q : R2) (t : Bool) (z : ℝ) :
    transform (axes s) (W.G q t z) = (W.rescale s).G (A s q) t z := by
  funext i j
  fin_cases j <;> simp [transform,Wave.G,Wave.rescale,wavevector,axes,A] <;> ring

noncomputable def waveCost (T : ElasticTensor3D) (q : R2) (W : Wave) :=
  ∫ z in Ioi (0:ℝ), T.density (W.G q true z) + T.density (W.G q false z)

/-- Twice the minimum energy for unit normal amplitude. The two phases
are added in waveCost, with no averaging factor. -/
noncomputable def impedance (T : ElasticTensor3D) (q : R2) :=
  2 * sInf (Set.range (waveCost T q))

theorem impedance_rule {s : ℝ} (hs : 1 < s) (q : R2) :
    impedance (tensor hs) q = impedance symmetricStrainTensor (A s q) := by
  have he (W : Wave) :
      waveCost (tensor hs) q W = waveCost symmetricStrainTensor (A s q) (W.rescale s) := by
    simp only [waveCost,density_transform,gradient_rule]
  have hr : Set.range (waveCost (tensor hs) q) =
      Set.range (waveCost symmetricStrainTensor (A s q)) := by
    ext y
    constructor
    · rintro ⟨W,rfl⟩
      exact ⟨W.rescale s,(he W).symm⟩
    · rintro ⟨W,rfl⟩
      exact ⟨W.rescale s⁻¹,by rw [he,undo (zero_lt_one.trans hs)]⟩
  rw [impedance,hr,impedance]

/-- The classical isotropic half-space impedance with E-star equal to
one. The diagonal transformation to the crystal is proved above. -/
def IsotropicImpedance : Prop :=
  ∀ q : R2, q ≠ 0 → impedance symmetricStrainTensor q = ‖q‖/2

theorem crystal_symbol (R : IsotropicImpedance) {s : ℝ} (hs : 1 < s)
    (q : R2) (hq : q ≠ 0) : impedance (tensor hs) q = ‖q‖ / γ s q := by
  have hne := A_ne (zero_lt_one.trans hs) hq
  rw [impedance_rule hs,R _ hne,γ,if_neg hq]
  have hn := norm_pos_iff.mpr hq
  field_simp

/-- The area-preserving image of the disk is noncircular. -/
theorem unequal_radii {s : ℝ} (hs : 1 < s) :
    ‖pull s (WithLp.toLp 2 ![s,0])‖ = 1 ∧ ‖pull s (WithLp.toLp 2 ![0,s⁻¹])‖ = 1 ∧
      s⁻¹ < s := by
  have hp := zero_lt_one.trans hs
  refine ⟨?_,?_,(inv_le_one_of_one_le₀ hs.le).trans_lt hs⟩ <;>
    simp [pull,Galin.coords,EuclideanSpace.norm_eq,Fin.sum_univ_two,hp.ne']

end AdhesionContactLaw.Paper.Stretch
