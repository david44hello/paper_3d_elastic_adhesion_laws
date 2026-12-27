-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AdhesionContactLaw.Defs.TraceEnergy
public import AdhesionContactLaw.Proofs.GalinDensity

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace AdhesionContactLaw.Galin

private theorem radial_measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s : Set ℝ} (hs : MeasurableSet s) (hm : volume.real (Ioi 0 ∩ s) = 1) :
    volume {x : R2 | (x 0/a)^2+(x 1/b)^2 ∈ s} = ENNReal.ofReal (Real.pi*a*b) := by
  let Ω := {x : R2 | (x 0/a)^2+(x 1/b)^2 ∈ s}
  have hΩ : MeasurableSet Ω :=
    (by fun_prop : Measurable (fun x : R2 => (x 0/a)^2+(x 1/b)^2)) hs
  have h : (∫ z in Ioi (0:ℝ), s.indicator (1 : ℝ → ℝ) z) = 1 := by
    rw [integral_indicator_one hs,measureReal_def,Measure.restrict_apply hs,inter_comm]
    exact hm
  have hi := integral_comp_diag_div_R2 ha hb (fun x : R2 => s.indicator 1 (‖x‖^2) : R2 → ℝ)
  rw [integral_radial_sq_R2 (s.indicator 1),h,smul_eq_mul,mul_one] at hi
  have hr : volume.real Ω = Real.pi*a*b := by
    rw [← integral_indicator_one hΩ]
    refine Eq.trans ?_ (hi.trans (by ring))
    apply integral_congr_ae
    filter_upwards with x
    change Ω.indicator (1 : R2 → ℝ) x = s.indicator (1 : ℝ → ℝ) (‖coords a b x‖^2)
    rw [coords_sq]
    simp [Ω,Set.indicator]
  have hf : volume Ω ≠ ⊤ := by
    intro hh
    rw [measureReal_def,hh,ENNReal.toReal_top] at hr
    exact (by positivity : 0 < Real.pi*a*b).ne hr
  rw [← hr,measureReal_def,ENNReal.ofReal_toReal hf]

theorem closed_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (closedEllipse a b) = ENNReal.ofReal (Real.pi*a*b) := by
  apply radial_measure ha hb measurableSet_Iic
  simp [Ioi_inter_Iic,measureReal_def]

theorem open_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume (openEllipse a b) = ENNReal.ofReal (Real.pi*a*b) := by
  apply radial_measure ha hb measurableSet_Iio
  simp [Ioi_inter_Iio,measureReal_def]

theorem same_trace {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.restrict (closedEllipse a b) = volume.restrict (openEllipse a b) := by
  apply Measure.restrict_congr_set
  symm
  have hsub : openEllipse a b ⊆ closedEllipse a b := by
    intro x hx
    change (x 0/a)^2+(x 1/b)^2 ≤ 1
    exact le_of_lt hx
  apply ae_eq_of_subset_of_measure_ge hsub
  · rw [closed_area ha hb,open_area ha hb]
  · exact (measurableSet_lt (by fun_prop : Measurable (fun x : R2 => (x 0/a)^2+(x 1/b)^2))
      measurable_const).nullMeasurableSet
  · rw [closed_area ha hb]
    exact ENNReal.ofReal_ne_top

end AdhesionContactLaw.Galin
