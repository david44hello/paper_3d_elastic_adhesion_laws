-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import AdhesionContactLaw.Proofs.AiryModes
@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace AdhesionContactLaw
namespace LayerMode

/-- The depth variable is |q| times physical depth. In coordinates along
q, take horizontal displacement X sin and vertical displacement W cos.
X, W' and X' - W are the two normal strains and twice the shear strain
after removing |q|. The transverse component decouples. -/
structure Path where
  X : ℝ → ℝ
  W : ℝ → ℝ
  DX : ℝ → ℝ
  DW : ℝ → ℝ
  hx : ∀ z, HasDerivAt X (DX z) z
  hw : ∀ z, HasDerivAt W (DW z) z
  hdx : Continuous DX
  hdw : Continuous DW

/-- Bonding fixes both displacements. A frictionless base fixes only W.
At ν = 1/2 the vanishing trace of strain is imposed exactly. -/
def Allowed (bond : Bool) (κ ξ : ℝ) (v : Path) : Prop :=
  v.W 0 = 1 ∧ v.W ξ = 0 ∧ (bond = true → v.X ξ = 0) ∧
  (κ = 1 → ∀ z ∈ Icc 0 ξ, v.X z + v.DW z = 0)

noncomputable def m (κ : ℝ) := (κ+1)/4
noncomputable def bulk (κ : ℝ) := (κ-1)/2

/-- The isotropic strain energy divided by one quarter of E-star, in the longitudinal
plane. Here m = 1-ν and bulk = 1-2ν. Division by zero drops the
volumetric term when the trace is constrained to be zero. -/
noncomputable def density (κ x y s : ℝ) :=
  m κ * ((x-y)^2 + s^2) + m κ / bulk κ * (x+y)^2

noncomputable def strain (κ : ℝ) (v : Path) (z : ℝ) :=
  density κ (v.X z) (v.DW z) (v.DX z - v.W z)

noncomputable def action (κ ξ : ℝ) (v : Path) :=
  ∫ z in (0:ℝ)..ξ, strain κ v z

noncomputable def work (a b : ℝ) (v : Path) (z : ℝ) :=
  airyDD a b z * v.X z - airy a b z * v.DW z + airyD a b z * (v.DX z - v.W z)

theorem Path.cx (v : Path) : Continuous v.X := continuous_iff_continuousAt.mpr
  fun z => (v.hx z).continuousAt

theorem Path.cw (v : Path) : Continuous v.W := continuous_iff_continuousAt.mpr
  fun z => (v.hw z).continuousAt

theorem strain_continuous (κ : ℝ) (v : Path) : Continuous (strain κ v) := by
  have := v.cx
  have := v.cw
  have := v.hdx
  have := v.hdw
  unfold strain density
  fun_prop

theorem work_continuous (a b : ℝ) (v : Path) : Continuous (work a b v) := by
  have := v.cx
  have := v.cw
  have := v.hdx
  have := v.hdw
  unfold work airy airyD airyDD
  fun_prop

/-- Integrated virtual work for a top unit pressure, proved by
differentiating the traction-displacement pairing. -/
theorem work_one {a b ξ κ : ℝ} {bond : Bool} {v : Path} (hv : Allowed bond κ ξ v)
    (hs : bond = false → airyD a b ξ = 0) :
    (∫ z in (0:ℝ)..ξ, work a b v z) = 1 := by
  let F := fun z => airyD a b z * v.X z - airy a b z * v.W z
  have hd (z : ℝ) : HasDerivAt F (work a b v z) z := by
    obtain ⟨_,_,_,h,h',_,_⟩ := airy_mode a b z
    convert (h'.mul (v.hx z)).sub (h.mul (v.hw z)) using 1
    unfold work
    ring
  have hz : airyD a b ξ * v.X ξ = 0 := by
    cases bond
    · rw [hs rfl,zero_mul]
    · rw [hv.2.2.1 rfl,mul_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    ((work_continuous a b v).intervalIntegrable _ _)]
  unfold F
  rw [hz,hv.2.1,hv.1,(airy_mode a b 0).1,(airy_mode a b 0).2.1]
  ring

/-- Normalized displacement of the pressure mode, with c = p/(1-ν).
The free top shear follows from A'(0) = 0. -/
noncomputable def response (κ a b c : ℝ) : Path where
  X := fun z => c * (m κ * airyDD a b z + (1-m κ)*airy a b z)
  W := fun z => c * (m κ * airyDDD a b z - (1+m κ)*airyD a b z)
  DX := fun z => c * (m κ * airyDDD a b z + (1-m κ)*airyD a b z)
  DW := fun z => c * (-m κ * airy a b z - (1-m κ)*airyDD a b z)
  hx := by
    intro z
    obtain ⟨_,_,_,h,_,h'',_⟩ := airy_mode a b z
    exact ((h''.const_mul _).add (h.const_mul _)).const_mul _
  hw := by
    intro z
    obtain ⟨_,_,_,_,h',_,h'''⟩ := airy_mode a b z
    convert ((h'''.const_mul (m κ)).sub (h'.const_mul (1+m κ))).const_mul c using 1
    ring
  hdx := by unfold airyD airyDDD; fun_prop
  hdw := by unfold airy airyDD; fun_prop

def Base (bond : Bool) (κ a b ξ : ℝ) : Prop :=
  if bond then
    (κ + 1) * airyDD a b ξ + (3 - κ) * airy a b ξ = 0 ∧
    (κ + 1) * airyDDD a b ξ - (κ + 5) * airyD a b ξ = 0
  else airyD a b ξ = 0 ∧ airyDDD a b ξ = 0

theorem response_allowed {bond : Bool} {κ a b ξ c : ℝ} (hbase : Base bond κ a b ξ)
    (hscale : 2 * m κ * a * c = 1) : Allowed bond κ ξ (response κ a b c) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [response,(airy_mode a b 0).2.2.1,(airy_mode a b 0).2.1]
    linarith
  · simp only [response]
    cases bond
    · simp only [Base,Bool.false_eq_true,ite_false] at hbase
      rw [hbase.1,hbase.2]
      ring
    · simp only [Base,ite_true] at hbase
      unfold m
      linear_combination (c / 4) * hbase.2
  · intro hb
    subst bond
    simp only [Base,ite_true] at hbase
    simp only [response,m]
    linear_combination (c / 4) * hbase.1
  · intro hk z _
    subst κ
    simp only [response,m]
    ring

theorem density_nn {κ : ℝ} (hk : 1 ≤ κ) (x y s : ℝ) : 0 ≤ density κ x y s := by
  have hm : 0 ≤ m κ := by unfold m; linarith
  have hd : 0 ≤ bulk κ := by unfold bulk; linarith
  unfold density
  positivity

/-- Polarization of the plane-strain density against the Airy solution.
In the incompressible case the pressure part does no work. -/
theorem stress_pair {κ : ℝ} (a b c z x y s : ℝ) (hvol : κ = 1 → x + y = 0) :
    let u := response κ a b c
    m κ * ((u.X z - u.DW z)*(x-y) + (u.DX z-u.W z)*s) +
      m κ / bulk κ * (u.X z+u.DW z)*(x+y) =
      2 * (m κ*c) * (airyDD a b z*x - airy a b z*y + airyD a b z*s) := by
  intro u
  have h1 : u.X z-u.DW z = c*(airyDD a b z+airy a b z) := by simp only [u,response]; ring
  have h2 : u.DX z-u.W z = 2*c*airyD a b z := by simp only [u,response]; ring
  have h3 : u.X z+u.DW z = bulk κ * (c*(airyDD a b z-airy a b z)) := by
    simp only [u,response,bulk,m]
    ring
  rw [h1,h2,h3]
  by_cases hk : κ = 1
  · rw [hvol hk]
    have he : y = -x := by linarith [hvol hk]
    rw [he]
    ring
  · have hn : bulk κ ≠ 0 := by unfold bulk; exact div_ne_zero (sub_ne_zero.mpr hk) (by norm_num)
    rw [← mul_assoc (m κ / bulk κ), div_mul_cancel₀ _ hn]
    ring

theorem stress_strain {bond : Bool} {κ a b ξ c : ℝ} {z : ℝ} (hz : z ∈ Icc 0 ξ)
    (hv : Allowed bond κ ξ (response κ a b c)) :
    strain κ (response κ a b c) z = 2 * (m κ*c) * work a b (response κ a b c) z := by
  let u := response κ a b c
  have he := stress_pair (κ := κ) a b c z (u.X z) (u.DW z) (u.DX z-u.W z)
    (fun hk => hv.2.2.2 hk z hz)
  simp only [strain,density,work,pow_two,mul_assoc] at *
  exact he

theorem lower {bond : Bool} {κ a b ξ c : ℝ} (hk : 1 ≤ κ)
    {z : ℝ} (hz : z ∈ Icc 0 ξ) {v : Path} (hv : Allowed bond κ ξ v)
    (hu : Allowed bond κ ξ (response κ a b c)) :
    4 * (m κ*c) * work a b v z - strain κ (response κ a b c) z ≤ strain κ v z := by
  let u := response κ a b c
  have he := stress_pair (κ := κ) a b c z (v.X z) (v.DW z) (v.DX z-v.W z)
    (fun h => hv.2.2.2 h z hz)
  have h0 := density_nn hk (v.X z - u.X z) (v.DW z - u.DW z)
    ((v.DX z-v.W z) - (u.DX z-u.W z))
  change 4 * (m κ*c) * work a b v z - strain κ u z ≤ strain κ v z
  unfold work strain density at *
  dsimp only at he
  linarith

def values (bond : Bool) (κ ξ : ℝ) : Set ℝ :=
  {e | ∃ v, Allowed bond κ ξ v ∧ e = action κ ξ v}

theorem action_nn {bond : Bool} {κ ξ e : ℝ} (hk : 1 ≤ κ) (hξ : 0 < ξ)
    (he : e ∈ values bond κ ξ) : 0 ≤ e := by
  obtain ⟨v,_,rfl⟩ := he
  exact intervalIntegral.integral_nonneg hξ.le fun _ _ => density_nn hk _ _ _

theorem action_least {bond : Bool} {κ ξ a b : ℝ} (hk : 1 ≤ κ) (hξ : 0 < ξ)
    (ha : 0 < a) (hbase : Base bond κ a b ξ) :
    IsLeast (values bond κ ξ) (2 / airyDDD a b 0) := by
  let c := (2 * m κ * a)⁻¹
  have hm : 0 < m κ := by unfold m; linarith
  have hsc : 2 * m κ * a * c = 1 := mul_inv_cancel₀ (by positivity)
  let u := response κ a b c
  have hu : Allowed bond κ ξ u := response_allowed hbase hsc
  have hshear : bond = false → airyD a b ξ = 0 := by
    intro h
    subst bond
    exact hbase.1
  have he : action κ ξ u = 2 * (m κ*c) := by
    unfold action
    calc
      _ = ∫ z in (0:ℝ)..ξ, 2 * (m κ*c) * work a b u z := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hξ.le]
        exact fun _ hz => stress_strain hz hu
      _ = _ := by rw [intervalIntegral.integral_const_mul,work_one hu hshear,mul_one]
  have hu' : 2 / airyDDD a b 0 = action κ ξ u := by
    rw [he,(airy_mode a b 0).2.2.1]
    unfold c
    field_simp
  rw [hu']
  refine ⟨⟨u,hu,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hi := (strain_continuous κ u).intervalIntegrable (μ := volume) 0 ξ
  have hw := ((work_continuous a b v).intervalIntegrable (μ := volume) 0 ξ).const_mul (4 * (m κ*c))
  have hle := intervalIntegral.integral_mono_on hξ.le (hw.sub hi)
    ((strain_continuous κ v).intervalIntegrable 0 ξ) (fun _ hz => lower hk hz hv hu)
  rw [intervalIntegral.integral_sub hw hi,intervalIntegral.integral_const_mul,work_one hv hshear] at hle
  change 4*(m κ*c)*1 - action κ ξ u ≤ action κ ξ v at hle
  linarith

end LayerMode
end AdhesionContactLaw
