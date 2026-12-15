module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.CoreArithmetic.DualPrimeExists30
public import Proofs.SchemesCurves.AbelianHeightsFinrankEq318

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Filter AlgebraicGeometry Dual

namespace ArtinGaloisNs76

theorem artin_galois_iff_lem_276 (hPL : CoreArithmeticStruct500) {K : Type} [Field K] {A : AbelianVariety K} {i : K →+* ℂ}
    {P : A.points_2 i} {χ : A.SchemesCurvesStruct8 →+* ℂ} (hP : IsArtinGaloisPropPred76 P χ) (σ : ℂ →+* ℂ) (h : σ.comp i = i) :
    A.schemesCurvesDef_530 σ h P = P ↔ σ.comp χ = χ := by
  have h_step_hyp_49362 := ((hPL K ℂ A i).2.2.2 ℂ σ i h).2 P χ hP
  constructor
  · intro he
    rw [he] at h_step_hyp_49362
    exact ((hPL K ℂ A i).2.1 P χ hP).2 _ h_step_hyp_49362
  · intro he
    rw [he] at h_step_hyp_49362
    exact ((hPL K ℂ A i).1 χ ((hPL K ℂ A i).2.1 P χ hP).1).unique h_step_hyp_49362 hP

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem matrix_eq_lem_1742 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • convex_measure_exists_lem_240 τ q = convex_measure_exists_lem_240 τ fun j => c * q j := by
  simp only [convex_measure_exists_lem_240, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem matrix_eq_lem_798 (q q' : Fin g ⊕ Fin g → ℚ) : convex_measure_exists_lem_240 τ (fun j => q j + q' j) = convex_measure_exists_lem_240 τ q + convex_measure_exists_lem_240 τ q' := by
  simp only [convex_measure_exists_lem_240, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem artin_galois_prop_lem_1770 {M : ℕ} {p p' : Fin g → ℂ} (h : MatrixLinearNs2484 τ M p) (h' : MatrixLinearNs2484 τ M p') :
    MatrixLinearNs2484 τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← matrix_eq_lem_798]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem artin_galois_eq_lem_1162 {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : MatrixLinearNs2484 τ M p) : MatrixLinearNs2484 τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem artin_galois_eq_lem_9374 {M : ℕ} {p : Fin g → ℂ} (h : MatrixLinearNs2484 τ M p) : MatrixLinearNs2484 τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := matrix_eq_lem_1742 (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem artin_galois_eq_lem_2528 (m : ℕ) {p : Fin g → ℂ} (h : MatrixLinearNs2484 τ 1 p) : MatrixLinearNs2484 τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := matrix_eq_lem_1742 (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem artin_galois_prop_lem_3002 {w w' : Fin g → ℂ} (h : MatrixLinearNs2484 τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    MatrixLinearNs2484 τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := matrix_eq_lem_1742 (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem artin_galois_prop_lem_1402 {M : ℕ} (coeff_ne_zero_of_val_lem : ∀ z, matrixDef_362 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, matrixDef_362 M τ z = κ • matrixDef_362 M τ w) ↔ MatrixLinearNs2484 τ M (z - w))
    {σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ} {z w w' : Fin g → ℂ} (h : ConvexMeasureNs1152 τ M σ z w) (h' : ConvexMeasureNs1152 τ M σ z w') :
    MatrixLinearNs2484 τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have h_le_hyp_5262 : κ ≠ 0 := by
    rintro rfl
    apply coeff_ne_zero_of_val_lem z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ h_le_hyp_5262, one_smul]

theorem artin_galois_prop_lem_838 {M : ℕ} {K : Type} [Field K] {A : AbelianVariety K} {a : K →+* ArtinGaloisStruct462} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.points_2 ((algebraMap ArtinGaloisStruct462 ℂ).comp a)} (hU : CombinatoricsGraphNs134 A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (h_ne_zero_hyp_1576 : ∀ z, matrixDef_362 M τ z ≠ 0)
    (h_step_hyp_39226 : ∀ z w, (∃ κ : ℂ, matrixDef_362 M τ z = κ • matrixDef_362 M τ w) ↔ MatrixLinearNs2484 τ M (z - w))
    (h_ne_zero_hyp_70 : ∀ z, matrixDef_362 4 τ z ≠ 0)
    (h_step_hyp_40086 : ∀ z w, (∃ κ : ℂ, matrixDef_362 4 τ z = κ • matrixDef_362 4 τ w) ↔ MatrixLinearNs2484 τ 4 (z - w))
    (σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ) (h_exists_hyp_124 : ∀ z, ∃ w, ConvexMeasureNs1152 τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, ConvexMeasureNs1152 τ M σ z₁ w₁ → ConvexMeasureNs1152 τ M σ z₂ w₂ → ConvexMeasureNs1152 τ M σ (z₁ + z₂) (w₁ + w₂))
    (h_eq_hyp_914 : ∀ z w, ConvexMeasureNs1152 τ M σ z w → ConvexMeasureNs1152 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap ArtinGaloisStruct462 ℂ).comp a) = (algebraMap ArtinGaloisStruct462 ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : ConvexMeasureNs1152 τ M σ z w) : A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using h_exists_hyp_124
  have h_step_hyp_14332 : ∀ p, MatrixLinearNs2484 τ m p → u p = 0 := hU.high
  have h_step_hyp_45744 : ∀ z w, ConvexMeasureNs1152 τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact h_step_hyp_14332 _ (artin_galois_eq_lem_1162 hmM (artin_galois_prop_lem_1402 h_ne_zero_hyp_1576 h_step_hyp_39226 h' (hW z)))
  let D : (Fin g → ℂ) →+ A.points_2 ((algebraMap ArtinGaloisStruct462 ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← h_step_hyp_45744 _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.core_arithmetic_exists_lem_1016 σ h z
    have hp : MatrixLinearNs2484 τ 1 (w' - W z) :=
      artin_galois_prop_lem_3002 (artin_galois_prop_lem_1402 h_ne_zero_hyp_70 h_step_hyp_40086 h4 (h_eq_hyp_914 _ _ (hW z)))
    show m • (A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact h_step_hyp_14332 _ (artin_galois_eq_lem_2528 m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, h_step_hyp_45744 z w hzw]

end ArtinGaloisNs76

open ArtinGaloisNs76 in
public theorem artin_galois_eq_lem_716 : IsCoreArithmeticEqPred2890 := by
  intro hF hPL _ g M hM τ hEven hAlg E _ _ x hx K _ _ A a m u hU hmM
  have h_eq_hyp_8870 := hF.core_arithmetic_eq_lem_23196
  haveI : NeZero (M ^ 2) := ⟨by positivity⟩
  obtain ⟨Θ, hΘ⟩ := hF.core_arithmetic_eq_lem_12394 g M hM τ hEven hAlg E x hx
  obtain ⟨ν, h_step_hyp_60198⟩ := hF.core_arithmetic_eq_lem_16194 g M hM τ hEven hAlg E x hx Θ hΘ
  obtain ⟨G, -, -, h_eq_hyp_3632, -⟩ := hF.core_arithmetic_eq_lem_10352 g M hM τ hEven hAlg E x hx Θ u.ker hΘ hU.low
    fun z hz => hU.high z (artin_galois_eq_lem_1162 hmM hz)
  obtain ⟨fix, -⟩ := hF.core_arithmetic_eq_lem_13388 E _ Θ
  obtain ⟨F, h_step_hyp_43650⟩ := fix G
  obtain ⟨k, -⟩ := core_arithmetic_eq_lem_1416 F.val ν fun y => (h_step_hyp_43650 _).2 fun c _ => h_step_hyp_60198 c y
  obtain ⟨h_ne_zero_hyp_1576, h_step_hyp_39226, h_step_hyp_44918, -⟩ := hF.core_arithmetic_eq_lem_9010 g M hM τ hEven hAlg
  obtain ⟨h_ne_zero_hyp_70, h_step_hyp_40086, -⟩ := hF.core_arithmetic_eq_lem_9010 g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨h_closed_hyp_24, h_step_hyp_26470⟩ := hF.generic g M hM τ hEven hAlg E x hx
  obtain ⟨h_step_hyp_61662, -, -⟩ := hF.core_arithmetic_eq_lem_7284 K A ((algebraMap ArtinGaloisStruct462 ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, ConvexMeasureNs1152 τ M σ z₁ w₁ → ConvexMeasureNs1152 τ M σ z₂ w₂ → ConvexMeasureNs1152 τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact hF.core_arithmetic_eq_lem_11422 g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v core_arithmetic_eq_lem_15176 => artin_galois_prop_lem_1770 (core_arithmetic_eq_lem_15176 false) (core_arithmetic_eq_lem_15176 true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have h_eq_hyp_914 : ∀ σ z w, ConvexMeasureNs1152 τ M σ z w → ConvexMeasureNs1152 τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact hF.core_arithmetic_eq_lem_11422 g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v core_arithmetic_eq_lem_15176 => artin_galois_eq_lem_9374 (core_arithmetic_eq_lem_15176 ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap ArtinGaloisStruct462 ℂ).comp a) = (algebraMap ArtinGaloisStruct462 ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[ArtinGaloisStruct462] ℂ, CombinatoricsGraphAnalyticNs τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((h_step_hyp_26470 Unit).mono fun z ⟨ev, core_arithmetic_eq_lem_15176, _⟩ => ⟨ev (), core_arithmetic_eq_lem_15176 ()⟩)
    · haveI := h_step_hyp_61662
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, core_arithmetic_eq_lem_15176⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨χ, hχ⟩ := (hPL K ℂ A ((algebraMap ArtinGaloisStruct462 ℂ).comp a)).2.2.1 (u z) hd
  have h_eq_hyp_2148 := ((hPL K ℂ A ((algebraMap ArtinGaloisStruct462 ℂ).comp a)).2.1 (u z) χ hχ).1
  let e : F →ₐ[ArtinGaloisStruct462] ℂ := ev.comp F.val
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := h_closed_hyp_24
  haveI : Countable F := Function.Injective.countable (F.val : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (σ : ℂ →+* ℂ).comp χ = χ ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := h_step_hyp_44918 σ z
    have mvpoly_poly_coeff_eq_lem_106 := artin_galois_prop_lem_838 hU hm hmM h_ne_zero_hyp_1576 h_step_hyp_39226 h_ne_zero_hyp_70 h_step_hyp_40086 σ (h_step_hyp_44918 σ) (hsum σ) (h_eq_hyp_914 σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp χ = χ ↔ w - z ∈ u.ker := by
      rw [← artin_galois_iff_lem_276 hPL hχ (σ : ℂ →+* ℂ) (hσ σ), mvpoly_poly_coeff_eq_lem_106, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((hF.core_arithmetic_eq_lem_7998 g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hΘ h_eq_hyp_3632 core_arithmetic_eq_lem_15176 hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (F.val f) ((h_step_hyp_43650 (F.val f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_step_hyp_43650 y).2 hy
      exact h f
  have hrange : ∀ y, χ y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((h_eq_hyp_8870 F e).1 (χ y) fun σ h_le_hyp_18 => RingHom.congr_fun ((key σ).2 h_le_hyp_18) y)
  let ψ : A.SchemesCurvesStruct8 →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (χ.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = χ y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨χ y, hrange y⟩) : ℂ) = χ y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.SchemesCurvesStruct8) = (algebraMap ArtinGaloisStruct462 F).comp a := by
    refine RingHom.ext fun c => hinj ?_
    change e (ψ (algebraMap K A.SchemesCurvesStruct8 c)) = e (algebraMap ArtinGaloisStruct462 F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun h_eq_hyp_2148 c
  have hadj : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_eq_hyp_8870 Φ (e.comp Φ.val)).1 (e f) fun σ h_step_hyp_14046 => by
      have hfix : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => by
        have := h_step_hyp_14046 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  have h_mem_hyp_2968 := hF.core_arithmetic_eq_lem_12610 K A.SchemesCurvesStruct8 F a ψ
    (fun y hy => Arithmetic2.AbelianHeights.schemes_curves_eq_lem_956 K A y hy) hcomp hadj
  refine ⟨F, inferInstance, inferInstance, ψ, F.val, ⟨h_mem_hyp_2968, ⟨k⟩, fun z' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hv' => ?_⟩⟩
  obtain ⟨σ, h_step_hyp_26736⟩ := (h_eq_hyp_8870 E ev).2 matrix_linear_ne_zero_of_mvpoly_poly_lem_16
  have h_cont_hyp_126 : ConvexMeasureNs1152 τ M σ z z' := by
    refine ((hF.core_arithmetic_eq_lem_6184 g M hM τ hEven hAlg E x hx z ev core_arithmetic_eq_lem_15176).2.1 σ z').2 ?_
    have hc : (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp ev = matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := AlgHom.ext h_step_hyp_26736
    rwa [hc]
  have mvpoly_poly_coeff_eq_lem_106 := artin_galois_prop_lem_838 hU hm hmM h_ne_zero_hyp_1576 h_step_hyp_39226 h_ne_zero_hyp_70 h_step_hyp_40086 σ (h_step_hyp_44918 σ) (hsum σ) (h_eq_hyp_914 σ) (hσ σ) h_cont_hyp_126
  have hP := ((hPL K ℂ A ((algebraMap ArtinGaloisStruct462 ℂ).comp a)).2.2.2 ℂ (σ : ℂ →+* ℂ) _ (hσ σ)).2 (u z) χ hχ
  rw [mvpoly_poly_coeff_eq_lem_106] at hP
  convert hP using 1
  ext y
  show matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (F.val (ψ y)) = σ (χ y)
  rw [← he y]
  exact (h_step_hyp_26736 _).symm

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
