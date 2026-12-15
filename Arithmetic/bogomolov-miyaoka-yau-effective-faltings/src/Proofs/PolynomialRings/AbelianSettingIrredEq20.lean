import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart3
import Proofs.ArtinGalois.AbelianSettingArtinGaloisMvpoly

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace WittSubspaceNs620

open MatrixLinearNs2172

variable {K : Ground} {A : AbelianVariety K} {r n : ℕ} {c : A.WittSubspaceNs1084 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : PolynomialRingsNs1216 ρ} {G : ω.PolynomialRingsNs1508}
  {f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G.CoreArithmeticNs62 Algebraic2}

theorem irred_eq_lem_20 (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of Algebraic2))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def polyAbsDef (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (c : A.WittSubspaceNs1084 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((core_arithmetic_eq_lem_16682 K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem closed_prop_of_mvpoly_poly_lem_6 (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (c : A.WittSubspaceNs1084 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (polyAbsDef core_arithmetic_eq_lem_16682 c p) := by
  unfold polyAbsDef
  split_ifs with h
  · exact (Classical.choose_spec ((core_arithmetic_eq_lem_16682 K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem polynomial_rings_iff_of_mvpoly_poly_lem_90 (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)} {y} (hy : c.SchemesCurvesNs798 P y) :
    Set.range P.left ⊆ polyAbsDef core_arithmetic_eq_lem_16682 c p ↔ aeval y p = 0 := by
  unfold polyAbsDef
  rw [dif_pos hp]
  exact (Classical.choose_spec ((core_arithmetic_eq_lem_16682 K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem convex_measure_exists_lem_438 (cut : SchemesCurvesNs668) (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (h_step_hyp_29056 : ∀ P y, c.SchemesCurvesNs798 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (h_cont_hyp_88 : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (h_card_hyp_122 : IsMvpolyPolyPropPred50 ρ S Algebraic2)
    (h_sum_hyp_242 : ∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ IsMvpolyPolyPropPred50 ρ S' Algebraic2 ∧
      (∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → IsMvpolyPolyPropPred232 ρ S' y) ∧
      (∃ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S' y ∧ ¬ IsMvpolyPolyPropPred232 ρ S y) ∧
      ∃ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y ∧ ¬ IsMvpolyPolyPropPred232 ρ S' y := by
  have h_cont_eq_hyp := (core_arithmetic_eq_lem_16682 K A r c).2
  have matrix_linear_eq_lem_10524 := polynomial_rings_iff_lem_156 hρ hΛ hf
  set Y := ⋂ p ∈ S, polyAbsDef core_arithmetic_eq_lem_16682 c p with h_step_hyp_54166
  have h_exists_hyp_348 : IsClosed Y := isClosed_biInter fun p _ => closed_prop_of_mvpoly_poly_lem_6 core_arithmetic_eq_lem_16682 c p
  have h_mem_hyp_274 : ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [h_step_hyp_54166, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => polynomial_rings_iff_of_mvpoly_poly_lem_90 core_arithmetic_eq_lem_16682 (hS p hp) hy
  have hon : ∀ P y, c.SchemesCurvesNs798 P y → Set.range P.left ⊆ Y → IsMvpolyPolyPropPred232 ρ S y := fun P y hy h_step_hyp_49020 =>
    ⟨(matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩, (h_mem_hyp_274 P y hy).1 h_step_hyp_49020⟩
  have hYW : Y ⊆ W := h_cont_eq_hyp Y W h_exists_hyp_348 hW fun P h_step_hyp_49020 => by
    obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
    exact h_step_hyp_29056 P y hy (h_sum_hyp_242 y (hon P y hy h_step_hyp_49020))
  have h_le_hyp_6506 : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := h_card_hyp_122.1
      obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy.1
      obtain ⟨x, hx⟩ := (irred_eq_lem_20 P).nonempty
      exact ⟨x, (h_mem_hyp_274 P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ j l, ∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (irred_eq_lem_20 P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((h_mem_hyp_274 P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → Algebraic2, IsMvpolyPolyPropPred232 ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases h_card_hyp_122.2 _ _ _ _ hd₁ hd₂ (mvpoly_poly_tot_deg_le_lem_206 j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (h_cont_eq_hyp Y C₁ h_exists_hyp_348 hC₁ fun P h_step_hyp_49020 => ?_)
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy h_step_hyp_49020)
    · refine .inr (h_cont_eq_hyp Y C₂ h_exists_hyp_348 hC₂ fun P h_step_hyp_49020 => ?_)
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy h_step_hyp_49020)
  obtain ⟨Y', h_step_hyp_33172, h_step_hyp_2528, h_eq_hyp_3714, h_step_hyp_24682⟩ := h_cont_hyp_88 Y hYW h_exists_hyp_348 h_le_hyp_6506
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' h_step_hyp_33172
  have h_step_hyp_58278 : ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, polynomial_rings_prop_of_mvpoly_poly_lem_532 core_arithmetic_eq_lem_16682 hρ hΛ hf h_step_hyp_33172 h_step_hyp_2528 _ h_step_hyp_58278,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy.1
    exact ⟨hy.1, (h_step_hyp_58278 P y hP).1 (((h_mem_hyp_274 P y hP).2 hy.2).trans h_eq_hyp_3714.1)⟩
  · by_contra hno
    push_neg at hno
    refine h_eq_hyp_3714.2 (h_cont_eq_hyp Y' Y h_step_hyp_33172 h_exists_hyp_348 fun P hP => ?_)
    obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
    exact (h_mem_hyp_274 P y hy).2 (hno y ⟨(matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩, (h_step_hyp_58278 P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine h_step_hyp_24682 (Set.eq_univ_of_univ_subset (h_cont_eq_hyp _ Y' isClosed_univ h_step_hyp_33172 fun P _ => ?_))
    obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
    exact (h_step_hyp_58278 P y hy).2 (hno y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩)).2

end WittSubspaceNs620

open SchemesCurvesNs818 MatrixLinearNs2172 WittSubspaceNs620 in
theorem witt_subspace_eq_lem_696 : WittSubspaceNs620 := by
  intro val_fld_2044 cut presentation core_arithmetic_eq_lem_16682 artin_galois_exists_lem_614 core_arithmetic_eq_lem_20108 K _ A r c n' σ e hσ W hW h_step_hyp_29056 h_cont_hyp_88 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  have hirr := polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y → aeval y q = 0) :=
    fun q m hq => artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  have hgen := artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj h_mem_hyp_992
  have matrix_linear_eq_lem_10524 := polynomial_rings_iff_lem_156 hρ hΛ hf
  have h_le_hyp_13238 : Homogeneous2 σ := fun i => ⟨e, hσ i⟩
  have h_eq_hyp_7724 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_le_hyp_8298 : Set.univ ⊆ W := (core_arithmetic_eq_lem_16682 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      exact h_step_hyp_29056 P y hy fun i => (h_mem_hyp_992 (σ i) e (hσ i)).1 (hno i) y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := h_cont_hyp_88 Set.univ h_le_hyp_8298 isClosed_univ (irred_eq_lem_2 A)
    exact hY'.2 (Set.subset_univ _)
  have h_eq_hyp_1240 := artin_galois_exists_lem_614 K r (Fin n) ρ hρ ω G span closed MvpolyPolyStruct378 o ξ hgen hΛ (Fin n') σ h_le_hyp_13238 h_eq_hyp_7724
  have h_step_hyp_49646 : ω.MvpolyPolyStruct128 MvpolyPolyStruct378 σ := fun L _ _ b x hx h_step_hyp_43982 =>
    artin_galois_prop_of_mvpoly_poly_lem_34 (E := Algebraic2) hρ hirr h_step_hyp_7446 hξ h_mem_hyp_992 σ h_le_hyp_13238
      (fun S hS h_card_hyp_122 h_sum_hyp_242 => convex_measure_exists_lem_438 cut core_arithmetic_eq_lem_16682 hρ hΛ hf σ hW h_step_hyp_29056 h_cont_hyp_88 S hS h_card_hyp_122 h_sum_hyp_242) L b x hx.2.1 hx.2.2 h_step_hyp_43982
  obtain ⟨q, m, A₀, B₀, hq, h_eq_hyp_4006, h⟩ :=
    core_arithmetic_eq_lem_20108 K r (Fin n) ρ hρ ω G span closed MvpolyPolyStruct378 o ξ hgen (Fin n') σ e hσ h_step_hyp_49646 h_eq_hyp_1240 ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_58618⟩ := (core_arithmetic_eq_lem_16682 K A r c).1 q m hq
  refine ⟨Z, B₀, IsConvexMeasureExistsPred82, fun h_step_hyp_21332 => h_eq_hyp_4006 ((h_mem_hyp_992 q m hq).2 fun y hy => ?_), fun F _ h_le_hyp_5402 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy
    exact (h_step_hyp_58618 P y hP).1 (h_step_hyp_21332 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_step_hyp_58618 _ _ ((hf _ _).1 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _))).2 (hPb ())
  · rw [schemes_curves_eq_zero_lem_146 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AbelianSetting
