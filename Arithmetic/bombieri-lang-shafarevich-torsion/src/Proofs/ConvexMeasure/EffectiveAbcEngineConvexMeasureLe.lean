import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718 ConvexMeasureSitesNs convexMeasureDef_662 MatrixLinearNs1280 CoreArithmeticNs1034 ConvexMeasureNs1122 artinGaloisDef_1574 polynomial_rings_eq_lem_2610)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106)

private theorem convex_measure_le_lem_3848 {L : Type*} [CoreArithmeticExtendNs4 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (IsConvexMeasureExistsPred82 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf_left E IsConvexMeasureExistsPred82)
  have h₂ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (Y ⊔ V') T
  have h₄ := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurable_abs_prop_lem_2 {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section h_step_hyp_15074
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem poly_eq_of_coeff_lem_2 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) :
    matrixLinearDef_900 (A.matrixLinearDef_58 (Polynomial.aeval g f) : M.Sub Unit) = matrixLinearDef_900 A := by
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := core_arithmetic_eq_of_prime_lem_4.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.IsMatrixLinearIffPred130 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.matrix_linear_eq_lem_11784 _).ge.trans ?_)
    rw [← one]
    refine (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.matrix_linear_eq_lem_2128] <;>
      refine (Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le ?_)).trans (Sub.core_arithmetic_le_lem_1906 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [convex_measure_eq_lem_1664 (Polynomial.aeval g f) A, bot, convex_measure_eq_zero_lem_754, add_zero]

private theorem poly_le_lem_34 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ n) ⊥) (h : ∀ i ≤ n, A.matrixLinearDef_58 (g ^ i) ≤ B) :
    A.matrixLinearDef_58 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_lem_1514 fun i _ => (Sub.core_arithmetic_le_lem_1816 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.matrix_linear_eq_lem_2128]
    exact ((Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le hA)).trans (Sub.core_arithmetic_le_lem_1906 _).le).trans bot_le

private theorem poly_le_lem_18 {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.matrixLinearDef_58 g ≤ A) : A.matrixLinearDef_58 (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.matrixLinearDef_58 (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.matrix_linear_eq_lem_11784]
    | succ i ih =>
      rw [pow_succ, Sub.matrix_linear_eq_lem_2128]
      exact (Sub.core_arithmetic_le_lem_2282 _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.sum_le_lem_1514 fun i _ => (Sub.core_arithmetic_le_lem_1816 _ _ _).trans (pow i)

private theorem convex_measure_le_lem_3746 {ι : Type} {G : MatrixLinearNs1280 M ι} {S : M.Sub Unit} (hS : G.MatrixLinearNs130 S)
    (s : Set ι) : S.matrixLinearDef_58 (G.card_abs_prod_le_lem s) ≤ S := by
  classical
  unfold MatrixLinearNs1280.card_abs_prod_le_lem Finsupp.sum
  refine Sub.sum_le_lem_1514 fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.matrix_linear_le_lem_1668 S).trans_le bot_le
private theorem poly_eq_of_disjoint_lem {ι : Type} {G : MatrixLinearNs1280 M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hU : (G.core_arithmetic_prop_lem_12 U).matrixLinearDef_58 g ≤ G.core_arithmetic_prop_lem_12 U)
    (h_le_hyp_1604 : (G.core_arithmetic_prop_lem_12 (H ∪ U)).matrixLinearDef_58 g ≤ G.core_arithmetic_prop_lem_12 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (h_le_hyp_2816 : A ≤ G.core_arithmetic_prop_lem_12 H)
    (hA : A ≤ Sub.IsMatrixLinearIffPred130 (g ^ h) ⊥) :
    matrixLinearDef_900 A = matrixLinearDef_900 ((A.matrixLinearDef_58 (Polynomial.aeval g f)).matrixLinearDef_58 (G.card_abs_prod_le_lem H)) := by
  set F := Polynomial.aeval g f with hF
  have convex_measure_eq_lem_302 : ∀ s, G.card_abs_prod_le_lem s * G.card_abs_prod_le_lem s = G.card_abs_prod_le_lem s := fun s => by rw [G.matrix_linear_lt_lem_34, Set.inter_self]
  set B := A ⊓ Sub.IsMatrixLinearIffPred130 (G.card_abs_prod_le_lem H * F) ⊥ with hB
  have h_supp_subset_hyp_34 : B.matrixLinearDef_58 F ≤ G.core_arithmetic_prop_lem_12 U := by
    rw [Sub.core_arithmetic_iff_lem_532]
    intro x hx
    have h₁ := poly_le_lem_18 f h_le_hyp_1604
      ⟨x, (inf_le_left.trans (h_le_hyp_2816.trans (G.matrix_linear_eq_zero_lem_30 fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.card_abs_prod_le_lem H).1 (F.1 (x ())) = 0 := congrFun (Sub.submodule_iff_lem_2.1 (Sub.matrix_linear_iff_lem_148.1 hx.2)) ()
    change _ ∈ (Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.matrixLinearDef_58 (G.card_abs_prod_le_lem U) ⊤).1
    rw [Sub.core_arithmetic_iff_lem_362 (convex_measure_eq_lem_302 _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.matrix_linear_lt_of_disjoint_lem hdisj] at h₃
    change (G.card_abs_prod_le_lem H).1 (F.1 (x ())) + (G.card_abs_prod_le_lem U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := core_arithmetic_eq_of_prime_lem_4.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have h_eq_hyp_8844 : B ≤ G.core_arithmetic_prop_lem_12 U := by
    refine (Sub.matrix_linear_eq_lem_11784 B).ge.trans ?_
    rw [← one]
    refine (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.matrix_linear_eq_lem_2128]
    · exact (Sub.core_arithmetic_le_lem_2282 _ h_supp_subset_hyp_34).trans (poly_le_lem_18 u hU)
    · exact (Sub.core_arithmetic_le_lem_2282 _ ((Sub.submodule_eq_lem_330 _).l_le (inf_le_left.trans hA))).trans
        ((Sub.core_arithmetic_le_lem_1906 _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans h_le_hyp_2816) h_eq_hyp_8844
    rwa [← G.matrix_linear_le_lem_44, hdisj.inter_eq, G.matrix_linear_eq_lem_134, le_bot_iff] at h₁
  have h₁ := convex_measure_eq_lem_1664 (G.card_abs_prod_le_lem H * F) A
  rwa [← hB, hB0, convex_measure_eq_zero_lem_754, add_zero, Sub.matrix_linear_eq_lem_2128] at h₁
end h_step_hyp_15074

section HasHasseSchmidtDerivationKernel
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem convex_measure_eq_lem_892 (t : ConvexMeasureNs106 dep → ℕ) (β β' : ConvexMeasureNs106 dep) (i : ℕ) :
    convexMeasureDef_572 p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      convexMeasureDef_572 p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold convexMeasureDef_572
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem convex_measure_eq_lem_1786 (Z : ConvexMeasureBlocksNs2 p dep) (β : ConvexMeasureNs106 dep) (k : ℕ) (t : ConvexMeasureNs106 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.core_arithmetic_exists_lem_1016, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem convex_measure_le_lem_1072 (Z : ConvexMeasureBlocksNs2 p dep) (β : ConvexMeasureNs106 dep) (i : ℕ)
    {H H' : Set (ConvexMeasureNs106 dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : ConvexMeasureNs106 dep → ℕ,
      (∀ β', convexMeasureDef_572 p t' β' = convexMeasureDef_572 p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.core_arithmetic_prop_lem_12 H' := by
  rw [← pow_mul]
  refine (Z.G.matrix_linear_le_lem_1646 (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.matrix_linear_eq_zero_lem_30 ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, convex_measure_eq_lem_1786]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (convex_measure_eq_lem_892 t β · i)
end HasHasseSchmidtDerivationKernel


theorem convex_measure_eq_lem_2046 : IsPolynomialRingsEqPred40 := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (ConvexMeasureNs106 dep)
  set P := IsMatrixCoeffMatrixEqZeroPred b n a e σ
  obtain ⟨h_step_hyp_30862, h_eq_hyp_2552, -, h_mem_hyp_574, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (ConvexMeasureNs106 dep → ℕ) := {t | ∀ β', convexMeasureDef_572 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (ConvexMeasureNs106 dep → ℕ) := {t | (∀ β' ≠ β, convexMeasureDef_572 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ convexMeasureDef_572 p t β}
  have h_mem_hyp_3450 : ∀ t ∈ H, convexMeasureDef_572 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(h_mem_hyp_3450 t ht).2, hu.2]
  set V := S.Z.G.core_arithmetic_prop_lem_12 H ⊓ Sub.IsMatrixLinearIffPred130 (S.Z.ν β ^ (q * h)) ⊥
  have det_exists_lem_30 : V ≤ Sub.IsMatrixLinearIffPred130 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have h_le_hyp_10642 : V ≤ S.Z.G.core_arithmetic_prop_lem_12 H := inf_le_left
  have h_step_hyp_31472 : (S.Z.G.core_arithmetic_prop_lem_12 U).matrixLinearDef_58 g ≤ S.Z.G.core_arithmetic_prop_lem_12 U := by
    have := convex_measure_le_lem_1072 S.Z.toConvexMeasureBlocksNs2 β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' coeff_ne_zero_of_val_lem => ?_, ?_⟩
      · simp only [ht' β', coeff_ne_zero_of_val_lem, ↓reduceIte, add_zero]
        exact ht.1 β' coeff_ne_zero_of_val_lem
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have h_le_hyp_1604 : (S.Z.G.core_arithmetic_prop_lem_12 (H ∪ U)).matrixLinearDef_58 g ≤ S.Z.G.core_arithmetic_prop_lem_12 (H ∪ U) := by
    have := convex_measure_le_lem_1072 S.Z.toConvexMeasureBlocksNs2 β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, convexMeasureDef_572 p t' β' = convexMeasureDef_572 p t β' := fun β' coeff_ne_zero_of_val_lem => by
        simp only [ht' β', coeff_ne_zero_of_val_lem, ↓reduceIte, add_zero]
      have top : convexMeasureDef_572 p t' β = convexMeasureDef_572 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : convexMeasureDef_572 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | coeff_ne_zero_of_val_lem
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(h_mem_hyp_3450 t ht).1], hlt⟩
          · rw [other β' coeff_ne_zero_of_val_lem]
            exact ht β'
        · exact Or.inr ⟨fun β' coeff_ne_zero_of_val_lem => (other β' coeff_ne_zero_of_val_lem).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' coeff_ne_zero_of_val_lem => (other β' coeff_ne_zero_of_val_lem).symm ▸ ht.1 β' coeff_ne_zero_of_val_lem, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : matrixLinearDef_900 V = matrixLinearDef_900 ((V.matrixLinearDef_58 F).matrixLinearDef_58 (S.Z.G.card_abs_prod_le_lem H)) :=
    poly_eq_of_disjoint_lem hdisj h_step_hyp_31472 h_le_hyp_1604 core_arithmetic_eq_zero_lem_46 h_le_hyp_10642 det_exists_lem_30
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set IsMvpolyPolyLePred38 := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | a₀ ≤ (ω β).1}
  set h_abs_mem_hyp_4 := P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have measurable_disjoint_iff_lem_4 : MeasurableSet (P.PolynomialRingsNs1660 : Set (ConvexMeasureSitesNs (ConvexMeasureNs106 dep))) := P.measurable_abs_lt_lem
  have measurable_eq_lem_146 : MeasurableSet (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs (ConvexMeasureNs106 dep))) := P.measurable_eq_lem_112
  have matrix_linear_iff_lem_784 : MeasurableSet (P.IsAbsLePred50 : Set (ConvexMeasureSitesNs (ConvexMeasureNs106 dep))) := P.measurable_eq_lem_120
  have witt_subspace_eq_lem_2366 : MeasurableSet {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have core_arithmetic_eq_lem_15772 : MeasurableSet E := measurable_disjoint_iff_lem_4.inter witt_subspace_eq_lem_2366
  have my := P.measurable_eq_lem_226 (B := ConvexMeasureNs106 dep)
  have h_measurable_hyp : ∀ β', Measurable fun ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have h_measurable_hyp_58 : MeasurableSet h_abs_mem_hyp_4 :=
    measurable_disjoint_iff_lem_4.inter (measurable_abs_prop_lem_2 fun β' => (h_measurable_hyp β').sub_const _ measurableSet_Icc)
  have h_step_hyp_39650 : ∀ τ : ConvexMeasureNs106 dep → ℝ,
      MeasurableSet (P.PolynomialRingsNs1660 ∩ {ω : ConvexMeasureSitesNs (ConvexMeasureNs106 dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => measurable_disjoint_iff_lem_4.inter (measurable_abs_prop_lem_2 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((h_measurable_hyp β').sub_const _)) measurable_const)
  have matrix_linear_ne_zero_lem_350 : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have h_subset_hyp_86 : P.PolynomialRingsNs1660 ⊆ (P.CoreArithmeticNs918 : Set (ConvexMeasureSitesNs (ConvexMeasureNs106 dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have h_step_hyp_51080 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.convex_measure_le_of_measurable_lem_48 core_arithmetic_eq_lem_15772 measurable_eq_lem_146 (LE.le.eventuallySubset (Set.inter_subset_left.trans h_subset_hyp_86))
  set W := V.matrixLinearDef_58 F
  set prop_fld_274 := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift IsMvpolyPolyLePred38 := by
    refine (Sub.core_arithmetic_le_lem_2282 _ h_le_hyp_10642).trans (S.Z.G.matrix_linear_le_lem_1798 fun t ht => hf t a' ?_)
    linarith [(h_mem_hyp_3450 t ht).2]
  have h_le_hyp_7008 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine poly_le_lem_34 f det_exists_lem_30 fun i hi => ?_
    refine (Sub.core_arithmetic_le_lem_2282 _ h_le_hyp_10642).trans ((convex_measure_le_lem_1072 S.Z.toConvexMeasureBlocksNs2 β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        convexMeasureDef_572 p t' β' = convexMeasureDef_572 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.combinatorics_graph_le_lem_32 fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.convex_measure_le_of_measurable_lem_48 (h_step_hyp_39650 _) core_arithmetic_eq_lem_15772
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, ConvexMeasureNs1122.y] at h₁
    have h₂ := (h_mem_hyp_3450 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have h_le_hyp_14042 : S.X.CoreArithmeticNs98 P ≤ S.X.C.cell P.IsAbsLePred50ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurable_eq_fld_2 _ _ matrix_linear_iff_lem_784.compl matrix_linear_ne_zero_lem_350]
    refine S.X.C.convex_measure_le_of_measurable_lem_48 (measurable_eq_lem_146.diff measurable_disjoint_iff_lem_4) (matrix_linear_iff_lem_784.compl.union matrix_linear_ne_zero_lem_350)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra h_step_hyp_25444
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at h_step_hyp_25444
    exact hω.2 ⟨h_step_hyp_25444.1, fun β' => ⟨(hω.1 β').2, h_step_hyp_25444.2 β'⟩⟩
  have keep : IsMvpolyPolyLePred38 = IsMvpolyPolyLePred38 ⊓ S.X.C.cell P.IsAbsLePred50 ⊔ IsMvpolyPolyLePred38 ⊓ S.X.C.cell P.IsAbsLePred50ᶜ :=
    S.X.convex_measure_eq_of_measurable_lem_64 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurable_abs_prop_lem_2 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (IsMvpolyPolyLePred38 ⊓ S.X.M P ⊔ S.X.CoreArithmeticNs98 P)
  have h_le_hyp_2852 : Q ≤ S.X.M P := inf_le_left.trans h_step_hyp_51080
  have h_le_hyp_9644 : matrixLinearDef_900 Q ≤ matrixLinearDef_900 (S.X.C.cell E ⊓ IsMvpolyPolyLePred38) + matrixLinearDef_900 (S.X.C.cell T) :=
    convex_measure_le_lem_3848 (S.X.C.measurable_eq_lem_244 matrix_linear_iff_lem_784) keep
      (S.X.C.convex_measure_le_of_measurable_lem_48 core_arithmetic_eq_lem_15772 matrix_linear_iff_lem_784 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left h_le_hyp_14042)
  have sumPrimeDef_8 : matrixLinearDef_900 (S.X.C.cell T) = (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real T := by
    rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, S.X.C.measurable_eq_fld_4 T matrix_linear_ne_zero_lem_350, S.X.law]
  have h_le_hyp_7154 : S.X.C.cell E ⊓ IsMvpolyPolyLePred38 ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans h_step_hyp_51080))))
      ((inf_le_inf_right _
        (S.X.C.convex_measure_le_of_measurable_lem_48 core_arithmetic_eq_lem_15772 witt_subspace_eq_lem_2366 (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have det_ne_zero_lem_124 : matrixLinearDef_900 W - matrixLinearDef_900 (W ⊓ prop_fld_274) ≤ (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have h_le_hyp_7042 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf h_le_hyp_7008 hWY
      rwa [← S.Z.L.prop_fld_2162 IsMvpolyPolyLePred38, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := convex_measure_eq_lem_6674 W prop_fld_274
    have m₂ := convex_measure_eq_lem_6674 (S.Z.L.lift Q) prop_fld_274
    have m₃ := core_arithmetic_le_lem_1328 (sup_le_sup_right h_le_hyp_7042 prop_fld_274)
    have m₄ := core_arithmetic_le_lem_1328 (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ prop_fld_274)
    have h_eq_hyp_8108 := (len p (ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toCoreArithmeticNs1034 P S.Z.G
      (convexMeasureDef_572 p) S.Z.L Q (Q ⊓ Ξ) h_le_hyp_2852).2 inf_le_left
    have h_eq_hyp_3154 := core_arithmetic_le_lem_1328 h_le_hyp_7154
    linarith
  have h_step_hyp_17444 : matrixLinearDef_900 (prop_fld_274 ⊓ S.Z.G.core_arithmetic_prop_lem_12 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (convexMeasureDef_662 (artinGaloisDef_1574 dep) (σ ^ 2)).real h_abs_mem_hyp_4 + 1 / (4 * σ) := by
    have h_le_hyp_12802 : S.Z.G.core_arithmetic_prop_lem_12 H ≤ S.Z.L.lift (S.X.C.cell h_abs_mem_hyp_4) := by
      refine S.Z.G.combinatorics_graph_le_lem_32 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.convex_measure_le_of_measurable_lem_48
        (h_step_hyp_39650 _) h_measurable_hyp_58 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have h_le_hyp_9522 : S.X.CoreArithmeticNs98 P ≤ S.X.C.cell h_abs_mem_hyp_4ᶜ :=
      S.X.C.convex_measure_le_of_measurable_lem_48 (measurable_eq_lem_146.diff measurable_disjoint_iff_lem_4) h_measurable_hyp_58.compl (LE.le.eventuallySubset fun ω hω h_step_hyp_25444 => hω.2 h_step_hyp_25444.1)
    set S₂ := S.X.C.cell h_abs_mem_hyp_4 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.CoreArithmeticNs98 P) with hS₂
    have h₁ : prop_fld_274 ⊓ S.Z.G.core_arithmetic_prop_lem_12 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.prop_fld_2162]
      exact le_inf (inf_le_right.trans h_le_hyp_12802) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : matrixLinearDef_900 S₂ ≤ matrixLinearDef_900 (S.X.C.cell h_abs_mem_hyp_4 ⊓ Ξ) + matrixLinearDef_900 (⊥ : S.Ω.Sub Unit) :=
      convex_measure_le_lem_3848 (S.X.C.measurable_eq_lem_244 h_measurable_hyp_58) (S.X.polynomial_rings_prop_lem_2038 β _ h_abs_mem_hyp_4 h_measurable_hyp_58) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (h_le_hyp_9522.trans (le_sup_right.trans le_sup_left)))
    rw [convex_measure_eq_zero_lem_754, add_zero] at h₃
    have h₄ := S.X.tail β h_abs_mem_hyp_4 (a₀ + a') ((a - 1) * σ) h_measurable_hyp_58 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨h_le_hyp_1140, hy⟩ := hω
      have h_eq_hyp_9130 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, ConvexMeasureNs1122.y, Set.mem_Icc] at h_eq_hyp_9130
      have core_arithmetic_eq_lem_15176 := (h_le_hyp_1140.1 β).2
      simp only [polynomial_rings_eq_lem_2610] at core_arithmetic_eq_lem_15176
      have matrix_eq_zero_lem_168 : (artinGaloisDef_1574 dep β : ℝ) = β.1.2 := rfl
      rw [matrix_eq_zero_lem_168]
      have h_lt_hyp_1466 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have matrix_linear_eq_lem_5150 : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [matrix_linear_eq_lem_5150] at h₄
    have h₅ := core_arithmetic_le_lem_1328 h₁
    have h₆ := matrix_le_lem_220 (S₂ ⊓ S.X.CoreArithmeticNs98 P)
    have h₇ := core_arithmetic_le_lem_1328 (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := core_arithmetic_le_lem_1328 (inf_comm (S.X.C.cell h_abs_mem_hyp_4) Ξ ▸ le_rfl : S.X.C.cell h_abs_mem_hyp_4 ⊓ Ξ ≤ S.X.C.cell h_abs_mem_hyp_4 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := convex_measure_eq_lem_1664 (S.Z.G.card_abs_prod_le_lem H) W
  have e₂ := convex_measure_eq_lem_1664 (S.Z.G.card_abs_prod_le_lem H) (W ⊓ prop_fld_274)
  have e₃ := core_arithmetic_le_lem_1328 (inf_le_inf_right (Sub.IsMatrixLinearIffPred130 (S.Z.G.card_abs_prod_le_lem H) ⊥) (inf_le_left : W ⊓ prop_fld_274 ≤ W))
  have e₄ : (W ⊓ prop_fld_274).matrixLinearDef_58 (S.Z.G.card_abs_prod_le_lem H) ≤ prop_fld_274 ⊓ S.Z.G.core_arithmetic_prop_lem_12 H :=
    le_inf ((Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans
      (convex_measure_le_lem_3746 (S.Z.L.IsMatrixLinearIffPred80 _ (S.X.polynomial_rings_prop_lem_2038 β _)) H)) (Sub.core_arithmetic_le_lem_2282 _ le_top)
  have e₅ := core_arithmetic_le_lem_1328 e₄
  have e₆ := matrix_le_lem_220 (W ⊓ prop_fld_274 ⊓ Sub.IsMatrixLinearIffPred130 (S.Z.G.card_abs_prod_le_lem H) ⊥)
  rw [step₁]
  linarith

end Arithmetic2.EffectiveAbcEngine
