module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254SumProdEq

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : TensorLiouvilleNs32} {J WittSubspaceNs754 T : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T]
  (A : CoreArithmeticNs2606 x w) (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (c : J → Bool ⊕ WittSubspaceNs754 → F)
  (y : J → CoreArithmeticNs1946 x w → F) (t : J → Bool × CoreArithmeticNs1946 x w → F)

def MatrixLinearNs1182 (u : J → MatrixLinearNs192 x w → F) (σ : J → PolynomialRingsNs1658 x w → F) : ConvexMeasureNs1494 := ∏ j, val_exists_lem A (c j) (u j) (σ j) (y j) (t j)
def CoreArithmeticCatNs (u : J → MatrixLinearNs192 x w → F) (σ : J → PolynomialRingsNs1658 x w → F) (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) : ConvexMeasureNs1494 :=
  MatrixLinearNs1182 A c y t u σ * ∏ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c (fun j k => u j (.inl k)) σ κ (Y κ)
def IsCoreArithmeticEqZeroPred28 (u : J → MatrixLinearNs192 x w → F) (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) : ConvexMeasureNs1494 := (∏ o, CoreArithmeticInjNs2 (coreArithmeticDef_72 measurableDef_2 em c u o)) * ∏ κ, CoreArithmeticInjNs2 (Y κ)
def IsCoreArithmeticNeZeroPred16 (D i : ℕ) (p : TensorLiouvilleNs32) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ WittSubspaceNs754) → F),
  convexMeasureDef_100 (fun j k => c (j, k)) → ConvexMeasureNs88 D i p u m
    (fun z : J × CoreArithmeticNs1946 κ w → F => propIndicator (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => PolynomialRingsNs2010 κ (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y) fun _ y => absDef_510 y

variable {A c y t}
lemma core_arithmetic_eq_zero_lem_40 (h1 : CombinatoricsGraphNs422 A) {u σ} (h : MatrixLinearNs1182 A c y t u σ ≠ 0) (j : J) :
    IsCoreArithmeticIffPred36 (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  coreArithmeticDef_100 h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma prod_eq_lem_82 (h1 : CombinatoricsGraphNs422 A) (u σ Y) : CoreArithmeticCatNs A PolynomialRingsNs2010 c y t u σ Y * IsCoreArithmeticEqZeroPred28 measurableDef_2 em c u Y =
    propIndicator (convexMeasureDef_100 c ∧ ∀ j, u j = u (coreArithmeticDef_2282 c j)) * MatrixLinearNs1182 A c y t u σ *
      ∏ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c (fun j k => u j (.inl k)) σ κ (Y κ) * CoreArithmeticInjNs2 (Y κ) := by
  by_cases z : MatrixLinearNs1182 A c y t u σ = 0
  · simp [CoreArithmeticCatNs, z]
  rw [CoreArithmeticCatNs, IsCoreArithmeticEqZeroPred28, prod_eq_lem_330 measurableDef_2 em fun j => ⟨(core_arithmetic_eq_zero_lem_40 h1 z j).1, (core_arithmetic_eq_zero_lem_40 h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma prod_le_lem_54 {a : ConvexMeasureNs1494} {r : ℝ} (h : norm_integral_eq_of_measurable_lem D a ≤ r) (q : Prop) : norm_integral_eq_of_measurable_lem D (a * propIndicator q) ≤ r :=
  card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_right (convex_measure_eq_zero_lem_728 ..) (convex_measure_le_lem_1518 q)).trans h)
lemma prod_le_lem_148 {I : Type} [Fintype I] {f : I → ConvexMeasureNs1494} {n : ℕ} (h : ∀ j, norm_integral_eq_of_measurable_lem D (f j) ≤ 2 ^ n) :
    norm_integral_eq_of_measurable_lem D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (abs_prod_le_lem_24 ..).trans ((prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma core_arithmetic_le_lem_5516 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    WittSubspaceNs1200 i (i + 1) (MatrixLinearNs1182 A c y t u σ) ∧ norm_integral_eq_of_measurable_lem D (MatrixLinearNs1182 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => ?_, prod_le_lem_148 fun j => ?_⟩ <;> unfold val_exists_lem IsCoreArithmeticEqPred2136 <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (hA ..).2,
    prod_le_lem_54 (hA ..).2 _, prod_le_lem_54 ((convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)) _]

lemma core_arithmetic_eq_lem_17110 (h1 : CombinatoricsGraphNs422 A) (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s))
    (h3 : IsCoreArithmeticNeZeroPred16 PolynomialRingsNs2010 D (i + 1) p u m) (U : J → MatrixLinearNs192 x w → F) (σ : J → PolynomialRingsNs1658 x w → F) :
    ConvexMeasureNs88 D (i + 1) p (card (combinatoricsGraphDef_198 x) * u) (card J * (2 * s) + card (combinatoricsGraphDef_198 x) * m)
      (fun _ : Unit => propIndicator (convexMeasureDef_100 c ∧ ∀ j, U j = U (coreArithmeticDef_2282 c j)) * MatrixLinearNs1182 A c y t U σ * propIndicator (∀ j, σ j = σ (coreArithmeticDef_2282 c j)))
      (fun _ (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) => propIndicator (convexMeasureDef_100 c ∧ ∀ j, U j = U (coreArithmeticDef_2282 c j)) * MatrixLinearNs1182 A c y t U σ *
        ∏ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c (fun j k => U j (.inl k)) σ κ (Y κ) * CoreArithmeticInjNs2 (Y κ)) fun _ Y b => ∑ κ, absDef_510 (Y κ) b := by
  by_cases z : propIndicator (convexMeasureDef_100 c ∧ ∀ j, U j = U (coreArithmeticDef_2282 c j)) * MatrixLinearNs1182 A c y t U σ = 0
  · exact core_arithmetic_eq_lem_254 (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨core_arithmetic_eq_lem_15176, e⟩ := prod_eq_lem_388 (left_ne_zero_of_mul z)
  have z := core_arithmetic_eq_zero_lem_40 h1 (right_ne_zero_of_mul z)
  have h := core_arithmetic_iff_lem_406 c core_arithmetic_eq_lem_15176
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (coreArithmeticDef_2282 c j) (.inl k) := fun j => by rw [← e j]
  have k := ConvexMeasureNs88.sum_prod_mem_of_mvpoly_poly_lem fun κ : combinatoricsGraphDef_198 x => core_arithmetic_eq_lem_24936
    (h3 κ.2 _ (core_arithmetic_iff_lem_268 (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (core_arithmetic_eq_lem_124 k (fun _ => propIndicator (convexMeasureDef_100 c ∧ ∀ j, U j = U (coreArithmeticDef_2282 c j)) * MatrixLinearNs1182 A c y t U σ)
    (fun _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul ((core_arithmetic_le_lem_5516 hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (MatrixLinearNs1182 A c y t U σ) _ ▸ prod_le_lem_54 (core_arithmetic_le_lem_5516 hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_eq_lem_438, core_arithmetic_eq_lem_24104 h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma sum_eq_lem_1124 (h1 : CombinatoricsGraphNs422 A) (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s))
    (h3 : IsCoreArithmeticNeZeroPred16 PolynomialRingsNs2010 D (i + 1) p u m) (v : J → MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F) :
    ConvexMeasureNs88 D (i + 1) p (card (combinatoricsGraphDef_198 x) * u) (card J * (2 * s) + card (combinatoricsGraphDef_198 x) * m) (fun _ : Unit => PolynomialRingsNs1186 A c y t v)
      (fun _ Y => CoreArithmeticCatNs A PolynomialRingsNs2010 c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        IsCoreArithmeticEqZeroPred28 measurableDef_2 em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, absDef_510 (Y κ) b := by
  have e : PolynomialRingsNs1186 A c y t v = propIndicator (convexMeasureDef_100 c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (coreArithmeticDef_2282 c j) (.inl k)) *
      MatrixLinearNs1182 A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      propIndicator (∀ j, (fun k => v j (.inr k)) = fun k => v (coreArithmeticDef_2282 c j) (.inr k)) := by
    rw [mul_right_comm, tensor_liouville_eq_zero_lem_10, PolynomialRingsNs1186, ← mul_assoc, tensor_liouville_eq_zero_lem_10]
    refine congrArg (· * _) (core_arithmetic_eq_lem_7614 ?_)
    simp only [funext_iff, Sum.forall (α := MatrixLinearNs192 x w), forall_and, and_assoc]
  simp only [e, prod_eq_lem_82 PolynomialRingsNs2010 measurableDef_2 em h1]
  exact core_arithmetic_eq_lem_17110 PolynomialRingsNs2010 h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
