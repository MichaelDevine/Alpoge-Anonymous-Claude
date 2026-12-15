module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNs2402Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J WittSubspaceNs754 T T' ι : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T] [Fintype T']
  {A : CoreArithmeticNs2606 x w} {PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w} (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w)
  (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

lemma core_arithmetic_eq_lem_15932 (r : Bool × CoreArithmeticNs1946 x w → ι) : TensorLiouvilleNs122 (x * w) fun z : ι → F => IsCoreArithmeticEqPred2136 fun q => z (r q) :=
  (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (r (false, k))) (LinearRecurrenceNs152.polynomialRingsDef_42 (r (true, k))) (LinearRecurrenceNs152.polynomialRingsDef_42 (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma core_arithmetic_eq_lem_24174 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (c : Bool ⊕ WittSubspaceNs754 → ι) (u : MatrixLinearNs192 x w → ι) (σ : PolynomialRingsNs1658 x w → ι)
    (y : CoreArithmeticNs1946 x w → ι) (t : Bool × CoreArithmeticNs1946 x w → ι) :
    TensorLiouvilleNs122 (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) fun z : ι → F =>
      val_exists_lem A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : TensorLiouvilleNs122 (card Q) fun z => propIndicator (∀ q, z (f q) = 0) :=
    (card_eq_lem_458 fun q => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) (LinearRecurrenceNs152.polynomialRingsDef_42 (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : TensorLiouvilleNs122 s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _)
  refine (core_arithmetic_eq_lem_6644 (LinearRecurrenceNs152.polynomialRingsDef_42 (c (.inl true))) (core_arithmetic_eq_lem_6644 (LinearRecurrenceNs152.polynomialRingsDef_42 (c (.inl false))) (hB false)
    ((hB true).mul (core_arithmetic_eq_lem_15932 t))) (((h0 u).core_arithmetic_eq_lem_264 (h0 σ)).mul (core_arithmetic_eq_lem_15932 t))).mono (by omega) fun z => ?_
  simp only [val_exists_lem, funext_iff, Pi.zero_apply]

lemma core_arithmetic_eq_lem_19188 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    TensorLiouvilleNs122 (card Q) fun z => propIndicator ((fun q => z (f q)) = g z) :=
  (card_eq_lem_458 (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (f q)) (LinearRecurrenceNs152.polynomialRingsDef_42 a) (LinearRecurrenceNs152.polynomialRingsDef_42 b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => core_arithmetic_eq_lem_7614 funext_iff.symm

lemma core_arithmetic_prop_lem_1246 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (hL : ∀ κ, TensorLiouvilleNs122 s' (PolynomialRingsNs2010 κ)) :
    TensorLiouvilleNs122 (card (Bool × CoreArithmeticNs2402 J x) + (card (Bool × CoreArithmeticNs2402 J x) +
      (card J * (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) + card (combinatoricsGraphDef_198 x) * s')))
      (matrixDef_200 A PolynomialRingsNs2010) := by
  refine tensor_liouville_eq_lem_960 ((core_arithmetic_eq_lem_19188 (fun q => .inr (.inr q)) ?_).mul
    ((core_arithmetic_eq_lem_19188 (fun q => .inl (.inr (.inr q))) ?_).mul ((card_prod_eq_lem_10 fun j => core_arithmetic_eq_lem_24174 hA _ _ _ _ _).mul
      (card_prod_eq_lem_10 fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _

lemma core_arithmetic_le_lem_6648 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, WittSubspaceNs1200 (i + 1) (i + 1 + 1) (PolynomialRingsNs2010 κ y) ∧ norm_integral_eq_of_measurable_lem D (PolynomialRingsNs2010 κ y) ≤ 2 ^ s')
    (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) :
    WittSubspaceNs1200 i (i + 2) (matrixDef_200 A PolynomialRingsNs2010 z) ∧ norm_integral_eq_of_measurable_lem D (matrixDef_200 A PolynomialRingsNs2010 z) ≤ 2 ^ (card J * (2 * s) + card (combinatoricsGraphDef_198 x) * s') := by
  have e (p) (a : ConvexMeasureNs1494) : norm_integral_eq_of_measurable_lem D (propIndicator p * a) ≤ norm_integral_eq_of_measurable_lem D a :=
    card_le_of_matrix_lem_6.trans (mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 ..) (convex_measure_le_lem_1518 p))
  unfold matrixDef_200 CoreArithmeticCatNs coreArithmeticDef_1986
  constructor
  · refine (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul ((TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.mul ?_ ?_))
    · exact (core_arithmetic_le_lem_5516 hA _ _).1.mono le_rfl (by omega)
    · exact WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (card_le_of_matrix_lem_6.trans ?_))
    rw [pow_add]
    refine mul_le_mul (core_arithmetic_le_lem_5516 hA _ _).2 ?_ (convex_measure_eq_zero_lem_728 ..) (by positivity)
    exact prod_le_lem_148 fun κ => (hL κ.2 _).2

lemma core_arithmetic_eq_lem_2738 (q : CombinatoricsGraphNs80 J x × ((Bool ⊕ T') ⊕ Fin w)) :
    LinearRecurrenceNs152 fun z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F => core_arithmetic_le_lem_14 measurableDef_2 em e z q := by
  have : Nonempty (complexAnalyticDef_22 J WittSubspaceNs754 T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine core_arithmetic_eq_lem_16948 e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact LinearRecurrenceNs152.polynomialRingsDef_42 _ | exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.const _

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
