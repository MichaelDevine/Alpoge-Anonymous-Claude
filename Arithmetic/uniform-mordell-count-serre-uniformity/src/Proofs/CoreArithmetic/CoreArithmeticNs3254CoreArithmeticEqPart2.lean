module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNs2402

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
  {A : CoreArithmeticNs2606 x w} {PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w} (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

lemma core_arithmetic_eq_lem_15932 (r : Bool × CoreArithmeticNs1946 x w → ι) : TensorLiouvilleNs122 (x * w) fun z : ι → F => IsCoreArithmeticEqPred2136 fun q => z (r q) := by
  simpa [IsCoreArithmeticEqPred2136] using card_eq_lem_458 fun k : CoreArithmeticNs1946 x w => tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (r (false, k))) (.polynomialRingsDef_42 (r (true, k))) (.polynomialRingsDef_42 (r (true, k)))
    fun a b _ => a = b

lemma core_arithmetic_eq_lem_24174 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (c : Bool ⊕ WittSubspaceNs754 → ι) (u : MatrixLinearNs192 x w → ι) (σ : PolynomialRingsNs1658 x w → ι) (y : CoreArithmeticNs1946 x w → ι)
    (t : Bool × CoreArithmeticNs1946 x w → ι) : TensorLiouvilleNs122 (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) fun z : ι → F =>
      val_exists_lem A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, TensorLiouvilleNs122 s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .polynomialRingsDef_42 _)
  exact tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_6644 (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_6644 (.polynomialRingsDef_42 _) (a _) ((a _).mul (core_arithmetic_eq_lem_15932 t)))
    ((tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (fun _ => .polynomialRingsDef_42 _) fun _ => .const _) (core_arithmetic_eq_lem_4814 (fun _ => .polynomialRingsDef_42 _) fun _ => .const _)).mul (core_arithmetic_eq_lem_15932 t)))
    (by omega)

lemma core_arithmetic_eq_lem_19188 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    TensorLiouvilleNs122 (card Q) fun z => propIndicator ((fun q => z (f q)) = g z) := by
  refine (card_eq_lem_458 (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => core_arithmetic_eq_lem_7614 funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (f q)) (.polynomialRingsDef_42 (f q)) (.polynomialRingsDef_42 (f q)) fun a _ _ => a = 0,
    tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 (f q)) (.polynomialRingsDef_42 a) (.polynomialRingsDef_42 b) fun a b c => a = b * c]

lemma core_arithmetic_prop_lem_1246 (hA : ∀ b, TensorLiouvilleNs122 s (A b)) (hL : ∀ κ, TensorLiouvilleNs122 s' (PolynomialRingsNs2010 κ)) :
    TensorLiouvilleNs122 (card (Bool × CoreArithmeticNs2402 J x) + (card (Bool × CoreArithmeticNs2402 J x) +
      (card J * (200 * (s + x * w + card (MatrixLinearNs192 x w) + card (PolynomialRingsNs1658 x w))) + card (combinatoricsGraphDef_198 x) * s'))) (matrixDef_200 A PolynomialRingsNs2010) := by
  refine (core_arithmetic_eq_lem_19188 _ ?_).mul ((core_arithmetic_eq_lem_19188 (ι := complexAnalyticDef_22 J WittSubspaceNs754 T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((card_prod_eq_lem_10 fun j => core_arithmetic_eq_lem_24174 (ι := complexAnalyticDef_22 J WittSubspaceNs754 T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (card_prod_eq_lem_10 fun κ : combinatoricsGraphDef_198 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .polynomialRingsDef_42 _

lemma core_arithmetic_le_lem_6648 (hA : ∀ b y, WittSubspaceNs1200 i (i + 1) (A b y) ∧ norm_integral_eq_of_measurable_lem D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, WittSubspaceNs1200 (i + 1) (i + 1 + 1) (PolynomialRingsNs2010 κ y) ∧ norm_integral_eq_of_measurable_lem D (PolynomialRingsNs2010 κ y) ≤ 2 ^ s') (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) :
    WittSubspaceNs1200 i (i + 2) (matrixDef_200 A PolynomialRingsNs2010 z) ∧ norm_integral_eq_of_measurable_lem D (matrixDef_200 A PolynomialRingsNs2010 z) ≤ 2 ^ (card J * (2 * s) + card (combinatoricsGraphDef_198 x) * s') := by
  refine ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul ((TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (((core_arithmetic_le_lem_5516 hA _ _).1.mono le_rfl (by omega)).mul
    (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [matrixDef_200, mul_comm, coreArithmeticDef_1986, mul_comm (propIndicator _), pow_add]
  exact prod_le_lem_54 (prod_le_lem_54 (card_le_of_matrix_lem_6.trans (mul_le_mul (core_arithmetic_le_lem_5516 hA _ _).2 (prod_le_lem_148 fun κ => (hL ..).2)
    (convex_measure_eq_zero_lem_728 ..) (by positivity))) _) _

lemma core_arithmetic_eq_lem_2738 (q : CombinatoricsGraphNs80 J x × ((Bool ⊕ T') ⊕ Fin w)) : LinearRecurrenceNs152 fun z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F => core_arithmetic_le_lem_14 measurableDef_2 em e z q := by
  have : Nonempty (complexAnalyticDef_22 J WittSubspaceNs754 T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine core_arithmetic_eq_lem_16948 e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .polynomialRingsDef_42 _
    | exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const _

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
