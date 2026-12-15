module

public import Proofs.TensorLiouville.PlaquetteModelsValuesWittSubspaceNs122
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev CoreArithmeticNs2402 := Fin 3 ⊕ Bool
abbrev fail {MatrixLinearNs1586 : Type} : CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 := .inl (.inr true)

variable {J z κ : ℕ} {IsCoreArithmeticEqPred2670 MatrixLinearNs1586 : Type} [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586]

def complex_analytic_mem_lem (st : ComplexAnalyticNs18 J z) (f : CoreArithmeticNs2402) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def IsTensorLiouvilleLtPred2 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (st : ComplexAnalyticNs18 J z) : CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F := Sum.elim (fun f => propIndicator (complex_analytic_mem_lem st f)) (nm st)

lemma inj_eq_lem_188 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) : (IsTensorLiouvilleLtPred2 nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma tensor_liouville_iff_lem_36 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (st : ComplexAnalyticNs18 J z) (f : CoreArithmeticNs2402) : IsTensorLiouvilleLtPred2 nm st (.inl f) = 1 ↔ complex_analytic_mem_lem st f :=
  @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _

def combinatoricsGraphDef_36 (c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) (f : CoreArithmeticNs2402) : ℕ := #{b | c b (.inl f) = 1}
def tensorLiouvilleDef_110 (κ m : ℕ) (s : tensorLiouvilleDef_140) (f : CoreArithmeticNs2402) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def tensorLiouvilleDef_62 (κ m : ℕ) (s : tensorLiouvilleDef_140) (f : CoreArithmeticNs2402) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def TensorLiouvilleNs76 (κ : ℕ) (s : tensorLiouvilleDef_140) (c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) : Prop :=
  ∀ f, tensorLiouvilleDef_110 κ (card IsCoreArithmeticEqPred2670) s f ≤ combinatoricsGraphDef_36 c f ∧ combinatoricsGraphDef_36 c f ≤ tensorLiouvilleDef_62 κ (card IsCoreArithmeticEqPred2670) s f

lemma TensorLiouvilleNs76.abs_le_lem_312 {c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (h : TensorLiouvilleNs76 κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma tensor_liouville_iff_lem_10 (c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) (f : CoreArithmeticNs2402) : combinatoricsGraphDef_36 c f ≤ card IsCoreArithmeticEqPred2670 := card_le_univ _

lemma tensor_liouville_iff_lem_16 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (s : tensorLiouvilleDef_140) (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) :
    TensorLiouvilleNs76 κ s (fun b => IsTensorLiouvilleLtPred2 nm (st b)) ↔ MatrixLinearNs2364 κ s st := by
  have e1 : ∀ c, combinatoricsGraphDef_36 (fun b => IsTensorLiouvilleLtPred2 nm (st b)) (.inl c) = polynomial_rings_dvd_of_mvpoly_poly_lem st c := fun c => by
    simp only [combinatoricsGraphDef_36, polynomial_rings_dvd_of_mvpoly_poly_lem, tensor_liouville_iff_lem_36]; convert rfl; rfl
  have e2 : combinatoricsGraphDef_36 (fun b => IsTensorLiouvilleLtPred2 nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [combinatoricsGraphDef_36, tensor_liouville_iff_lem_36, complex_analytic_mem_lem]
  have matrix_linear_eq_lem_9940 : card IsCoreArithmeticEqPred2670 ≤ combinatoricsGraphDef_36 (fun b => IsTensorLiouvilleLtPred2 nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(tensor_liouville_iff_lem_10 _ _).ge_iff_eq, combinatoricsGraphDef_36, ← card_univ, card_filter_eq_iff]
    simp [tensor_liouville_iff_lem_36, complex_analytic_mem_lem]
  have matrix_linear_eq_lem_662 : (∀ b, st b ≠ .inr none) → polynomial_rings_dvd_of_mvpoly_poly_lem st 2 = 0 →
      combinatoricsGraphDef_36 (fun b => IsTensorLiouvilleLtPred2 nm (st b)) (.inr true) ≤ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 + polynomial_rings_dvd_of_mvpoly_poly_lem st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [polynomial_rings_dvd_of_mvpoly_poly_lem, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [tensor_liouville_iff_lem_36, mem_filter, mem_univ, true_and, complex_analytic_mem_lem, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := tensor_liouville_iff_lem_10 fun b => IsTensorLiouvilleLtPred2 nm (st b)
  have convexMeasureDef_642 := l (.inl 0); have l1 := l (.inl 1); have sqrtNormIntegralDef := l (.inl 2)
  have core_arithmetic_le_lem_1308 := l (.inr true); have core_arithmetic_le_lem_2090 := l (.inr false)
  rw [e1] at convexMeasureDef_642 l1 sqrtNormIntegralDef
  rcases s with _ | _ | _ <;>
    simp only [TensorLiouvilleNs76, MatrixLinearNs2364, tensorLiouvilleDef_110, tensorLiouvilleDef_62, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, matrix_linear_eq_lem_9940, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := matrix_linear_eq_lem_662 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, core_arithmetic_le_lem_2090, h.1, core_arithmetic_le_lem_1308⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, core_arithmetic_le_lem_1308⟩⟩

lemma prod_prop_of_sum_lem_2 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (s : tensorLiouvilleDef_140) (T : IsCoreArithmeticEqPred2670 → (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) → ConvexMeasureNs1494)
    (hT : ∀ b c, (¬ ∃ st, IsTensorLiouvilleLtPred2 nm st = c) → T b c = 0) :
    ∑ c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F, propIndicator (TensorLiouvilleNs76 κ s c) * ∏ b, T b (c b) =
      ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator (MatrixLinearNs2364 κ s st) * ∏ b, T b (IsTensorLiouvilleLtPred2 nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) b => IsTensorLiouvilleLtPred2 nm (st b))
    (fun a b h => funext fun i => inj_eq_lem_188 nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra coeff_ne_zero_of_val_lem
    have : ∀ b, ∃ st, IsTensorLiouvilleLtPred2 nm st = c b := fun b => by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [core_arithmetic_eq_lem_7614 (tensor_liouville_iff_lem_16 nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma abs_le_lem_1980 {w : ℕ} {act : (ι → F) → IsCoreArithmeticEqPred2670 → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (hw : card IsCoreArithmeticEqPred2670 < 2 ^ (w + 1))
    (lo hi : ℕ) : TensorLiouvilleNs122 (40 * (card IsCoreArithmeticEqPred2670 + 1) * (w + 1)) fun x =>
      propIndicator (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card IsCoreArithmeticEqPred2670
  · refine (tensor_liouville_eq_lem_780 (core_arithmetic_le_lem_6278 (n := card IsCoreArithmeticEqPred2670 - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (core_arithmetic_le_lem_6278 (n := min hi (card IsCoreArithmeticEqPred2670)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => core_arithmetic_eq_lem_7614 ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases core_arithmetic_eq_zero_lem_560 (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : IsCoreArithmeticEqPred2670 → F, matrix_linear_le_lem_368 (a · = 1) (card IsCoreArithmeticEqPred2670) = #{b | a b = 1} := fun a => by rw [abs_eq_lem_686]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => core_arithmetic_eq_lem_7614 ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma tensor_liouville_eq_lem_640 {w : ℕ} {c : (ι → F) → IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (hc : ∀ j k, LinearRecurrenceNs152 (c · j k)) (hw : card IsCoreArithmeticEqPred2670 < 2 ^ (w + 1))
    (s : tensorLiouvilleDef_140) : TensorLiouvilleNs122 (200 * (card IsCoreArithmeticEqPred2670 + 1) * (w + 1)) fun x => propIndicator (TensorLiouvilleNs76 κ s (c x)) :=
  tensor_liouville_eq_lem_548 (card_eq_lem_458 fun f : CoreArithmeticNs2402 => abs_le_lem_1980 (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma TensorLiouvilleStruct40 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.ConvexMeasureNs74 j φ → ∀ t, TensorLiouvilleNs122 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let IsCoreArithmeticExistsPred526 : T → T → F := fun t => Pi.single t 1
  have hs : IsCoreArithmeticExistsPred526.Injective := fun t t' h => by
    by_contra coeff_ne_zero_of_val_lem
    simpa [IsCoreArithmeticExistsPred526, coeff_ne_zero_of_val_lem] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun IsCoreArithmeticExistsPred526 fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.ConvexMeasureNs74 j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 hV (g := fun u => Sum.elim (IsCoreArithmeticExistsPred526 t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
