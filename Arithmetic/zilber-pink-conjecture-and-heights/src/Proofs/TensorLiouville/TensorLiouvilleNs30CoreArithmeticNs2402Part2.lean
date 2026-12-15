module
public import Proofs.TensorLiouville.PlaquetteModelsValuesWittSubspaceNs122Part2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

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

lemma inj_eq_lem_188 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) : (IsTensorLiouvilleLtPred2 nm).Injective := fun _ _ h =>
  nm.injective (funext fun k => congrFun h (.inr k))
lemma tensor_liouville_iff_lem_36 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (st : ComplexAnalyticNs18 J z) (f : CoreArithmeticNs2402) : IsTensorLiouvilleLtPred2 nm st (.inl f) = 1 ↔ complex_analytic_mem_lem st f := @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _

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
  have hc (f : CoreArithmeticNs2402) : combinatoricsGraphDef_36 (fun b => IsTensorLiouvilleLtPred2 nm (st b)) f = #{b | complex_analytic_mem_lem (st b) f} := by simp only [combinatoricsGraphDef_36, tensor_liouville_iff_lem_36]
  have ht : (∀ b, st b ≠ .inr none) ↔ #{b | st b = .inr none} = 0 := by simp [card_eq_zero, filter_eq_empty_iff]
  have hg : (∀ b j, st b ≠ .inl j) ↔ card IsCoreArithmeticEqPred2670 ≤ #{b | ∀ j, st b ≠ .inl j} := by
    rw [← card_univ, (card_filter_le _ _).ge_iff_eq, card_filter_eq_iff]; simp
  have hfl : #{b | ∀ j, st b ≠ .inl j} ≤ card IsCoreArithmeticEqPred2670 := card_le_univ _
  have hn : #{b | st b = .inr none} ≤ card IsCoreArithmeticEqPred2670 := card_le_univ _
  have hd (c : Fin 3) : polynomial_rings_dvd_of_mvpoly_poly_lem st c ≤ card IsCoreArithmeticEqPred2670 := card_le_univ _
  have hu : #{b | st b = .inr none} = 0 → polynomial_rings_dvd_of_mvpoly_poly_lem st 2 = 0 → #{b | ∀ j, st b ≠ .inl j} ≤ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 + polynomial_rings_dvd_of_mvpoly_poly_lem st 1 := by
    intro h1 h2
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies] at h1
    simp only [polynomial_rings_dvd_of_mvpoly_poly_lem, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_exists] at h2
    simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
    rcases hs : st b with j | _ | ⟨c, k⟩
    · exact absurd hs (hb j)
    · exact (h1 hs).elim
    · fin_cases c
      · exact .inl ⟨k, rfl⟩
      · exact .inr ⟨k, rfl⟩
      · exact (h2 k hs).elim
  have e0 (c : Fin 3) : #{b | complex_analytic_mem_lem (st b) (.inl c)} = polynomial_rings_dvd_of_mvpoly_poly_lem st c := by
    unfold polynomial_rings_dvd_of_mvpoly_poly_lem; congr 1; ext; simp [complex_analytic_mem_lem]
  have e1 : #{b | complex_analytic_mem_lem (st b) (.inr false)} = #{b | st b = .inr none} := by
    congr 1; ext; simp [complex_analytic_mem_lem]
  have e2 : #{b | complex_analytic_mem_lem (st b) (.inr true)} = #{b | ∀ j, st b ≠ .inl j} := by
    congr 1; ext; simp [complex_analytic_mem_lem]
  rcases s with _ | _ | _ <;>
    simp only [TensorLiouvilleNs76, MatrixLinearNs2364, tensorLiouvilleDef_110, tensorLiouvilleDef_62, hc, e0, e1, e2, Sum.forall, Fin.forall_fin_succ, Bool.forall_bool, ht, hg,
      Option.elim, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.forall_iff, and_true, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  all_goals have := hd 0; have := hd 1; have := hd 2; omega

lemma prod_prop_of_sum_lem_2 (nm : ComplexAnalyticNs18 J z ↪ (MatrixLinearNs1586 → F)) (s : tensorLiouvilleDef_140) (T : IsCoreArithmeticEqPred2670 → (CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F) → ConvexMeasureNs1494)
    (hT : ∀ b c, (¬ ∃ st, IsTensorLiouvilleLtPred2 nm st = c) → T b c = 0) :
    ∑ c : IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F, propIndicator (TensorLiouvilleNs76 κ s c) * ∏ b, T b (c b) =
      ∑ st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z, propIndicator (MatrixLinearNs2364 κ s st) * ∏ b, T b (IsTensorLiouvilleLtPred2 nm (st b)) := by
  symm
  refine Fintype.sum_of_injective (fun st b => IsTensorLiouvilleLtPred2 nm (st b))
    (fun _ _ h => funext fun b => inj_eq_lem_188 nm (congrFun h b)) _ _ (fun c hc => ?_) fun st => by rw [tensor_liouville_iff_lem_16]
  obtain ⟨b, hb⟩ : ∃ b, ¬ ∃ st, IsTensorLiouvilleLtPred2 nm st = c b := by
    by_contra! h
    exact hc ⟨fun b => (h b).choose, funext fun b => (h b).choose_spec⟩
  rw [prod_eq_zero (mem_univ b) (hT b _ hb), mul_zero]

variable [Val] {ι : Type} [Nonempty ι]

lemma abs_le_lem_1980 {w : ℕ} {act : (ι → F) → IsCoreArithmeticEqPred2670 → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (hw : card IsCoreArithmeticEqPred2670 < 2 ^ (w + 1))
    (lo hi : ℕ) : TensorLiouvilleNs122 (40 * (card IsCoreArithmeticEqPred2670 + 1) * (w + 1)) fun x =>
      propIndicator (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hl : lo ≤ card IsCoreArithmeticEqPred2670
  · have hn (j : IsCoreArithmeticEqPred2670) : LinearRecurrenceNs152 fun x => act x j + 1 := by
      obtain ⟨i, φ, h⟩ := ha j
      exact ⟨i, fun a => φ a + 1, fun x => congrArg (· + 1) (h x)⟩
    have h1 := core_arithmetic_le_lem_6278 hn hw (n := card IsCoreArithmeticEqPred2670 - lo) (by omega)
    have h2 := core_arithmetic_le_lem_6278 ha hw (n := min hi (card IsCoreArithmeticEqPred2670)) (by omega)
    refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_780 h1 h2) (le_of_eq (by ring))) fun x => core_arithmetic_eq_lem_7614 ?_
    have linear_recurrence_eq_lem_486 : matrix_linear_le_lem_368 (fun b => act x b = 1) (card IsCoreArithmeticEqPred2670) = #{b | act x b = 1} := by
      rw [abs_eq_lem_686]; congr
    have linear_recurrence_eq_lem_500 : matrix_linear_le_lem_368 (fun b => act x b + 1 = 1) (card IsCoreArithmeticEqPred2670) = #{b | ¬ act x b = 1} := by
      rw [abs_eq_lem_686]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      rcases core_arithmetic_eq_zero_lem_560 (act x b) with h | h <;> rw [h] <;> decide
    have := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    rw [card_univ] at this
    omega
  · have hk : LinearRecurrenceNs152 fun _ : ι → F => (0 : F) := ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
    refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 hk hk hk fun _ _ _ => False) (Nat.one_le_iff_ne_zero.2 (by positivity)))
      fun x => core_arithmetic_eq_lem_7614 ?_
    have : #{b | act x b = 1} ≤ card IsCoreArithmeticEqPred2670 := card_le_univ _
    simp only [iff_false]
    omega

lemma tensor_liouville_eq_lem_640 {w : ℕ} {c : (ι → F) → IsCoreArithmeticEqPred2670 → CoreArithmeticNs2402 ⊕ MatrixLinearNs1586 → F} (hc : ∀ j k, LinearRecurrenceNs152 (c · j k)) (hw : card IsCoreArithmeticEqPred2670 < 2 ^ (w + 1))
    (s : tensorLiouvilleDef_140) : TensorLiouvilleNs122 (200 * (card IsCoreArithmeticEqPred2670 + 1) * (w + 1)) fun x => propIndicator (TensorLiouvilleNs76 κ s (c x)) :=
  tensor_liouville_eq_lem_548 (card_eq_lem_458 fun f => abs_le_lem_1980 (act := fun x b => c x b (.inl f)) (fun b => hc b (.inl f)) hw
    (tensorLiouvilleDef_110 κ (card IsCoreArithmeticEqPred2670) s f) (tensorLiouvilleDef_62 κ (card IsCoreArithmeticEqPred2670) s f))
    (le_of_eq (by simp only [CoreArithmeticNs2402, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; ring))

omit [Val] [Nonempty ι] in
lemma TensorLiouvilleStruct40 {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.ConvexMeasureNs74 j φ → ∀ t, TensorLiouvilleNs122 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T ⊕ A) (β := Fin a) (by simpa using ha)
  let IsCoreArithmeticExistsPred526 : T → T → F := fun t t' => propIndicator (t' = t)
  have hs : IsCoreArithmeticExistsPred526.Injective := fun t t' h => by
    have := congrFun h t
    simp only [IsCoreArithmeticExistsPred526, core_arithmetic_eq_zero_lem_194 rfl] at this
    exact (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 this.symm
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun y => ψ (Function.invFun IsCoreArithmeticExistsPred526 (y ∘ .inl)) (y ∘ .inr)
  refine ⟨fun v => ψ' (v ∘ e), fun v => ⟨_, _, rfl⟩, fun V j ⟨tb, artin_galois_le_lem_2990, core_arithmetic_eq_lem_15176, hφ⟩ t => ?_⟩
  have hh : V.ConvexMeasureNs74 j ψ' := ⟨tb, e.trans artin_galois_le_lem_2990, core_arithmetic_eq_lem_15176, hφ⟩
  have hg (k : T ⊕ A) : LinearRecurrenceNs152 fun u : A → F => Sum.elim (IsCoreArithmeticExistsPred526 t) u k := by
    rcases k with t' | k
    · exact ⟨Classical.arbitrary A, fun _ => IsCoreArithmeticExistsPred526 t t', fun _ => rfl⟩
    · exact ⟨k, id, fun _ => rfl⟩
  refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 hh hg) fun u => ?_
  simp only [ψ']
  congr
  exact (Function.leftInverse_invFun hs t).symm

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
