module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixDetNe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace TensorLiouvilleNs94
variable {n J z : ℕ}

def sum_exists_of_lin_indep_lem (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev AlgClosureLoc10 (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def IsTensorLiouvilleExistsPred16 (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma artin_galois_exists_lem_144 {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => IsWittSubspaceLtPred2 n ((sum_exists_of_lin_indep_lem l).symm y), fun a => sum_exists_of_lin_indep_lem l fun r => a (r.castLE h), fun y => ?_,
    fun y r hr => dif_neg hr, fun a ha => funext fun r => ?_⟩
  · simp [IsWittSubspaceLtPred2]
  · by_cases hr : r < l
    · simp [IsWittSubspaceLtPred2, hr]
    · simp [IsWittSubspaceLtPred2, hr, ha r hr]

def IsTensorLiouvilleExistsPred2 (n p : ℕ) (ch : Option Bool) (e : AlgClosureLoc10 n) : F := propIndicator (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < IsTensorLiouvilleExistsPred16 n p b)
def IsTensorLiouvilleExistsPred40 (n : ℕ) (ch : Option Bool) (e : AlgClosureLoc10 n) : F := propIndicator (ch = none ∧ ∃ k, e.1 = .inr k)

lemma tensor_liouville_le_lem_118 (p : ℕ) (b : Bool) : wt (IsTensorLiouvilleExistsPred2 n p (some b)) ≤ IsTensorLiouvilleExistsPred16 n p b := by
  refine (card_le_card_of_injOn (t := range (IsTensorLiouvilleExistsPred16 n p b)) (fun e => e.2.1) (fun e he => ?_)
    fun e he e' matrix_linear_eq_zero_lem_1192 k => ?_).trans_eq (card_range _)
  · obtain ⟨_, ⟨⟩, -, k⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 (mem_filter.1 he).2
    exact mem_range.2 k
  · obtain ⟨_, ⟨⟩, linear_recurrence_eq_lem_486, -⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 (mem_filter.1 he).2
    obtain ⟨_, ⟨⟩, linear_recurrence_eq_lem_500, -⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 (mem_filter.1 matrix_linear_eq_zero_lem_1192).2
    exact Prod.ext (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500.symm) (Fin.ext k)
lemma tensor_liouville_eq_zero_lem_8 (p : ℕ) : wt (IsTensorLiouvilleExistsPred2 n p none) = 0 := by simp [wt, IsTensorLiouvilleExistsPred2]
lemma tensor_liouville_eq_zero_lem_60 (b : Bool) : wt (IsTensorLiouvilleExistsPred40 n (some b)) = 0 := by simp [wt, IsTensorLiouvilleExistsPred40]
lemma tensor_liouville_le_lem_166 : wt (IsTensorLiouvilleExistsPred40 n none) ≤ 4 * n := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 4 × Fin n))) (fun e => (e.1.elim (fun _ => 0) id, e.2))
    (fun e he => mem_univ _) fun e he e' matrix_linear_eq_zero_lem_1192 k => ?_).trans_eq (by simp)
  obtain ⟨-, a, linear_recurrence_eq_lem_486⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 (mem_filter.1 he).2
  obtain ⟨-, b, linear_recurrence_eq_lem_500⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 (mem_filter.1 matrix_linear_eq_zero_lem_1192).2
  simp only [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, Sum.elim_inr, id, Prod.mk.injEq] at k
  exact Prod.ext (by rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, k.1]) k.2

lemma tensor_liouville_prop_lem_122 {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => X) fourCycleEndpoints ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (AlgClosureLoc10 n → F) → SignType, ∀ x, (t x : ConvexMeasureNs1494) =
      ∑ d : Fin 4 → AlgClosureLoc10 n → F, propIndicator (IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred2 n p) d) * ∏ v, (T v (x v) (d v) : ConvexMeasureNs1494) := by
  obtain ⟨A, h1, h2⟩ := h
  generalize hl : (![p, p, n - p, n - p] : Fin 4 → ℕ) = ld at A h1 h2
  have h_diff_hyp_84 : ∀ s, ld s = IsTensorLiouvilleExistsPred16 n p (IsCoreArithmeticEqPred2272 s) := fun s => by subst hl; fin_cases s <;> rfl
  choose enc dec e1 e2 matrix_linear_eq_lem_9940 using fun s => artin_galois_exists_lem_144 (n := n) (l := ld s) (by
    rw [h_diff_hyp_84]; cases IsCoreArithmeticEqPred2272 s <;> simp [IsTensorLiouvilleExistsPred16, hp])
  let matrix_abs_le_lem_10 : AlgClosureLoc10 n → Prop := fun e => ∀ b, e.1 = .inl b → ¬ e.2 < IsTensorLiouvilleExistsPred16 n p b
  let H : ((s : Fin 4) → Fin (2 ^ ld s)) → Fin 4 → Fin n → F := fun y s => enc s (y s)
  refine ⟨fun v x d => if ∀ e, matrix_abs_le_lem_10 e → d e = 0 then A v x fun s => dec s fun r => d (.inl (IsCoreArithmeticEqPred2272 s), r) else 0,
    fun x => ?_⟩
  rw [show (t x : ConvexMeasureNs1494) = ∑ y : (s : Fin 4) → Fin (2 ^ ld s), ∏ v, (A v (x v) y : ConvexMeasureNs1494) by
    rw [h2]; push_cast; congr!]
  refine Fintype.sum_of_injective (fun y v e => e.1.elim (fun b => H y (tensorLiouvilleDef_30 v b) e.2) fun _ => 0)
    (fun y y' k => funext fun s => ?_) _ _ (fun d hd => ?_) fun y => ?_
  · have : H y s = H y' s := funext fun r => by
      simpa only [Sum.elim_inl, core_arithmetic_eq_lem_8198] using congrFun₂ k (IsMatrixDetNeZeroPred8 s) (.inl (IsCoreArithmeticEqPred2272 s), r)
    rw [← e1 s (y s), ← e1 s (y' s)]
    exact congrArg (dec s) this
  · by_contra coeff_ne_zero_of_val_lem
    have hc := prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    have hz : ∀ v e, matrix_abs_le_lem_10 e → d v e = 0 := fun v => by
      by_contra k
      exact prod_ne_zero_iff.1 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ _) (by beta_reduce; rw [if_neg k]; rfl)
    refine hd ⟨fun s => dec s fun r => d (IsMatrixDetNeZeroPred8 s) (.inl (IsCoreArithmeticEqPred2272 s), r), funext₂ fun v e => ?_⟩
    rcases e with ⟨b | k, r⟩
    swap
    · exact (hz v _ (by rintro _ ⟨⟩)).symm
    have k : ∀ s, H (fun s => dec s fun r => d (IsMatrixDetNeZeroPred8 s) (.inl (IsCoreArithmeticEqPred2272 s), r)) s = fun r => d (IsMatrixDetNeZeroPred8 s) (.inl (IsCoreArithmeticEqPred2272 s), r) :=
      fun s => matrix_linear_eq_lem_9940 s _ fun r hr => hz _ _ (by rintro _ ⟨⟩; rwa [← h_diff_hyp_84])
    simp only [Sum.elim_inl, k, core_arithmetic_eq_lem_25442]
    by_cases hr : r < IsTensorLiouvilleExistsPred16 n p b
    · refine hc (some b) _ (core_arithmetic_eq_zero_lem_194 ⟨b, rfl, rfl, hr⟩) _ _ ?_
      have := core_arithmetic_eq_lem_8198 (tensorLiouvilleDef_30 v b)
      rwa [core_arithmetic_eq_lem_25442] at this
    · rw [hz _ _ (by rintro _ ⟨⟩; exact hr), hz _ _ (by rintro _ ⟨⟩; exact hr)]
  · rw [core_arithmetic_eq_zero_lem_194, one_mul]
    · refine prod_congr rfl fun v _ => ?_
      beta_reduce
      rw [if_pos, h1 v (x v) y fun s => dec s fun r => H y (tensorLiouvilleDef_30 v (IsCoreArithmeticEqPred2272 s)) r]
      · rfl
      · intro s hs
        rw [(by decide : ∀ v s, (∃ b, fourCycleEndpoints s b = v) → tensorLiouvilleDef_30 v (IsCoreArithmeticEqPred2272 s) = s) v s hs]
        exact (e1 ..).symm
      · rintro ⟨b | k, r⟩ hd
        exacts [e2 _ _ r (by rw [h_diff_hyp_84, core_arithmetic_eq_lem_25442]; exact hd b rfl), rfl]
    · rintro ch ⟨a, r⟩ hm v v' hl
      obtain ⟨b, rfl, rfl, -⟩ := (@core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2 _).1 hm
      exact congrArg (H y · r) hl

def SumProdStruct2 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : AlgClosureLoc10 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma prod_eq_of_sum_lem_16 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → AlgClosureLoc10 n → F, propIndicator (IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred40 n) d) * ∏ v, mono i (SumProdStruct2 f v (x v) (d v)) = mono i (f x) := by
  rw [Fintype.sum_eq_single (fun _ e => e.1.elim (fun _ => 0) fun k => x k e.2) fun d hd => ?_]
  · rw [core_arithmetic_eq_zero_lem_194, one_mul]
    · simp [SumProdStruct2, Fin.prod_univ_four, tensor_liouville_eq_zero_lem_16]
    · exact fun _ _ _ _ _ _ => rfl
  · by_contra coeff_ne_zero_of_val_lem
    have hc := prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    have hz := fun v => prod_ne_zero_iff.1 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem) v (mem_univ _)
    simp only [SumProdStruct2, tensor_liouville_eq_lem_558] at hz
    refine hd (funext₂ fun v e => ?_)
    rcases e with ⟨b | k, r⟩
    · exact (prod_eq_lem_388 (left_ne_zero_of_mul (hz v))).1 b r
    · exact (hc none _ (core_arithmetic_eq_zero_lem_194 ⟨rfl, k, rfl⟩) v k trivial).trans ((prod_eq_lem_388 (left_ne_zero_of_mul (hz k))).2 r)

def MatrixLinearNs2528 (st : ComplexAnalyticNs18 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => propIndicator (∃ a, st = .inr (some (c, a)))) fun b => cond b (propIndicator (∃ j, st = .inl j)) (propIndicator (st = .inr none))
def IsTensorLiouvilleIffPred2 (κ : ℕ) (s : tensorLiouvilleDef_140) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma tensor_liouville_iff_lem_14 {IsCoreArithmeticEqPred2670 : Type} [Fintype IsCoreArithmeticEqPred2670] (κ : ℕ) (s : tensorLiouvilleDef_140) (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) :
    (∀ k, IsTensorLiouvilleIffPred2 κ s k (wt fun b => MatrixLinearNs2528 (st b) k)) ↔ MatrixLinearNs2364 κ s st := by
  have h1 : ∀ c, (wt fun b => MatrixLinearNs2528 (st b) (.inl c)) = polynomial_rings_dvd_of_mvpoly_poly_lem st c := fun c => by
    simp only [wt, polynomial_rings_dvd_of_mvpoly_poly_lem, MatrixLinearNs2528, Sum.elim_inl, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2]
  have h2 : (wt fun b => MatrixLinearNs2528 (st b) (.inr false)) = 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [wt, MatrixLinearNs2528, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2]
  have h3 : (wt fun b => MatrixLinearNs2528 (st b) (.inr true)) = 0 ↔ ∀ b j, st b ≠ .inl j := by
    simp [wt, MatrixLinearNs2528, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2]
  rcases s with _ | _ | _ <;>
    simp only [IsTensorLiouvilleIffPred2, MatrixLinearNs2364, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, h1, Option.elim, cond, Sum.elim_inl,
      Sum.elim_inr, h2, h3] <;> simp <;> tauto

lemma abs_le_lem_414 {IsCoreArithmeticEqPred2670 : Type} [Fintype IsCoreArithmeticEqPred2670] {κ : ℕ} {st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z} (h : MatrixLinearNs2364 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (card_le_card (t := univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
    univ.filter fun b => ∃ k, st b = .inr (some (1, k))) fun b hb => ?_).trans
    ((card_union_le _ _).trans (by unfold polynomial_rings_dvd_of_mvpoly_poly_lem at h3 h4; omega))
  have h5 : ¬ ∃ k, st b = .inr (some (2, k)) := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 h2) (mem_univ b)
  have core_arithmetic_eq_lem_23628 := h1 b
  simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
  rcases e : st b with j | _ | ⟨c, k⟩
  · simp [e] at hb
  · exact absurd e core_arithmetic_eq_lem_23628
  · fin_cases c <;> simp_all

theorem core_arithmetic_eq_lem_5154 {B : WittSubspaceNs122 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : WittSubspaceNs1120 (ComplexAnalyticNs18 J z) (AlgClosureLoc10 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = MatrixLinearNs2528 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => sum_exists_of_lin_indep_lem n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hw using hG
  choose T hT using fun j => tensor_liouville_prop_lem_122 (hp j) (hw j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o x =>
    o.elim (if I fun v => sum_exists_of_lin_indep_lem n (x v) then (1, 0) else (0, 0)) fun d => B.IsCombinatoricsGraphIffPred lo hi d.1 d.2 fun v => sum_exists_of_lin_indep_lem n (x v)
  have hf : ∀ o x, |(f o x).2| ≤ R := by
    rintro (_ | ⟨c, k⟩) x
    · simp only [f, Option.elim]
      split_ifs <;> simp
    · have := k.2
      fin_cases c <;> simp [f, WittSubspaceNs122.IsCombinatoricsGraphIffPred, abs_le] <;> omega
  refine ⟨⟨Sum.elim (fun j => IsTensorLiouvilleExistsPred2 n (p j)) fun _ => IsTensorLiouvilleExistsPred40 n, MatrixLinearNs2528, fun v => Sum.elim
    (fun j x d => (T j v (sum_exists_of_lin_indep_lem n x) d, if v = 0 then -B.h j else 0)) fun o => SumProdStruct2 (f o) v⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rintro i (j | o) x
    · simp only [WittSubspaceNs1120.term, WittSubspaceNs122.term, Sum.elim_inl, hT, sum_mul, mul_assoc]
      refine sum_congr rfl fun d _ => congrArg _ ?_
      simp only [abs_lt_lem_478 i (T ..), prod_mul_distrib]
      simp [Fin.prod_univ_four, tensor_liouville_eq_zero_lem_16]
    · refine (prod_eq_of_sum_lem_16 i (f o) x).trans ?_
      rcases o with _ | d
      · exact (tensor_liouville_eq_lem_558 ..).trans (by rw [tensor_liouville_eq_zero_lem_16]; exact mul_one _)
      · rfl
  · rintro (j | o)
    · have := hp j
      exact (add_le_add (tensor_liouville_le_lem_118 _ false) (tensor_liouville_le_lem_118 _ true)).trans (by simp only [IsTensorLiouvilleExistsPred16, cond]; omega)
    · simp [tensor_liouville_eq_zero_lem_60]
  · rintro (j | o)
    · exact (tensor_liouville_eq_zero_lem_8 _).le
    · exact tensor_liouville_le_lem_166
  · rintro v (j | o) x d
    · have := hB.1 j
      simp only [Sum.elim_inl]
      split_ifs
      · rw [abs_le]; omega
      · simp
    · simp only [Sum.elim_inr, SumProdStruct2]
      split_ifs
      exacts [hf _ _, by simp, by simp]

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
