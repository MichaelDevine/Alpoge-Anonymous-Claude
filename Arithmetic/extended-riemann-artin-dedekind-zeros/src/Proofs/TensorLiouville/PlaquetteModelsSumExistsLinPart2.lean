module
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixDetNePart2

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
  refine ⟨fun y => IsWittSubspaceLtPred2 n ((sum_exists_of_lin_indep_lem l).symm y), fun a => sum_exists_of_lin_indep_lem l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [IsWittSubspaceLtPred2]
  · simp [IsWittSubspaceLtPred2, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [IsWittSubspaceLtPred2, hr]
    · simp [IsWittSubspaceLtPred2, hr, ha r hr]

def IsTensorLiouvilleExistsPred2 (n p : ℕ) (ch : Option Bool) (e : AlgClosureLoc10 n) : F := propIndicator (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < IsTensorLiouvilleExistsPred16 n p b)
def IsTensorLiouvilleExistsPred40 (n : ℕ) (ch : Option Bool) (e : AlgClosureLoc10 n) : F := propIndicator (ch = none ∧ ∃ k, e.1 = .inr k)

lemma tensor_liouville_le_lem_118 (p : ℕ) (b : Bool) : wt (IsTensorLiouvilleExistsPred2 n p (some b)) ≤ IsTensorLiouvilleExistsPred16 n p b := by
  have key : ∀ e, e ∈ ({e | IsTensorLiouvilleExistsPred2 n p (some b) e = 1} : Finset (AlgClosureLoc10 n)) → e.1 = .inl b ∧ (e.2 : ℕ) < IsTensorLiouvilleExistsPred16 n p b := by
    intro e he; rw [mem_filter, IsTensorLiouvilleExistsPred2, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : AlgClosureLoc10 n | IsTensorLiouvilleExistsPred2 n p (some b) e = 1} ≤ #(range (IsTensorLiouvilleExistsPred16 n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' matrix_linear_eq_zero_lem_1192 hee => Prod.ext ((key e he).1.trans (key e' matrix_linear_eq_zero_lem_1192).1.symm) (Fin.ext hee))
    _ = IsTensorLiouvilleExistsPred16 n p b := card_range _
lemma tensor_liouville_eq_zero_lem_8 (p : ℕ) : wt (IsTensorLiouvilleExistsPred2 n p none) = 0 := by
  simp [wt, IsTensorLiouvilleExistsPred2, propIndicator]
lemma tensor_liouville_eq_zero_lem_60 (b : Bool) : wt (IsTensorLiouvilleExistsPred40 n (some b)) = 0 := by
  simp [wt, IsTensorLiouvilleExistsPred40, propIndicator]
lemma tensor_liouville_le_lem_166 : wt (IsTensorLiouvilleExistsPred40 n none) ≤ 4 * n := by
  unfold wt
  calc #{e : AlgClosureLoc10 n | IsTensorLiouvilleExistsPred40 n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, IsTensorLiouvilleExistsPred40, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma tensor_liouville_prop_lem_122 {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => X) fourCycleEndpoints ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (AlgClosureLoc10 n → F) → SignType, ∀ x, (t x : ConvexMeasureNs1494) =
      ∑ d : Fin 4 → AlgClosureLoc10 n → F, propIndicator (IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred2 n p) d) * ∏ v, (T v (x v) (d v) : ConvexMeasureNs1494) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = IsTensorLiouvilleExistsPred16 n p (IsCoreArithmeticEqPred2272 s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases IsCoreArithmeticEqPred2272 s <;> simp [IsTensorLiouvilleExistsPred16, hp]
  choose enc dec hde h_norm_hyp_18 hed using fun s => artin_galois_exists_lem_144 (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, fourCycleEndpoints s b = v → tensorLiouvilleDef_30 v (IsCoreArithmeticEqPred2272 s) = s := by decide
  have artin_galois_eq_lem_3870 : ∀ v b, tensorLiouvilleDef_30 (IsMatrixDetNeZeroPred8 (tensorLiouvilleDef_30 v b)) b = tensorLiouvilleDef_30 v b := fun v b => by
    have := core_arithmetic_eq_lem_8198 (tensorLiouvilleDef_30 v b); rwa [core_arithmetic_eq_lem_25442] at this
  refine ⟨fun v x val_iff_lem_160 => if ∀ e : AlgClosureLoc10 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < IsTensorLiouvilleExistsPred16 n p b) → val_iff_lem_160 e = 0 then
    A v x fun s => dec s fun r => val_iff_lem_160 (.inl (IsCoreArithmeticEqPred2272 s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → AlgClosureLoc10 n → F := fun y v e =>
    Sum.elim (fun b => enc (tensorLiouvilleDef_30 v b) (y (tensorLiouvilleDef_30 v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' h_step_hyp_19990; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun h_step_hyp_19990 (IsMatrixDetNeZeroPred8 s)) (.inl (IsCoreArithmeticEqPred2272 s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [core_arithmetic_eq_lem_8198] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra coeff_ne_zero_of_val_lem; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have hT : ∀ v, ∀ e : AlgClosureLoc10 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < IsTensorLiouvilleExistsPred16 n p b) → d v e = 0 := by
      intro v; by_contra core_arithmetic_eq_lem_15176; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [core_arithmetic_eq_lem_15176, ↓reduceIte, SignType.coe_zero]
    have hC' : IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred2 n p) d := PlaquetteModels.prod_eq_lem_388 hC
    refine ⟨fun s => dec s fun r => d (IsMatrixDetNeZeroPred8 s) (.inl (IsCoreArithmeticEqPred2272 s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [core_arithmetic_eq_lem_25442]
        by_cases hr : (r : ℕ) < IsTensorLiouvilleExistsPred16 n p b
        · exact hC' (some b) (.inl b, r) (by rw [IsTensorLiouvilleExistsPred2, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2]; exact ⟨b, rfl, rfl, hr⟩) _ v (artin_galois_eq_lem_3870 v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', h_step_hyp_15236⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' h_step_hyp_15236
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have h_eq_hyp_934 : IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred2 n p) (φ y) := by
      intro ch e he v v' h_eq_hyp_9068; rcases ch with _ | b
      · simp [IsTensorLiouvilleExistsPred2, propIndicator] at he
      · rw [IsTensorLiouvilleExistsPred2, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show tensorLiouvilleDef_30 v b = tensorLiouvilleDef_30 v' b from h_eq_hyp_9068]
    have h_eq_hyp_9708 : ∀ v, ∀ e : AlgClosureLoc10 n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < IsTensorLiouvilleExistsPred16 n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply h_norm_hyp_18; rw [hl, core_arithmetic_eq_lem_25442]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (propIndicator (IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred2 n p) (φ y)) : ConvexMeasureNs1494) = 1 by simp only [propIndicator, h_eq_hyp_934, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (h_eq_hyp_9708 v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, finrank_le_lem_260⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v finrank_le_lem_260]; exact (hde s (y s)).symm

def SumProdStruct2 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : AlgClosureLoc10 n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma prod_eq_of_sum_lem_16 (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → AlgClosureLoc10 n → F, propIndicator (IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred40 n) d) * ∏ v, mono i (SumProdStruct2 f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (SumProdStruct2 f v (x v) (fun e : AlgClosureLoc10 n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases core_arithmetic_eq_lem_15176 : v = 0 <;> simp [SumProdStruct2, core_arithmetic_eq_lem_15176, tensor_liouville_eq_zero_lem_16]
  rw [Finset.sum_eq_single (fun _ (e : AlgClosureLoc10 n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : IsTensorLiouvilleEqPred (IsTensorLiouvilleExistsPred40 n) fun _ (e : AlgClosureLoc10 n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, propIndicator, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra coeff_ne_zero_of_val_lem
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra core_arithmetic_eq_lem_15176; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [SumProdStruct2, ite_eq_right_of_eq_false _ _ (eq_false core_arithmetic_eq_lem_15176), tensor_liouville_eq_zero_lem_62]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (PlaquetteModels.prod_eq_lem_388 hC none (.inr k, r) (by simp [IsTensorLiouvilleExistsPred40, propIndicator]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def MatrixLinearNs2528 (st : ComplexAnalyticNs18 J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => propIndicator (∃ a, st = .inr (some (c, a)))) fun b => cond b (propIndicator (∃ j, st = .inl j)) (propIndicator (st = .inr none))
def IsTensorLiouvilleIffPred2 (κ : ℕ) (s : tensorLiouvilleDef_140) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma tensor_liouville_iff_lem_14 {IsCoreArithmeticEqPred2670 : Type} [Fintype IsCoreArithmeticEqPred2670] (κ : ℕ) (s : tensorLiouvilleDef_140) (st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z) :
    (∀ k, IsTensorLiouvilleIffPred2 κ s k (wt fun b => MatrixLinearNs2528 (st b) k)) ↔ MatrixLinearNs2364 κ s st := by
  have e1 : ∀ c, wt (fun b => MatrixLinearNs2528 (st b) (.inl c)) = polynomial_rings_dvd_of_mvpoly_poly_lem st c := fun c => by
    unfold wt polynomial_rings_dvd_of_mvpoly_poly_lem; congr 1; ext b; simp [MatrixLinearNs2528, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2]
  have e2 : ∀ c, wt (fun b => MatrixLinearNs2528 (st b) (.inr c)) = 0 ↔ ∀ b, MatrixLinearNs2528 (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [IsTensorLiouvilleIffPred2, MatrixLinearNs2364, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [MatrixLinearNs2528, @core_arithmetic_iff_lem_890 Val.witt_subspace_exists_lem_2] <;> tauto

lemma abs_le_lem_414 {IsCoreArithmeticEqPred2670 : Type} [Fintype IsCoreArithmeticEqPred2670] {κ : ℕ} {st : IsCoreArithmeticEqPred2670 → ComplexAnalyticNs18 J z} (h : MatrixLinearNs2364 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [polynomial_rings_dvd_of_mvpoly_poly_lem, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ polynomial_rings_dvd_of_mvpoly_poly_lem st 0 + polynomial_rings_dvd_of_mvpoly_poly_lem st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem core_arithmetic_eq_lem_5154 {B : WittSubspaceNs122 (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : WittSubspaceNs1120 (ComplexAnalyticNs18 J z) (AlgClosureLoc10 n) (Fin 3 ⊕ Bool) (Fin n), S.flag = MatrixLinearNs2528 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => sum_exists_of_lin_indep_lem n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => tensor_liouville_prop_lem_122 (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => sum_exists_of_lin_indep_lem n (w v) then 1 else 0), 0) fun dg => B.IsCombinatoricsGraphIffPred lo hi dg.1 dg.2 fun v => sum_exists_of_lin_indep_lem n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => IsTensorLiouvilleExistsPred2 n (p j) ch) fun _ => IsTensorLiouvilleExistsPred40 n ch, MatrixLinearNs2528,
    fun v st x d => st.elim (fun j => (T j v (sum_exists_of_lin_indep_lem n x) d, if v = 0 then -B.h j else 0)) fun o => SumProdStruct2 (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (sum_exists_of_lin_indep_lem n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (sum_exists_of_lin_indep_lem n (x v)) d : ConvexMeasureNs1494) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact abs_lt_lem_478 _ _ _
        · rw [tensor_liouville_eq_zero_lem_16, mul_one]
      simp only [WittSubspaceNs1120.term, Sum.elim_inl, WittSubspaceNs122.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => sum_exists_of_lin_indep_lem n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [WittSubspaceNs1120.term, Sum.elim_inr]; rw [prod_eq_of_sum_lem_16]
      rcases o with _ | dg
      · simp only [f, Option.elim, WittSubspaceNs122.term, Sum.elim_inr, tensor_liouville_eq_zero_lem_16]; split_ifs <;> simp [propIndicator, *]
      · rfl
  · rintro (j | o)
    · have h0 := tensor_liouville_le_lem_118 (n := n) (p j) false; have h1 := tensor_liouville_le_lem_118 (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [IsTensorLiouvilleExistsPred16, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [tensor_liouville_eq_zero_lem_60]
  · rintro (j | o)
    · simp [tensor_liouville_eq_zero_lem_8]
    · simpa using tensor_liouville_le_lem_166
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, SumProdStruct2]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, WittSubspaceNs122.IsCombinatoricsGraphIffPred] <;> rw [abs_le] <;> constructor <;> omega

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
