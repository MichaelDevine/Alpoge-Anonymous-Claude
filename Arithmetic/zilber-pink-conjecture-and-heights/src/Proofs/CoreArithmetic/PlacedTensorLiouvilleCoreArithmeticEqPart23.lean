module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCoreArithmeticNs2092

@[expose] public section

open Finset

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
  [DecidableEq E] {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)]
  [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def IsCoreArithmeticEqPred2224 (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop :=
  ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (IsCoreArithmeticEqPred2224 en v y y') := by
  unfold IsCoreArithmeticEqPred2224; infer_instance

theorem sum_prod_prop_lem_4 (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    tensorLiouvilleDef_120 T (log_card_sum_eq_lem_8 en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if IsCoreArithmeticEqPred2224 en v w y then T v (x v) w else 0 := by
  simp only [tensorLiouvilleDef_120, log_card_sum_eq_lem_8, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Fintype.sum_eq_single fun e => z (en e false) e, mul_ite, mul_one, mul_zero]
  · refine if_congr ⟨fun h v e b hb => ?_, fun h e => (h _ e true rfl).symm⟩ rfl rfl
    subst hb; cases b
    exacts [rfl, (h e).symm]
  · exact fun y hy => if_neg fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem CoreArithmeticNs1646.matrix_le_of_card_lem_2 (h : CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', IsCoreArithmeticEqPred2224 en v y y' → a v x y = a v x y') ∧
      ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if IsCoreArithmeticEqPred2224 en v w y then T v x w else 0,
    fun v x y y' h => sum_congr rfl fun w _ => if_congr ?_ rfl rfl, fun x => ?_⟩
  · exact forall₃_congr fun e b hb => by rw [h e b hb]
  · simp [hT, sum_prod_prop_lem_4]

theorem CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_8 [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', IsCoreArithmeticEqPred2224 en v y y' → a v x y = a v x y')
    (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A) := by
  let y₀ : ∀ e, A e := fun _ => Classical.arbitrary _
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  simp only [h, sum_prod_prop_lem_4]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  have hw : IsCoreArithmeticEqPred2224 en v (fun e => if ∃ b, en e b = v then y e else y₀ e) y :=
    fun e b hb => if_pos ⟨b, hb⟩
  have h0 : ∀ e, (∀ b, en e b ≠ v) → (if ∃ b, en e b = v then y e else y₀ e) = y₀ e :=
    fun e he => if_neg fun ⟨b, hb⟩ => he b hb
  rw [Fintype.sum_eq_single (fun e => if ∃ b, en e b = v then y e else y₀ e), if_pos hw]
  · dsimp only
    rw [if_pos h0, ha v _ _ _ hw]
  intro w coeff_ne_zero_of_val_lem
  by_cases hs : IsCoreArithmeticEqPred2224 en v w y
  · rw [if_pos hs, if_neg, Int.cast_zero]
    refine fun h0 => coeff_ne_zero_of_val_lem (funext fun e => ?_)
    split_ifs with he
    · obtain ⟨b, hb⟩ := he; exact hs e b hb
    · exact h0 e fun b hb => he ⟨b, hb⟩
  · rw [if_neg hs]

theorem CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', IsCoreArithmeticEqPred2224 en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_8 (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hs => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf; exact ha _ _ _ _ hs
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    exact congrArg _ (prod_congr rfl fun f _ =>
      ((Fintype.prod_eq_single (loc f) fun v core_arithmetic_eq_lem_15176 => dif_neg (Ne.symm core_arithmetic_eq_lem_15176)).trans (dif_pos rfl)).symm)

theorem core_arithmetic_eq_of_card_prod_lem {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 (fun e' => en (r e')) A) (log_card_sum_eq_lem_8 en B) := by
  have hφ : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e =>
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_pi]
      exact (prod_subtype (univ.filter fun e' => r e' = e) (by simp)
        fun e' => Fintype.card (A e')).symm.trans_le (h e)
  let φ := fun e => (hφ e).some
  refine CoreArithmeticNs1646.sub' (fun _ z e => φ e fun e' => z e'.1) fun z => ?_
  simp only [log_card_sum_eq_lem_8]
  refine if_congr ⟨fun hz e => congrArg (φ e) (funext fun e' => ?_), fun hz e' => ?_⟩ rfl rfl
  · have := hz e'.1
    rwa [e'.2] at this
  · exact congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩

theorem core_arithmetic_eq_of_card_lem_6 (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 en A) (log_card_sum_eq_lem_8 en B) :=
  core_arithmetic_eq_of_card_prod_lem id fun e => by simpa [filter_eq'] using h e

abbrev CoreArithmeticNs3876 (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem CoreArithmeticNs3876.mvpoly_poly_eq_lem_20 [Nonempty V] : CoreArithmeticNs3876 en (0 : (∀ v, X v) → ℚ) n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨0, fun x => by simp [tensorLiouvilleDef_120, prod_eq_zero (mem_univ v)]⟩

theorem CoreArithmeticNs3876.mvpoly_poly_eq_lem : CoreArithmeticNs3876 en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  CoreArithmeticNs1646.sub' (fun _ _ _ => 0) fun _ => by simp [log_card_sum_eq_lem_8]

theorem CoreArithmeticNs3876.mono (h : CoreArithmeticNs3876 en S n) (hn : ∀ e, n e ≤ n' e) : CoreArithmeticNs3876 en S n' :=
  CoreArithmeticNs1646.trans h (core_arithmetic_eq_of_card_lem_6 fun e => by simpa using hn e)

protected theorem CoreArithmeticNs3876.tensorKronecker {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : CoreArithmeticNs3876 en S n) (h' : CoreArithmeticNs3876 en T n') : CoreArithmeticNs3876 en (tensorKronecker S T) fun e => n e * n' e :=
  ((CoreArithmeticNs1646.tensorKronecker h h').trans (CoreArithmeticNs1646.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
    simp only [PlacedTensorLiouville.tensorKronecker, log_card_sum_eq_lem_8, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one])).trans
    (core_arithmetic_eq_of_card_lem_6 (A := fun e => Fin (n e) × Fin (n' e)) fun e => by simp)

protected theorem CoreArithmeticNs3876.sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, CoreArithmeticNs3876 en (S i) (n i)) : CoreArithmeticNs3876 en (sum_eq_lem_390 S) fun e => ∏ i, n i e :=
  ((CoreArithmeticNs1646.sum_eq_lem_390 h).trans (CoreArithmeticNs1646.sub' (fun _ z e i => z i e) fun z => by
    simp only [sum_eq_lem_390, log_card_sum_eq_lem_8, Fintype.prod_boole, funext_iff]
    exact if_congr forall_comm rfl rfl)).trans
    (core_arithmetic_eq_of_card_lem_6 (A := fun e => ∀ i, Fin (n i e)) fun e => by simp)

end PlacedTensorLiouville
