module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2092

@[expose] public section

open Finset

namespace PlacedTensorLiouville

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def IsCoreArithmeticEqPred2224 (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (IsCoreArithmeticEqPred2224 en v y y') := by
  unfold IsCoreArithmeticEqPred2224; infer_instance

theorem sum_prod_prop_lem_4 (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    tensorLiouvilleDef_120 T (log_card_sum_eq_lem_8 en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if IsCoreArithmeticEqPred2224 en v w y then T v (x v) w else 0 := by
  simp only [tensorLiouvilleDef_120, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, IsCoreArithmeticEqPred2224 en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [log_card_sum_eq_lem_8, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem CoreArithmeticNs1646.matrix_le_of_card_lem_2 (h : CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', IsCoreArithmeticEqPred2224 en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if IsCoreArithmeticEqPred2224 en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, sum_prod_prop_lem_4, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_8 [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', IsCoreArithmeticEqPred2224 en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, sum_prod_prop_lem_4]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : IsCoreArithmeticEqPred2224 en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_4 [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', IsCoreArithmeticEqPred2224 en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en A) := by
  refine CoreArithmeticNs1646.core_arithmetic_prop_of_sum_prod_lem_8 (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v core_arithmetic_eq_lem_15176 => dite_eq_right core_arithmetic_eq_lem_15176.symm

theorem core_arithmetic_eq_of_card_prod_lem {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    CoreArithmeticNs1646 (log_card_sum_eq_lem_8 (fun e' => en (r e')) A) (log_card_sum_eq_lem_8 en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine CoreArithmeticNs1646.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem core_arithmetic_eq_of_card_lem_6 (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : CoreArithmeticNs1646 (log_card_sum_eq_lem_8 en A) (log_card_sum_eq_lem_8 en B) :=
  core_arithmetic_eq_of_card_prod_lem id fun e => by simpa [filter_eq'] using h e

abbrev CoreArithmeticNs3876 (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  CoreArithmeticNs1646 S (log_card_sum_eq_lem_8 en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem CoreArithmeticNs3876.mvpoly_poly_eq_lem_20 [Nonempty V] : CoreArithmeticNs3876 en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [tensorLiouvilleDef_120]⟩

theorem CoreArithmeticNs3876.mvpoly_poly_eq_lem : CoreArithmeticNs3876 en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  CoreArithmeticNs1646.sub' (fun _ _ _ => 0) fun _ => by simp [log_card_sum_eq_lem_8]

theorem CoreArithmeticNs3876.mono (h : CoreArithmeticNs3876 en S n) (hn : ∀ e, n e ≤ n' e) : CoreArithmeticNs3876 en S n' :=
  h.trans (core_arithmetic_eq_of_card_lem_6 (by simpa using hn))

protected theorem CoreArithmeticNs3876.tensorKronecker {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : CoreArithmeticNs3876 en S n)
    (h' : CoreArithmeticNs3876 en T n') : CoreArithmeticNs3876 en (tensorKronecker S T) fun e => n e * n' e := by
  have h1 : CoreArithmeticNs1646 (tensorKronecker (log_card_sum_eq_lem_8 en fun e => Fin (n e)) (log_card_sum_eq_lem_8 en fun e => Fin (n' e)))
      (log_card_sum_eq_lem_8 en fun e => Fin (n e) × Fin (n' e)) :=
    CoreArithmeticNs1646.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [tensorKronecker, log_card_sum_eq_lem_8, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((CoreArithmeticNs1646.tensorKronecker h h').trans h1).trans (core_arithmetic_eq_of_card_lem_6 (by simp))

protected theorem CoreArithmeticNs3876.sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, CoreArithmeticNs3876 en (S i) (n i)) :
    CoreArithmeticNs3876 en (sum_eq_lem_390 S) fun e => ∏ i, n i e := by
  have h1 : CoreArithmeticNs1646 (sum_eq_lem_390 fun i => log_card_sum_eq_lem_8 en fun e => Fin (n i e)) (log_card_sum_eq_lem_8 en fun e => ∀ i, Fin (n i e)) :=
    CoreArithmeticNs1646.sub' (fun _ z e i => z i e) fun z => by
      simp only [sum_eq_lem_390, log_card_sum_eq_lem_8, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((CoreArithmeticNs1646.sum_eq_lem_390 h).trans h1).trans (core_arithmetic_eq_of_card_lem_6 (by simp))

end PlacedTensorLiouville
