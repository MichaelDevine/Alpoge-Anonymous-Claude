module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCoreArithmeticNs2528
import Proofs.CoreArithmetic.PlaquetteModelsSum8

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

private lemma exp_sum_le_lem_26 {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma inj_sum_le_lem (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM core_arithmetic_eq_lem_15176 c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine exp_sum_le_lem_26 _ _ (fun _ => hM _) fun i j hij => core_arithmetic_eq_lem_15176 _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma CoreArithmeticNs2252.combinatorics_graph_le_lem_18 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      matrixDef_726 (fun b => x (σ x p, matrix_linear_eventually_of_submodule_lem_4 b)) ≤ matrixDef_726 fun b => x (σ x q, matrix_linear_eventually_of_submodule_lem_4 b)) ∧
    CoreArithmeticNs2252 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := combinatorics_graph_exists_lem_340 (τ := τ) matrix_linear_eventually_of_submodule_lem_4 (n := n) (by omega)
  have hN : TensorLiouvilleNs122 _ (CoreArithmeticNs636 (n := n + 1) matrix_linear_eventually_of_submodule_lem_4) := tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (hL.mul ((combinatorics_graph_prop_lem_60 (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (tensor_liouville_eq_lem_614 hN rr).mono ?_ fun x => core_arithmetic_eq_lem_7614 ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma CoreArithmeticNs2252.sum_le_lem_524 {A C I CoreArithmeticNs286 PolynomialRingsNs1906 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype CoreArithmeticNs286]
    [Fintype PolynomialRingsNs1906] {N q τ : ℕ} (matrix_linear_eq_lem_2540 : A × C ≃ I) (ac : PolynomialRingsNs1906 ↪ CoreArithmeticNs286) (h1 : card I * card CoreArithmeticNs286 ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × CoreArithmeticNs286 → F) → Equiv.Perm I, (∀ (x : I × CoreArithmeticNs286 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (matrix_linear_eq_lem_2540 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card PolynomialRingsNs1906) ∧
      CoreArithmeticNs2252 (N * q ^ 20) fun x (p : I × CoreArithmeticNs286) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × CoreArithmeticNs286)
  · refine ⟨fun _ => 1, fun x c => ?_, tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun _ => core_arithmetic_eq_zero_lem_194 (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty PolynomialRingsNs1906 := ⟨fun s => hE.false (matrix_linear_eq_lem_2540 (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, abelianHeightsDef_526⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty CoreArithmeticNs286 := ⟨abelianHeightsDef_526⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := CoreArithmeticNs286)
  have h_step_hyp_18126 : card PolynomialRingsNs1906 ≤ card CoreArithmeticNs286 := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card CoreArithmeticNs286) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × CoreArithmeticNs286 → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have core_arithmetic_eq_lem_15176 : ∀ b : PolynomialRingsNs1906 → F, ∑ s, matrixDef_726 (IsWittSubspaceLtPred2 τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [core_arithmetic_eq_lem_22974 hτ, inj_sum_eq_lem_4, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × CoreArithmeticNs286 → F) → I × (CoreArithmeticNs286 ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => normDef_18 τ (wt fun s => x (p.1, ac s)) t
  have hg1 : CoreArithmeticNs2252 (card I * (card CoreArithmeticNs286 + 300 * (card PolynomialRingsNs1906 + 1) * (τ + 1))) g1 :=
    (card_eq_lem_458 fun p : I => tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_4814 (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (sum_eq_lem_190 (J := PolynomialRingsNs1906) (w := τ) (a := fun y s => IsWittSubspaceLtPred2 τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => core_arithmetic_eq_lem_2484 (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) t)
        fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)).mono le_rfl fun y => core_arithmetic_eq_lem_7614 <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (core_arithmetic_eq_lem_9354 (h.trans (core_arithmetic_eq_lem_15176 _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = normDef_18 τ (wt fun s => y (.inl (p, ac s))) from
          funext h, abs_le_lem_134 (hw (fun i => y (.inl i)) p), core_arithmetic_eq_lem_15176]⟩
  obtain ⟨f, finj, hf⟩ := inj_sum_le_lem A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (matrix_linear_eq_lem_2540.symm i)) (finj.comp matrix_linear_eq_lem_2540.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := CoreArithmeticNs2252.combinatorics_graph_le_lem_18 (I := I) (Kv := CoreArithmeticNs286 ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun k =>
    CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (matrix_linear_eq_lem_2540 p), ac s)) (card PolynomialRingsNs1906)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (matrix_linear_eq_lem_2540 p) (matrix_linear_eq_lem_2540 q) (by
          show f (matrix_linear_eq_lem_2540.symm (matrix_linear_eq_lem_2540 p)) < f (matrix_linear_eq_lem_2540.symm (matrix_linear_eq_lem_2540 q)); simpa using hpq)
        change matrixDef_726 (normDef_18 τ (wt fun s => x (σ' (g1 x) (matrix_linear_eq_lem_2540 p), ac s))) ≤
          matrixDef_726 (normDef_18 τ (wt fun s => x (σ' (g1 x) (matrix_linear_eq_lem_2540 q), ac s))) at this
        rwa [abs_le_lem_134 (hw _ _), abs_le_lem_134 (hw _ _)] at this) c
    rw [← (matrix_linear_eq_lem_2540.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have polynomial_rings_eq_lem_774 : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have h_eq_hyp_2992 := Nat.mul_le_mul_right τ hR
    have e1 : card CoreArithmeticNs286 + τ ≤ card CoreArithmeticNs286 * (τ + 1) := by nlinarith
    have e2 : card CoreArithmeticNs286 + 300 * (card PolynomialRingsNs1906 + 1) * (τ + 1) ≤ card CoreArithmeticNs286 * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card PolynomialRingsNs1906 + 1 ≤ 2 * card CoreArithmeticNs286 by omega)]
    have matrix_linear_eq_lem_9940 : card CoreArithmeticNs286 + τ + 3 * τ + τ + 4 ≤ card CoreArithmeticNs286 * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left polynomial_rings_eq_lem_774 3)
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) matrix_linear_eq_lem_9940), Nat.mul_le_mul h1 matrix_linear_eq_of_mvpoly_poly_lem_444,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end PlacedTensorLiouville.PlaquetteModels
