module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs2528
import Proofs.CombinatoricsGraph.PlaquetteModelsSum8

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

lemma inj_sum_le_lem (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma CoreArithmeticNs2252.combinatorics_graph_le_lem_18 {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (matrix_linear_eventually_of_submodule_lem_4 : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → matrixDef_726 (fun b => x (σ x p, matrix_linear_eventually_of_submodule_lem_4 b)) ≤ matrixDef_726 fun b => x (σ x q, matrix_linear_eventually_of_submodule_lem_4 b)) ∧
    CoreArithmeticNs2252 (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := combinatorics_graph_exists_lem_340 (τ := τ) matrix_linear_eventually_of_submodule_lem_4 (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => matrixDef_726 fun b => x (o q, matrix_linear_eventually_of_submodule_lem_4 b)) (o.symm.strictMono l).le, ?_⟩
  have hp := combinatorics_graph_prop_lem_60 (J := Bool × Fin (n + 1)) (WittSubspaceNs754 := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_614 h2 ρ).mul (hp.comp fun i => (h1 i).core_arithmetic_eq_lem_22754 ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (core_arithmetic_eq_lem_7614 ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma CoreArithmeticNs2252.sum_le_lem_524 {A C I CoreArithmeticNs286 PolynomialRingsNs1906 : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype CoreArithmeticNs286] [Fintype PolynomialRingsNs1906] {N q τ : ℕ}
    (matrix_linear_eq_lem_2540 : A × C ≃ I) (ac : PolynomialRingsNs1906 ↪ CoreArithmeticNs286) (h1 : card I * card CoreArithmeticNs286 ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × CoreArithmeticNs286 → F) → Equiv.Perm I, (∀ (x : I × CoreArithmeticNs286 → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (matrix_linear_eq_lem_2540 (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card PolynomialRingsNs1906) ∧
      CoreArithmeticNs2252 (N * q ^ 20) fun x (p : I × CoreArithmeticNs286) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × CoreArithmeticNs286) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => core_arithmetic_eq_zero_lem_194 (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (matrix_linear_eq_lem_2540 (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty CoreArithmeticNs286 := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card CoreArithmeticNs286 ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card PolynomialRingsNs1906 ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := inj_sum_le_lem A C
  obtain ⟨σ, s1, s2⟩ := @CoreArithmeticNs2252.combinatorics_graph_le_lem_18 I (CoreArithmeticNs286 ⊕ Fin τ) _ (.lift' _ (f1.comp matrix_linear_eq_lem_2540.symm.injective)) _ _ _ τ τ .inr (by omega)
  have convexMeasureDef_372 : ∀ a : PolynomialRingsNs1906 → F, matrixDef_726 (normDef_18 τ (wt a)) = wt a := fun a => abs_le_lem_134 ((card_le_univ _).trans_lt (by omega))
  let matrix_linear_exists_lem_470 := fun (x : I × CoreArithmeticNs286 → F) (p : I × (CoreArithmeticNs286 ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (normDef_18 τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : CoreArithmeticNs2252 (card I * (card CoreArithmeticNs286 + 300 * (card PolynomialRingsNs1906 + 1) * (τ + 1))) matrix_linear_exists_lem_470 := by
    refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun p : I => tensor_liouville_eq_lem_780
      (core_arithmetic_eq_lem_4814 (fun k => .polynomialRingsDef_42 (.inr (p, .inl k))) fun k => .polynomialRingsDef_42 (.inl (p, k)))
      (sum_eq_lem_190 (a := fun (x : _ ⊕ _ → F) s => IsWittSubspaceLtPred2 τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => core_arithmetic_eq_lem_2484 fun _ => .polynomialRingsDef_42 _) fun t => .polynomialRingsDef_42 (.inr (p, .inr t)))) fun x => core_arithmetic_eq_lem_7614 ?_
    have : ∀ a : PolynomialRingsNs1906 → F, ∑ s, matrixDef_726 (IsWittSubspaceLtPred2 τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [core_arithmetic_eq_lem_22974 hτ]; rcases core_arithmetic_eq_zero_lem_560 (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, matrix_linear_exists_lem_470, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg matrixDef_726 (funext h)).trans (convexMeasureDef_372 _), fun h => congrFun (core_arithmetic_eq_lem_9354 h)⟩
  refine ⟨fun x => σ (matrix_linear_exists_lem_470 x), fun x c => ?_, ((g1.comp s2).comp (CoreArithmeticNs2252.core_arithmetic_prop_lem_58 fun p : I × CoreArithmeticNs286 =>
    CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (matrix_linear_exists_lem_470 x) (matrix_linear_eq_lem_2540 p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← convexMeasureDef_372, ← convexMeasureDef_372 fun s => x (σ _ (matrix_linear_eq_lem_2540 q), ac s)]
      exact s1 (matrix_linear_exists_lem_470 x) (matrix_linear_eq_lem_2540 p) (matrix_linear_eq_lem_2540 q) (by change f (matrix_linear_eq_lem_2540.symm (matrix_linear_eq_lem_2540 p)) < f (matrix_linear_eq_lem_2540.symm (matrix_linear_eq_lem_2540 q)); simpa using o)
    · exact congrArg (· + _) ((matrix_linear_eq_lem_2540.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card CoreArithmeticNs286 + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card CoreArithmeticNs286 + 300 * (card PolynomialRingsNs1906 + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card CoreArithmeticNs286 + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end PlacedTensorLiouville.PlaquetteModels
