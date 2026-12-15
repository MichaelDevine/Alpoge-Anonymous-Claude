module
public import Proofs.CombinatoricsGraph.TensorLiouvilleNs30ArtinGaloisNs1154
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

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

variable {H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 N : Type} [Fintype H] [Fintype G] [Fintype IsCoreArithmeticEqPred2670] [Fintype MatrixLinearNs1586] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : CombinatoricsGraphNs932 H G MatrixLinearNs1586 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : IsCoreArithmeticEqPred2670 × N ≃ BitHypercube l) (v₀ : H) (i₀ : G)
  (e : CoreArithmeticNs1872 κ H IsCoreArithmeticEqPred2670 MatrixLinearNs1586 ((Bool × Fin β) × N) (BitHypercube l)) (e' : H × Bool × Fin β ≃ Fin r)

def IsSumProdMemPred2 (x : H → Bool × Fin β → ArtinGaloisJoinNs l) (b : IsCoreArithmeticEqPred2670) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def IsCoreArithmeticLePred502 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  propIndicator (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.matrix_linear_exists_of_poly_lem e (a (.inr ((false, i₀), 0))) else 1) * T.coreArithmeticDef_22 e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def IsCombinatoricsGraphLePred68 (κ : ℕ) (s : tensorLiouvilleDef_140) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → ArtinGaloisJoinNs l) : ConvexMeasureNs1494 :=
  propIndicator (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (propIndicator (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def combinatoricsGraphDef_668 : ((IsCoreArithmeticEqPred2670 → (H × G) × Fin ld × N → F) × (H × G → ArtinGaloisJoinNs l)) ≃ (H × G → Fin (ld + 1) → ArtinGaloisJoinNs l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma prod_eq_of_sum_lem_2 (h : ComplexAnalyticNs122 fl) (x : H → Bool × Fin β → ArtinGaloisJoinNs l) :
    ∑ θ : H × G → Fin (ld + 1) → ArtinGaloisJoinNs l, ∏ v, IsCoreArithmeticLePred502 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (convexMeasureDef_4 fl v q.1) q.2) =
      T.core_arithmetic_eq_lem_23790 fl κ none (IsSumProdMemPred2 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (combinatoricsGraphDef_668 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [IsCoreArithmeticLePred502, combinatoricsGraphDef_668, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  refine (sum_prod_eq_lem_176 h i₀ fun v y => (if v = v₀ then T.matrix_linear_exists_of_poly_lem e y else 1) *
    T.coreArithmeticDef_22 e v y (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (convexMeasureDef_4 fl v p.1, p.2)).trans ?_
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

variable {fl} in
lemma prod_eq_of_sum_lem_52 (h : ComplexAnalyticNs122 fl) (s : tensorLiouvilleDef_140) (x : H → Bool × Fin β → ArtinGaloisJoinNs l) :
    ∑ θ : H × G → Fin r → ArtinGaloisJoinNs l, ∏ v, IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (convexMeasureDef_4 fl v q.1) q.2) =
      T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  refine (sum_prod_eq_lem_176 h i₀ fun v (Θ : Fin r → ArtinGaloisJoinNs l) => propIndicator (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε fun u t => Θ (e' (u, t))) else 1).trans ?_
  have key : ∀ Θ : Fin r → ArtinGaloisJoinNs l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i => x (e'.symm i).1 (e'.symm i).2 := by
    refine fun Θ => ⟨fun hΘ => funext fun i => ?_, by rintro rfl v t; simp⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective i
    simp [hΘ]
  simp only [Finset.prod_mul_distrib, prod_eq_lem_438, Fintype.prod_ite_eq', key, sum_exists_lem_338, Equiv.symm_apply_apply]

variable [Val] {T} (hd : TensorLiouvilleNs122 1 T.MatrixLinearNs2504) (core_arithmetic_eq_lem_15176 : ∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v))
  (hF : ArtinGaloisNs1154 H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma combinatorics_graph_eq_lem_4660 {ι : Type} {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (p : Prop) [Decidable p] :
    TensorLiouvilleNs122 s fun x => if p then Φ x else 1 := by
  by_cases hp : p
  · exact tensor_liouville_eq_lem_960 h fun x => by simp [hp]
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp [hp]

include hd core_arithmetic_eq_lem_15176 hF
lemma combinatorics_graph_prop_lem_240 (v : H) :
    ArtinGaloisNs444 ((2 * card G + 1) * 2 ^ l + 400404 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (IsCoreArithmeticLePred502 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BitHypercube l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  unfold ArtinGaloisNs444
  refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.mul (card_eq_lem_458 fun p => core_arithmetic_eq_lem_4814 (f := fun x q => x (.inr (p, 0), q))
      (g := fun x q => x (.inr ((false, i₀), 0), q)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (TensorLiouvilleNs122.mul (combinatorics_graph_eq_lem_4660 (combinatorics_graph_eq_lem_2816 hd hF e (Θ := fun x q => x (.inr ((false, i₀), 0), q)) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (v = v₀))
      (core_arithmetic_prop_lem_3148 core_arithmetic_eq_lem_15176 hF e v (Θ := fun x q => x (.inr ((false, i₀), 0), q))
        (x := fun x b p => x (.inl p.1, ε (b, p.2))) (w := fun x b p => x (.inr (p.1, p.2.1.succ), ε (b, p.2.2)))
        (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _))) (le_of_eq ?_) fun x => rfl
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

lemma combinatorics_graph_prop_lem_1550 (t₀ : Fin β) (s : tensorLiouvilleDef_140) (v : H) :
    ArtinGaloisNs444 ((2 * card G * r + 2 * β) * 2 ^ l + 402 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BitHypercube l) := ⟨(.inl (true, t₀), 0)⟩
  unfold ArtinGaloisNs444
  refine TensorLiouvilleNs122.mono (TensorLiouvilleNs122.mul (card_eq_lem_458 fun p => card_eq_lem_458 fun t => core_arithmetic_eq_lem_4814 (f := fun x q => x (.inr (p, t), q))
      (g := fun x q => x (.inr ((false, i₀), t), q)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (TensorLiouvilleNs122.mul (card_eq_lem_458 fun t => core_arithmetic_eq_lem_4814 (f := fun x q => x (.inr ((false, i₀), e' (v, t)), q))
      (g := fun x q => x (.inl t, q)) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (combinatorics_graph_eq_lem_4660 (combinatorics_graph_eq_lem_3938 hd core_arithmetic_eq_lem_15176 hF fl s (X := fun x b k => x (.inr ((false, i₀), e' (k.1, k.2.1)), ε (b, k.2.2)))
        fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (v = v₀)))) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  · simp only [IsCombinatoricsGraphLePred68]
    congr 1
    exact core_arithmetic_eq_lem_7614 (forall_congr' fun p => funext_iff.symm)

include ε v₀ i₀ e in
lemma sum_prod_eq_lem_106 {fl} (h : ComplexAnalyticNs122 fl) (hβ : 0 < β) : ∃ A : CoreArithmeticNs214.IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld,
    (∀ (x : H → Bool × Fin β → ArtinGaloisJoinNs l) s, ∑ θ : H × G → Fin (CoreArithmeticNs214.combinatoricsGraphDef_360 (card H) β ld s) → ArtinGaloisJoinNs l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (convexMeasureDef_4 fl v q.1) q.2) = T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε x)) ∧
    ∀ s v, ArtinGaloisNs444 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (A s v) := by
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by simp [Fintype.card_prod]; ring
  let e' := Fintype.equivFinOfCardEq hc
  refine ⟨fun s => match s with
    | none => IsCoreArithmeticLePred502 T ε v₀ i₀ e
    | some c => IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ (some c), fun x s => ?_, fun s v => ?_⟩
  · cases s with
    | none => exact prod_eq_of_sum_lem_2 T ε v₀ i₀ e h x
    | some c => exact prod_eq_of_sum_lem_52 T ε v₀ i₀ e' h (some c) x
  · cases s with
    | none =>
      refine tensor_liouville_eq_lem_548 (combinatorics_graph_prop_lem_240 ε v₀ i₀ e hd core_arithmetic_eq_lem_15176 hF v) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
      nlinarith
    | some c =>
      refine tensor_liouville_eq_lem_548 (combinatorics_graph_prop_lem_1550 fl ε v₀ i₀ e' hd core_arithmetic_eq_lem_15176 hF ⟨0, hβ⟩ (some c) v) (add_le_add (Nat.mul_le_mul_right _ ?_) (by omega))
      nlinarith

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
