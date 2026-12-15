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
  refine sum_congr rfl fun u _ => ?_
  simp only [IsCoreArithmeticLePred502, combinatoricsGraphDef_668, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [sum_prod_eq_lem_176 h i₀ fun v Θ => (if v = v₀ then T.matrix_linear_exists_of_poly_lem e Θ else 1) * T.coreArithmeticDef_22 e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (convexMeasureDef_4 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma prod_eq_of_sum_lem_52 (h : ComplexAnalyticNs122 fl) (s : tensorLiouvilleDef_140) (x : H → Bool × Fin β → ArtinGaloisJoinNs l) :
    ∑ θ : H × G → Fin r → ArtinGaloisJoinNs l, ∏ v, IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (convexMeasureDef_4 fl v q.1) q.2) =
      T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [IsCombinatoricsGraphLePred68, Sum.elim_inl, Sum.elim_inr]
  rw [sum_prod_eq_lem_176 h i₀ fun v (Θ : Fin r → ArtinGaloisJoinNs l) => propIndicator (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → ArtinGaloisJoinNs l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_eq_lem_438, prod_ite_eq', mem_univ, ite_true, key, sum_exists_lem_338, Equiv.symm_apply_apply]

variable [Val] {T} (hd : TensorLiouvilleNs122 1 T.MatrixLinearNs2504) (core_arithmetic_eq_lem_15176 : ∀ v, TensorLiouvilleNs122 1 (T.zmodDef_386 v))
  (hF : ArtinGaloisNs1154 H G IsCoreArithmeticEqPred2670 MatrixLinearNs1586 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma combinatorics_graph_eq_lem_4660 {ι : Type} {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (p : Prop) [Decidable p] :
    TensorLiouvilleNs122 s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, tensor_liouville_eq_lem_76]

include hd core_arithmetic_eq_lem_15176 hF
lemma combinatorics_graph_prop_lem_240 (v : H) :
    ArtinGaloisNs444 ((2 * card G + 1) * 2 ^ l + 400404 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (IsCoreArithmeticLePred502 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BitHypercube l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine tensor_liouville_eq_lem_548 ((card_eq_lem_458 fun p : Bool × G => core_arithmetic_eq_lem_4814 (K := BitHypercube l) (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _).mul
    ((combinatorics_graph_eq_lem_4660 (combinatorics_graph_eq_lem_2816 hd hF e fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) _).mul
      (core_arithmetic_prop_lem_3148 core_arithmetic_eq_lem_15176 hF e v (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _))) (le_of_eq ?_)
  simp
  ring

lemma combinatorics_graph_prop_lem_1550 (t₀ : Fin β) (s : tensorLiouvilleDef_140) (v : H) :
    ArtinGaloisNs444 ((2 * card G * r + 2 * β) * 2 ^ l + 402 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BitHypercube l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((card_eq_lem_458 fun p : Bool × G => card_eq_lem_458 fun t : Fin r => core_arithmetic_eq_lem_4814 (K := BitHypercube l)
      (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (p, t), k)) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ((false, i₀), t), k)).mul
    ((card_eq_lem_458 fun t : Bool × Fin β => core_arithmetic_eq_lem_4814 (K := BitHypercube l) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl t, k)).mul (combinatorics_graph_eq_lem_4660 (combinatorics_graph_eq_lem_3938 hd core_arithmetic_eq_lem_15176 hF fl s (X := fun a => IsSumProdMemPred2 ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [IsCombinatoricsGraphLePred68, funext_iff (β := fun _ : Fin r => ArtinGaloisJoinNs l)]

include ε v₀ i₀ e in
lemma sum_prod_eq_lem_106 {fl} (h : ComplexAnalyticNs122 fl) (hβ : 0 < β) : ∃ A : CoreArithmeticNs214.IsLogSumNeZeroPred6 (ArtinGaloisJoinNs l) H G β ld,
    (∀ (x : H → Bool × Fin β → ArtinGaloisJoinNs l) s, ∑ θ : H × G → Fin (CoreArithmeticNs214.combinatoricsGraphDef_360 (card H) β ld s) → ArtinGaloisJoinNs l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (convexMeasureDef_4 fl v q.1) q.2) = T.core_arithmetic_eq_lem_23790 fl κ s (IsSumProdMemPred2 ε x)) ∧
    ∀ s v, ArtinGaloisNs444 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * tensor_liouville_prop_lem_2 (card IsCoreArithmeticEqPred2670) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => IsCoreArithmeticLePred502 T ε v₀ i₀ e
    | some c => IsCombinatoricsGraphLePred68 T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [prod_eq_of_sum_lem_2 T ε v₀ i₀ e h x, prod_eq_of_sum_lem_52 T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact tensor_liouville_eq_lem_548 (combinatorics_graph_prop_lem_240 ε v₀ i₀ e hd core_arithmetic_eq_lem_15176 hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact tensor_liouville_eq_lem_548 (combinatorics_graph_prop_lem_1550 fl ε v₀ i₀ e' hd core_arithmetic_eq_lem_15176 hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs30
