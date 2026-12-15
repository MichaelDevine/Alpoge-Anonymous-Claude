import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.CoreArithmetic.KCoreArithmeticEqPart3
import Proofs.CoreArithmetic.KAttributeMatrixLinearLe
import Proofs.CoreArithmetic.KCoreArithmeticEqPart9
import Proofs.LinearRecurrence.KLinearRecurrenceIff
import Proofs.LinearRecurrence.UMatrixLinearNs1772

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.K
noncomputable section
namespace LinearRecurrenceNs82

theorem linear_recurrence_iff_lem_108 {g r : ℕ} (P : ℕ → Prop) : CoreArithmeticNs1482 (fun b => P (primeDef_258 g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, IsLinearRecurrenceIffPred6 g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((primeDef_258 g r).symm ⟨a, u⟩)
    exact ⟨_, (primeDef_258 g r b).2, (linear_recurrence_iff_lem_24 ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (primeDef_258 g r a).2
    refine ⟨(primeDef_258 g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (linear_recurrence_iff_lem_24 (primeDef_258 g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem linear_recurrence_prop_of_sum_lem {Ω : Type} [Field Ω] (e : AlgebraicNumbers →+* Ω)
    {A : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgebraicNumbers))} (ζ : AlgebraicNumbers) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → MatrixLinearNs1568 (Fin g) r, x (List.ofFn fun j => primeDef_258 g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      ComplexAnalyticNs60 (e ζ) D N fun b => Y (primeDef_258 g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → MatrixLinearNs1568 (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (primeDef_258 g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (primeDef_258 g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← core_arithmetic_eq_of_sum_lem_48 g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open CombinatoricsGraphNs300.U in
theorem linear_recurrence_ne_zero_lem_22 [Primcodable AlgebraicNumbers] {e : WittSubspaceNs360} (he : LinearRecurrenceNs26 e) :
    CombinatoricsGraphNs300.U.CoreArithmeticNs2824 e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      CoreArithmeticNs1482 (fun b => V 0 (primeDef_258 a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        ComplexAnalyticNs60 (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (primeDef_258 a.1.2.1 a.1.2.2 b) := by
  have := he.computable_eq_lem_950
  obtain ⟨A, hA, h⟩ := core_arithmetic_eq_zero_of_computable_sum_lem
  obtain ⟨n, en⟩ : ∃ n : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      IsLinearRecurrenceIffPred6 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    LinearRecurrenceNatNs8.computable_eq_lem_722 linear_recurrence_eq_of_computable_lem_12 (g := fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : CoreArithmeticNs2824 e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      IsLinearRecurrenceIffPred6 a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .core_arithmetic_lt_of_computable_lem hn (.core_arithmetic_exists_of_computable_lem_4 (hn.comp .fst) (.core_arithmetic_eq_lem_264 (.const r) ((WittSubspaceNs282.polynomialRingsDef_42 0 Computable.snd).eq .mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_174))
  have h₁ : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : CoreArithmeticNs2824 e fun (x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .linear_recurrence_mem_of_prime_computable_lem h₁ ((WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_2 ((WittSubspaceNs282.polynomialRingsDef_42 0 (LinearRecurrenceNatNs8.computable_eq_lem_12 (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .mvpoly_poly_eq_lem_20)
  have h₂ : Computable fun z : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : CoreArithmeticNs2824 e fun (x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_2 ((WittSubspaceNs282.polynomialRingsDef_42 0 (LinearRecurrenceNatNs8.computable_eq_lem_12 h₂)).mul (WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_4 (WittSubspaceNs282.polynomialRingsDef_42 1 Computable.snd) h₂)) h₃).eq
      .mvpoly_poly_eq_lem_20
  have a₅ : CoreArithmeticNs2824 e fun (a : (AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .core_arithmetic_lt_of_computable_lem (by fun_prop) (.all (a₃.core_arithmetic_eq_lem_240 a₄))
  refine (a₁.core_arithmetic_eq_lem_264 a₅).core_arithmetic_eq_lem_15498 ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (linear_recurrence_iff_lem_108 fun j => V 0 j ≠ 0).symm
    (linear_recurrence_prop_of_sum_lem _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open CombinatoricsGraphNs300.U in
theorem linear_recurrence_ne_zero_of_computable_lem_2 [Primcodable AlgebraicNumbers] {e : WittSubspaceNs360} (he : LinearRecurrenceNs26 e) :
    ComputablePred fun a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers =>
      CoreArithmeticNs1482 (fun b => a.2.getD (primeDef_258 a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        ComplexAnalyticNs60 a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (primeDef_258 a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.computable_eq_lem_950
  have hn : Computable fun a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : CoreArithmeticNs2824 e fun (a : ((AlgebraicNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgebraicNumbers) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      CoreArithmeticNs1482 (fun b => w (primeDef_258 a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        ComplexAnalyticNs60 (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (primeDef_258 a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((CoreArithmeticNs2824.core_arithmetic_lt_of_computable_lem hn ((WittSubspaceNs282.polynomialRingsDef_42 0 Computable.snd).eq (.const hc))).core_arithmetic_eq_lem_240 ((linear_recurrence_ne_zero_lem_22 he).comp .fst))
  refine (LinearRecurrenceNatNs8.computable_eq_lem_722 (d.prime_eq_of_computable_lem_2 he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (CoreArithmeticNs1482 (fun b => e 2 (L.getD (primeDef_258 g r b) 0) ≠ 0) ∧
      ComplexAnalyticNs60 (e 2 ζ) D N fun b => e 2 (L.getD (primeDef_258 g r b) 0)) ↔
      CoreArithmeticNs1482 (fun b => L.getD (primeDef_258 g r b) 0 ≠ 0) ∧ ComplexAnalyticNs60 ζ D N fun b => L.getD (primeDef_258 g r b) 0 := by
    rw [sum_prod_eq_zero_lem]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.ComplexAnalyticNs60]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : MatrixLinearNs1568 (Fin g) r => hw _ (primeDef_258 g r b).2]
  exact k.2 h

end LinearRecurrenceNs82

end
