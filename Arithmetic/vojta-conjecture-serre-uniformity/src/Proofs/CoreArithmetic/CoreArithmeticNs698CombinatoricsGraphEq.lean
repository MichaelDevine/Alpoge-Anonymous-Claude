module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainSumEqPred36

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs698
open Flat (PolynomialRingsNs1990)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem combinatorics_graph_eq_lem_62 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    IsSumEqPred36 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [IsSumEqPred36, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def IsCoreArithmeticNeZeroPred34 (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := IsSumEqPred36 T A fun p => x (h p) p.1

theorem core_arithmetic_ne_zero_lem_774 [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : IsCoreArithmeticNeZeroPred34 h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [IsCoreArithmeticNeZeroPred34, combinatorics_graph_eq_lem_62 T (Classical.arbitrary A)] using hx

theorem core_arithmetic_le_lem_3434 {Q : Type} (F : LogPlacedTensorCost Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) (y ∘ h)) ≤ F.val (core_arithmetic_eq_lem_4396 (IsCoreArithmeticNeZeroPred34 h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_prop_lem_12 (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (IsSumEqPred36 T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, combinatorics_graph_eq_lem_62 T a₀]
    refine ite_eq_right fun core_arithmetic_eq_lem_7230 => hz fun p v a ha => ?_
    have h1 := core_arithmetic_eq_lem_7230 v a
    have h2 := core_arithmetic_eq_lem_7230 v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem sum_mem_lem_196 {K : B → Set EuclideanPlaneR2} (hK : ∀ b, (K b).Finite) (coeff_ne_zero_of_val_lem : ∀ b, (K b).Nonempty) (s : Finset B) :
    integralDef_36 (∑ b ∈ s, K b) = ∑ b ∈ s, integralDef_36 (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, coeff_ne_zero_of_val_lem b⟩
  induction s using Finset.induction_on with
  | empty => exact convex_measure_eq_zero_lem_936 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, convex_measure_eq_lem_3910 (hK b).isBounded (hsum s).1.isBounded (coeff_ne_zero_of_val_lem b) (hsum s).2, ih]

abbrev SurjStruct (node : A → B) : Type := ∀ b, {a // node a = b}

theorem surj_sum_eq_lem {node : A → B} (hn : Function.Surjective node) : Nonempty (SurjStruct node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem sum_eq_of_surj_lem [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → EuclideanPlaneR2) : PolynomialRingsNs1990 (fun a : SurjStruct node => ∑ b, pos (a b)) = ∑ b, integralDef_36 (IsAbsLePred4 node pos b) := by
  rw [convex_measure_eq_lem_5086, ← sum_mem_lem_196 (K := IsAbsLePred4 node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg integralDef_36 (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem core_arithmetic_prop_of_surj_lem_6 (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → EuclideanPlaneR2)
    (pos : A → EuclideanPlaneR2) (b : B) :
    G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      integralDef_36 (IsAbsLePred4 node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.tensor_liouville_prop_lem_124, G.convex_measure_eq_lem_3028, convex_measure_eq_lem_5086]
  congr 2
  ext p
  simp [IsAbsLePred4]

theorem card_sum_le_lem_164 (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → EuclideanPlaneR2)
    (o : ι → EuclideanPlaneR2) (prodDef_40 : V → EuclideanPlaneR2) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • prodDef_40 v) :
    Fintype.card ι * G.val (core_arithmetic_eq_lem_4396 T prodDef_40) ≤ ∑ i, G.val (core_arithmetic_eq_lem_4396 T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.convex_measure_eq_of_convex_lem T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have h_eq_hyp_8354 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = prodDef_40 := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have matrix_linear_mem_lem_1702 : ∀ i, G.val (core_arithmetic_eq_lem_4396 T fun v => y i v + -o i) = G.val (core_arithmetic_eq_lem_4396 T (y i)) := fun i =>
    G.matrix_linear_prop_lem_16 (core_arithmetic_eq_lem_4396 T (y i)) _
  simp only [h_eq_hyp_8354, matrix_linear_mem_lem_1702, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs698
