module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainSumEqPred36
import Proofs.TensorLiouville.CombinatoricsGraphNs36SumTensorLiouville40

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section IsSumEqPred36
variable {A : Type} [Fintype A]

open Classical in
private theorem combinatorics_graph_eq_lem_62 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    IsSumEqPred36 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [IsSumEqPred36, sum_eq_single fun v => z (v, a₀)]
  · exact CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem combinatorics_graph_ne_zero_lem_108 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : IsSumEqPred36 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [combinatorics_graph_eq_lem_62 T (Classical.arbitrary A)] using hx

private theorem combinatorics_graph_eq_lem_2808 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    IsSumEqPred36 (tensorKronecker S T) A = tensorKronecker (IsSumEqPred36 S A) (IsSumEqPred36 T A) := by
  funext z
  simp only [tensorKronecker, combinatorics_graph_eq_lem_62 _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem prod_iff_lem_8 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : IsSumEqPred36 (tensorPower n T) A = tensorPower n (IsSumEqPred36 T A) := by
  funext z
  simp only [tensorPower, combinatorics_graph_eq_lem_62 _ (Classical.arbitrary A), prod_ite_zero]
  exact CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end IsSumEqPred36

private theorem prod_eq_lem_24 {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 h)

theorem CombinatoricsGraphChainNs.tensorKronecker {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : CombinatoricsGraphChainNs G S y c) (h' : CombinatoricsGraphChainNs G T y c') : CombinatoricsGraphChainNs G (tensorKronecker S T) y (c + c') := by
  intro A _ _ _ k
  rw [combinatorics_graph_eq_lem_2808, G.mul _ _ _ hS hT, G.mul _ _ _ (combinatorics_graph_ne_zero_lem_108 hS) (combinatorics_graph_ne_zero_lem_108 hT)]
  linarith [h A k, h' A k]

theorem CombinatoricsGraphChainNs.tensorPower {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlaneR2} {c : ℝ} (hT : T ≠ 0) (h : CombinatoricsGraphChainNs G T y c)
    (n : ℕ) : CombinatoricsGraphChainNs G (tensorPower n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [prod_iff_lem_8, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem combinatorics_graph_prop_lem_414 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → EuclideanPlaneR2) :
    CombinatoricsGraphChainNs G (core_arithmetic_prop_lem_1934 (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if core_arithmetic_eq_lem_15176 : v ∈ S then none else some ⟨v, mem_compl.2 core_arithmetic_eq_lem_15176⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases core_arithmetic_eq_lem_15176 : v ∈ S <;> simp [D, idx, core_arithmetic_eq_lem_15176, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ core_arithmetic_eq_lem_15176)
  have block : ∀ i, G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (CombinatoricsGraphNs36.convex_measure_eq_lem_7024 y (D i) + PolynomialRingsNs1990 k) * Real.log (Fintype.card M) := fun i => by
    rw [G.tensor_liouville_prop_lem_124, CombinatoricsGraphNs36.combinatorics_graph_eq_lem_658 G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      CombinatoricsGraphNs36.combinatorics_graph_eq_lem_3224 y k (hD i) univ_nonempty, convex_measure_eq_lem_5086, ← Set.image_univ, ← coe_univ]
    rfl
  have res : TensorRestricts (sum_eq_lem_390 (X := fun _ _ => M) fun i => core_arithmetic_prop_lem_1934 (A := M) (D i ×ˢ (univ : Finset A)))
      (IsSumEqPred36 (core_arithmetic_prop_lem_1934 (A := M) S) A) := TensorRestricts.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [sum_eq_lem_390, combinatorics_graph_eq_lem_62 _ a₀, core_arithmetic_prop_lem_1934, ← ite_and]
    refine prod_eq_lem_24 ⟨fun h => ⟨fun v a => ?_, fun u hu v core_arithmetic_eq_lem_15176 => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 core_arithmetic_eq_lem_15176]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.tensor_liouville_le_lem_2 res _)
  have h_step_hyp_18460 : ∀ v, CombinatoricsGraphNs36.convex_measure_eq_lem_7024 y {v} = 0 := fun v => by rw [CombinatoricsGraphNs36.convex_measure_eq_lem_7024, coe_singleton, Set.image_singleton, convex_measure_eq_zero_lem_936]
  rw [G.sum_eq_lem_390 _ fun i => core_arithmetic_ne_zero_lem_664 _, G.tensor_liouville_prop_lem_124, CombinatoricsGraphNs36.combinatorics_graph_eq_lem_658 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, h_step_hyp_18460, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem CombinatoricsGraphChainNs.extend_2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : CombinatoricsGraphChainNs G S y c ↔ CombinatoricsGraphChainNs G T y c := by
  classical
  have base := G.congr ⟨CoreArithmeticNs1646.extend_2 e he h h0, CoreArithmeticNs1646.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, IsSumEqPred36 S A (fun p => e p.1 (z p)) = IsSumEqPred36 T A z := fun z => by
    simp only [combinatorics_graph_eq_lem_62 _ a₀, h]
    exact CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 (forall₂_congr fun v _ => (he v).eq_iff)
  have h_deriv_hyp_28 : ∀ z, IsSumEqPred36 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [combinatorics_graph_eq_lem_62 _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have IsConvexMeasureLePred100 : CoreArithmeticNs1324 (IsSumEqPred36 S A) (IsSumEqPred36 T A) := ⟨CoreArithmeticNs1646.extend_2 (fun p : V × A => e p.1) (fun p => he p.1) h' h_deriv_hyp_28,
    CoreArithmeticNs1646.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr IsConvexMeasureLePred100]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem CombinatoricsGraphChainNs2.core_arithmetic_le_lem_4528 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤ (L - 1) * IsLogAbsExistsPred10 T (.inl true) + IsLogAbsExistsPred10 T (.inl false) + IsIntegralLePred8 T ξ +
      IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / 4 := CombinatoricsGraphNs36.tensor_liouville_le_lem_124 h G hL

theorem CombinatoricsGraphChainNs2.IsConvexMeasureLePred100 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (h_le_hyp_2316 : IsLogAbsExistsPred10 T (.inl false) ≤ IsLogAbsExistsPred10 T (.inl true) + δ) (hQ : ∀ s, IsLogAbsExistsPred10 T (.inl s) * Y ^ 2 ≤ Q) :
    MatrixLinearReductionNs T (absDef_522 ξ L) (L * IsLogAbsExistsPred10 T (.inl true) + IsIntegralLePred8 T ξ - D)
      (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => CombinatoricsGraphNs36.tensor_liouville_prop_lem_172 h G hL h_le_hyp_2316 hQ hf hD hδ
end chain

end PlacedTensorLiouville.LiouvilleMeasureExtraction
