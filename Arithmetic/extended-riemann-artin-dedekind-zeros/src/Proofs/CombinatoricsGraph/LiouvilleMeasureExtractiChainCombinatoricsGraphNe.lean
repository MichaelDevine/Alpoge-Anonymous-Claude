module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainSumEqPred36
import Proofs.TensorLiouville.CombinatoricsGraphNs36SumTensorLiouville40Part2
import Proofs.CoreArithmetic.CoreArithmeticNs698CombinatoricsGraphEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section IsSumEqPred36
variable {A : Type} [Fintype A]

private theorem combinatorics_graph_ne_zero_lem_108 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    IsSumEqPred36 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [CoreArithmeticNs698.combinatorics_graph_eq_lem_62 T (Classical.arbitrary A)] using hx

private theorem combinatorics_graph_eq_lem_2808 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    IsSumEqPred36 (tensorKronecker S T) A = tensorKronecker (IsSumEqPred36 S A) (IsSumEqPred36 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [tensorKronecker, CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem prod_iff_lem_8 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    IsSumEqPred36 (tensorPower n T) A = tensorPower n (IsSumEqPred36 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [tensorPower, CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end IsSumEqPred36

theorem CombinatoricsGraphChainNs.tensorKronecker {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : CombinatoricsGraphChainNs G S y c) (h' : CombinatoricsGraphChainNs G T y c') :
    CombinatoricsGraphChainNs G (tensorKronecker S T) y (c + c') := by
  intro A _ _ _ k
  rw [combinatorics_graph_eq_lem_2808, G.mul _ _ _ hS hT, G.mul _ _ _ (combinatorics_graph_ne_zero_lem_108 hS) (combinatorics_graph_ne_zero_lem_108 hT)]
  linarith [h A k, h' A k]

theorem CombinatoricsGraphChainNs.tensorPower {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlaneR2} {c : ℝ} (hT : T ≠ 0)
    (h : CombinatoricsGraphChainNs G T y c) (n : ℕ) : CombinatoricsGraphChainNs G (tensorPower n T) y (n * c) := by
  intro A _ _ _ k
  rw [prod_iff_lem_8, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem combinatorics_graph_prop_lem_414 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlaneR2) :
    CombinatoricsGraphChainNs G (core_arithmetic_prop_lem_1934 (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if core_arithmetic_eq_lem_15176 : v ∈ S then none else some ⟨v, mem_compl.2 core_arithmetic_eq_lem_15176⟩
  have core_arithmetic_prop_lem_2620 : ∀ v ∈ S, idx v = none := fun v core_arithmetic_eq_lem_15176 => dif_pos core_arithmetic_eq_lem_15176
  have hout : ∀ v (core_arithmetic_eq_lem_15176 : v ∉ S), idx v = some ⟨v, mem_compl.2 core_arithmetic_eq_lem_15176⟩ := fun v core_arithmetic_eq_lem_15176 => dif_neg core_arithmetic_eq_lem_15176
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rwa [core_arithmetic_prop_lem_2620 v core_arithmetic_eq_lem_15176]
    · rw [hout v core_arithmetic_eq_lem_15176]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : TensorRestricts (sum_eq_lem_390 fun i => core_arithmetic_prop_lem_1934 (A := M) (D i ×ˢ (univ : Finset A)))
      (IsSumEqPred36 (core_arithmetic_prop_lem_1934 (A := M) S) A) := by
    refine TensorRestricts.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [sum_eq_lem_390, CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀]
    simp only [core_arithmetic_prop_lem_1934]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [core_arithmetic_prop_lem_2620 u hu', core_arithmetic_prop_lem_2620 w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [core_arithmetic_prop_lem_2620 u hu, core_arithmetic_prop_lem_2620 w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : CombinatoricsGraphNs36.convex_measure_eq_lem_7024 k (univ : Finset A) = PolynomialRingsNs1990 k := by simp [CombinatoricsGraphNs36.convex_measure_eq_lem_7024, convex_measure_eq_lem_5086]
  have h_step_hyp_9594 : ∀ i, G.val (core_arithmetic_eq_lem_4396 (core_arithmetic_prop_lem_1934 (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (CombinatoricsGraphNs36.convex_measure_eq_lem_7024 y (D i) + PolynomialRingsNs1990 k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.tensor_liouville_prop_lem_124, CombinatoricsGraphNs36.combinatorics_graph_eq_lem_658 G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        CombinatoricsGraphNs36.combinatorics_graph_eq_lem_3224 y k (hD i) univ_nonempty, hk]
  have hle := G.tensor_liouville_le_lem_2 hres fun p : V × A => y p.1 + k p.2
  rw [G.sum_eq_lem_390 _ (fun i => core_arithmetic_ne_zero_lem_664 _) _, Fintype.sum_option] at hle
  simp only [h_step_hyp_9594] at hle
  simp only [D, Option.elim, CombinatoricsGraphNs36.convex_measure_eq_lem_7024, coe_singleton, Set.image_singleton, convex_measure_eq_zero_lem_936,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.tensor_liouville_prop_lem_124, CombinatoricsGraphNs36.combinatorics_graph_eq_lem_658 G y hS, CombinatoricsGraphNs36.convex_measure_eq_lem_7024]
  linarith

theorem CombinatoricsGraphChainNs.extend_2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlaneR2} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : CombinatoricsGraphChainNs G S y c ↔ CombinatoricsGraphChainNs G T y c := by
  have hE : CoreArithmeticNs1324 S T := ⟨CoreArithmeticNs1646.extend_2 e he h h0, CoreArithmeticNs1646.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      CoreArithmeticNs1324 (IsSumEqPred36 S A) (IsSumEqPred36 T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, IsSumEqPred36 S A (fun p => e p.1 (z p)) = IsSumEqPred36 T A z := fun z => by
      rw [CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀, CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀, h]
      exact CombinatoricsGraphNs36.core_arithmetic_eq_lem_6280 (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have h_deriv_hyp_28 : ∀ x, IsSumEqPred36 S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [CoreArithmeticNs698.combinatorics_graph_eq_lem_62 _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨CoreArithmeticNs1646.extend_2 (fun p => e p.1) (fun p => he p.1) h' h_deriv_hyp_28,
      CoreArithmeticNs1646.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem CombinatoricsGraphChainNs2.core_arithmetic_le_lem_4528 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤ (L - 1) * IsLogAbsExistsPred10 T (.inl true) + IsLogAbsExistsPred10 T (.inl false) +
      IsIntegralLePred8 T ξ + IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / 4 :=
  CombinatoricsGraphNs36.tensor_liouville_le_lem_124 h G hL

theorem CombinatoricsGraphChainNs2.IsConvexMeasureLePred100 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (h_le_hyp_2316 : IsLogAbsExistsPred10 T (.inl false) ≤ IsLogAbsExistsPred10 T (.inl true) + δ)
    (hQ : ∀ s, IsLogAbsExistsPred10 T (.inl s) * Y ^ 2 ≤ Q) :
    MatrixLinearReductionNs T (absDef_522 ξ L) (L * IsLogAbsExistsPred10 T (.inl true) + IsIntegralLePred8 T ξ - D)
      (IsLogAbsExistsPred10 T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => CombinatoricsGraphNs36.tensor_liouville_prop_lem_172 h G hL h_le_hyp_2316 hQ hf hD hδ
end chain

end PlacedTensorLiouville.LiouvilleMeasureExtraction
