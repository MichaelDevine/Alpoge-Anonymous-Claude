import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem combinatorics_graph_iff_lem_430 {α : Type} (q : α → Prop) (a b : ArtinGaloisJoinNs α) : (a ⊓ b).CoreArithmeticNs186 q ↔ a.CoreArithmeticNs186 q ∧ b.CoreArithmeticNs186 q := Iff.rfl

theorem combinatorics_graph_le_lem_1754 {α β : Type} (g : α → ArtinGaloisJoinNs β) (c : ℕ) (hg : ∀ a, absDef_456 (g a) ≤ c) (x : ArtinGaloisJoinNs α) :
    absDef_456 (x.polynomial_rings_eq_lem_4 g) ≤ c * absDef_456 x := by
  induction x with
  | atom a => simpa [ArtinGaloisJoinNs.polynomial_rings_eq_lem_4, absDef_456] using hg a
  | sup x y ih ih' =>
    simp only [ArtinGaloisJoinNs.polynomial_rings_eq_lem_4, absDef_456]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [ArtinGaloisJoinNs.polynomial_rings_eq_lem_4, absDef_456]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem polynomial_rings_eq_of_abs_lem_10 {α : Type} (x₀ : ArtinGaloisJoinNs α) : ∀ l : List (ArtinGaloisJoinNs α), absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) = absDef_456 x₀ + (l.map absDef_456).sum
  | [] => by simp [ArtinGaloisJoinNs.coreArithmeticDef_30]
  | a :: l => by
    have ih := polynomial_rings_eq_of_abs_lem_10 x₀ l
    simp only [ArtinGaloisJoinNs.coreArithmeticDef_30] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, absDef_456, ih]
    omega

theorem combinatorics_graph_eq_of_abs_lem_12 {α : Type} (x₀ : ArtinGaloisJoinNs α) : ∀ l : List (ArtinGaloisJoinNs α), absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_104 x₀ l) = absDef_456 x₀ + (l.map absDef_456).sum
  | [] => by simp [ArtinGaloisJoinNs.coreArithmeticDef_104]
  | a :: l => by
    have ih := combinatorics_graph_eq_of_abs_lem_12 x₀ l
    simp only [ArtinGaloisJoinNs.coreArithmeticDef_104] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, absDef_456, ih]
    omega

theorem combinatorics_graph_le_of_abs_lem_8 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => ArtinGaloisJoinNs.atom (f b)).map absDef_456).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, combinatorics_graph_le_of_abs_lem_8 f l, absDef_456]
    omega

section CoreArithmeticNs3364
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : CoreArithmeticNs3364) {V : Type} [Zero V]

theorem card_le_lem_488 : absDef_456 (G.CoreArithmeticNs3364.M dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) ≤ 2 * max (Fintype.card (G.WittSubspaceNs122 dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.WittSubspaceNs122 dep))
  rw [Finset.card_univ] at hlen
  unfold G.CoreArithmeticNs3364.M
  split
  · simp only [absDef_456]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [combinatorics_graph_eq_of_abs_lem_12, List.map_map]
    have h_eq_hyp_9734 : (absDef_456 ∘ G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s (V := V) : G.WittSubspaceNs122 dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [h_eq_hyp_9734, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : absDef_456 (G.CoreArithmeticNs3364.coreArithmeticDef_504 dep s β : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) = 2 := rfl
    rw [h2]
    omega

theorem card_eq_lem_64 : absDef_456 (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) =
    absDef_456 (G.CoreArithmeticNs3364.M dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) + 1 + Fintype.card (G.WittSubspaceNs122 dep) := by
  have h := polynomial_rings_eq_of_abs_lem_10 (ArtinGaloisJoinNs.atom (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 dep s 1 1 : G.CoreArithmeticModNs dep V))
    ((Finset.univ : Finset (G.WittSubspaceNs122 dep)).toList.map fun β => ArtinGaloisJoinNs.atom (G.CoreArithmeticNs3364.convex_measure_eq_lem_7024 dep β (s.A + s.ε * s.N)))
  rw [combinatorics_graph_le_of_abs_lem_8, Finset.length_toList, Finset.card_univ] at h
  show absDef_456 (G.CoreArithmeticNs3364.M dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) + absDef_456 (ArtinGaloisJoinNs.coreArithmeticDef_30 _ _) = _
  rw [h]
  simp only [absDef_456]
  omega

theorem combinatorics_graph_eq_lem_3588 (a : Arithmetic2.CoreArithmeticNs2806 ι V) : absDef_456 (G.CoreArithmeticNs3364.S dep s a) =
    absDef_456 (G.CoreArithmeticNs3364.M dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) + 1 + absDef_456 (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep V)) := by
  cases a <;> rfl

theorem card_le_lem_1036 (a : Arithmetic2.CoreArithmeticNs2806 ι V) :
    absDef_456 (G.CoreArithmeticNs3364.S dep s a) ≤ 5 * max (Fintype.card (G.WittSubspaceNs122 dep)) 1 + 2 := by
  rw [combinatorics_graph_eq_lem_3588, card_eq_lem_64]
  have h1 := card_le_lem_488 dep s (V := V)
  have h2 : Fintype.card (G.WittSubspaceNs122 dep) ≤ max (Fintype.card (G.WittSubspaceNs122 dep)) 1 := le_max_left _ _
  omega

theorem card_le_lem_664 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.WittSubspaceNs122 dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.WittSubspaceNs122 dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.WittSubspaceNs122 dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end CoreArithmeticNs3364

theorem combinatorics_graph_eq_lem_4776 : IsCoreArithmeticLePred350 := by
  intro T s m h b x
  have hk := h.wf.card
  have h_eq_hyp_4536 : Fintype.card (G.WittSubspaceNs122 T.dep) ≤ m ^ 2 := by
    have h1 := card_le_lem_664 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have matrix_linear_eq_zero_lem_508 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic2.CoreArithmeticNs2806 T.ι T.V,
      absDef_456 (G.CoreArithmeticNs3364.S (V := ArtinGaloisNs1088 T) T.dep s (G.absDef_576 (fun v => ((v, b) : ArtinGaloisNs1088 T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := card_le_lem_1036 (V := ArtinGaloisNs1088 T) T.dep s (G.absDef_576 (fun v => ((v, b) : ArtinGaloisNs1088 T)) a)
    have h4 : max (Fintype.card (G.WittSubspaceNs122 T.dep)) 1 ≤ m ^ 2 := max_le h_eq_hyp_4536 matrix_linear_eq_zero_lem_508
    generalize m ^ 2 = M at *
    omega
  exact combinatorics_graph_le_lem_1754 _ _ hS x

theorem combinatorics_graph_eq_lem_5312 : IsCoreArithmeticMemPred44 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic2.WittSubspaceNs74.K at hK
  rw [ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic2.WittSubspaceNs74.K
    rw [polynomial_rings_eq_of_abs_lem_10, List.map_map]
    rfl
  · have hf' := (combinatorics_graph_iff_lem_430 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((ArtinGaloisJoinNs.core_arithmetic_iff_lem_948 _ _).1 hf'.2).1⟩

end Arithmetic2.E.CoreArithmeticNs2322
