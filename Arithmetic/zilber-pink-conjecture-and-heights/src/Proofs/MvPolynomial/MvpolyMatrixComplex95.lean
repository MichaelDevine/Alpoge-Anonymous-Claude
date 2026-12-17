import Proofs.MvPolynomial.MvpolyMatrixDet203
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : aux_sym_6058 Z) {P : MvPolynomial σ ℂ}
theorem of_complex_finsupp_lem [DecidableEq σ] {c : aux_sym_5412 σ j → ℂ} (h : ∀ μ : {μ : aux_sym_5412 σ j // Finsupp.weight 1 (aux_sym_1403 μ) ≠ j}, c μ.1 = 0) :
    (aux_sym_9551 c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range aux_sym_1403 := by_contra fun q => n (coeff_eq_zero_lem_10 _ q)
  exact by_contra fun q => n ((coeff_eq_lem_174 _ _).trans (h ⟨μ, q⟩))
include z
theorem aux_lem_5139 [AuxNs165 ℂ β] {S : Unit × β → Prop} (aux_sym_7769 : aux_sym_7604 (A 1 Z) S) (cc : aux_decl_368 ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ auxDef_6426 ℂ (A 4 Z) b := by
  obtain ⟨c, c1, aux_sym_10046⟩ := (AuxNs366.aux_lem_6471 Unit _ (A 1 Z) ((aux_sym_10768 z).aux_sym_8675 1) (Nat.zero_le _) cc _ aux_sym_7769 () () b h).1
  rw [aux_eq_lem_9196] at aux_sym_10046
  have al : auxDef_6426 ℂ (A 1 (A 3 Z)) c := AuxNs366.aux_sym_8548.1 Unit _ _ ((aux_sym_10768 z).aux_sym_8675 3) (Nat.zero_le _) (cc.trans (aux_le_lem_6523 (by omega) Z)) _ _ (·.elim) aux_sym_10046
  rw [aux_eq_lem_9196] at al
  exact ⟨c, c1, al⟩
theorem aux_sym_9384 (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, aux_sym_1701 Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ AuxNs30 (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card σ) 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨l'⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have aux_sym_6979 := coeff_eq_of_mvpoly_lem_9 p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : aux_sym_5412 σ j, P.coeff (aux_sym_1403 μ) ≠ 0 := by_contra fun q => n (aux_sym_6979.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (aux_sym_1403 μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have aux_sym_7769 : aux_sym_7604 (A 1 Z) fun c : Unit × (aux_sym_5412 σ j → ℂ) => (∀ μ : {μ : aux_sym_5412 σ j // Finsupp.weight 1 (aux_sym_1403 μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (aux_sym_9551 c.2) = 0) ∧ c.2 μ₀ ≠ 0 := aux_lem_3209 z
  obtain ⟨c, ⟨c1, c2, aux_sym_10146⟩, al⟩ := aux_lem_5139 z aux_sym_7769 (aux_le_lem_3231 z _) (b := fun μ => P.coeff (aux_sym_1403 μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ aux_sym_6979).trans (e y), n₀⟩
  exact ⟨aux_sym_9551 c, fun t => aux_sym_10146 ((coeff_eq_lem_174 c μ₀).symm.trans (by rw [t]; rfl)), of_complex_finsupp_lem c1,
    of_card_lem_56 (fun μ => al (μ, ())) ((aux_le_lem_3231 z _).trans (aux_le_lem_6523 (by omega) Z)), c2⟩
theorem exists_of_mvpoly_complex_lem_2 (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, aux_sym_1701 Z (x y i) ∧ aux_sym_1701 Z (x' y i)) ∧ ∀ i, aux_sym_1701 Z (a y i) ∧ aux_sym_1701 Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ AuxNs30 (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : aux_sym_2733 (aux_sym_4813 z) j 0 := ⟨l.2.1⟩
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, aux_sym_8737 ℂ (aux_sym_4813 z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, aux_sym_8737 ℂ (aux_sym_4813 z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, aux_sym_8737 ℂ (aux_sym_4813 z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have aux_sym_7769 : aux_sym_7604 (A 1 Z) fun c : Unit × (κ → aux_sym_5412 σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : aux_sym_5412 σ j // Finsupp.weight 1 (aux_sym_1403 μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (aux_sym_9551 (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (aux_sym_9551 (c.2.1 o))) ∧
      (∀ y, eval (x' y) (aux_sym_9551 (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (aux_sym_9551 (c.2.1 o)))) ∧
        eval (x y₀) (aux_sym_9551 (c.2.1 o)) ≠ 0 := aux_lem_3209 z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := aux_lem_5139 z aux_sym_7769 (aux_le_lem_3231 z _) (b := (fun i μ => (Q i).coeff (aux_sym_1403 μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => coeff_eq_of_mvpoly_lem_9 (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => aux_sym_9551 (c.1 i), c.2, fun i => ⟨of_complex_finsupp_lem (c1 i), of_card_lem_56 (fun μ => al (.inl (i, μ, ()))) ((aux_le_lem_3231 z _).trans (aux_le_lem_6523 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end aux_sym_4729.aux_sym_6445.AuxNs3854
