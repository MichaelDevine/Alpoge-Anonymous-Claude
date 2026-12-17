module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Matrix.MatrixLinearMapRingHom11
import Proofs.Measure.MeasureMatrixFilterLe2
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def aux_decl_172 {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem eq_of_matrix_lem_439 (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : aux_sym_9362 R (aux_decl_172 t) = aux_decl_172 (aux_sym_9362 R t) := by
  ext k (i | j) <;> simp [aux_decl_172, one_apply]

section Graph
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev aux_sym_38 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).aux_sym_6126 Λ ⊓ aux_sym_254 (aux_decl_172 t) ⊥

omit [DecidableEq ι] in
theorem aux_iff_lem_50 {x : ι ⊕ κ → M.W} : x ∈ (aux_sym_38 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ aux_sym_47 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [aux_iff_lem_49, aux_iff_lem_1132, aux_lem_554, true_and, iff_of_matrix_lem, aux_sym_334, aux_decl_172, aux_sym_573, aux_sym_7709, aux_sym_324,
    add_neg_eq_zero]

theorem aux_eq_lem_12115 : (aux_sym_38 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.aux_sym_254 t := by
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_sym_206, aux_iff_lem_50, iff_of_matrix_lem, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (aux_sym_47 M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem matrix_eq_lem_102 : aux_sym_38 t Λ ⊓ aux_sym_254 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => aux_sym_334.2 ?_
  obtain ⟨hx, h₀⟩ := aux_iff_lem_49.1 hx
  rw [iff_of_matrix_lem, aux_sym_334, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero] at h₀
  have h₁ := ((aux_iff_lem_50 t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem aux_eq_lem_15430 : aux_sym_3844.aux_sym_6360 (aux_sym_38 t Λ) = aux_sym_3844.aux_sym_6360 (M := M) (Λ.aux_sym_254 t) := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), aux_eq_lem_12115, matrix_eq_lem_102, aux_sym_3844.aux_eq_zero_lem_1398, add_zero]

omit [DecidableEq ι] in
theorem aux_eq_lem_809 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).aux_sym_6126 Λ).map (aux_decl_172 t) = ⊤ := by
  rw [aux_decl_172, matrix_eq_lem_72, h, top_sup_eq]
end Graph

variable {A : aux_sym_279} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem aux_eq_lem_11199 (Λ : A.M.Sub κ) : aux_decl_255 (aux_decl_172 t) (aux_decl_764 ⊤ Λ) = aux_sym_38 (aux_sym_9362 ℚ t) Λ := by
  rw [aux_decl_255, eq_of_matrix_lem_439]

theorem aux_le_lem_9387 (d : AuxNs273 A) (hΛ : A.AuxNs457 Λ) (P : Nat.Primes) :
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P Λ).aux_sym_254 (aux_sym_9362 _ t)) - aux_sym_3844.aux_sym_6360 (M := A.M) (Λ.aux_sym_254 (aux_sym_9362 ℚ t)) ≤
      A.aux_sym_9836 P (aux_decl_172 t) (aux_decl_764 ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.aux_sym_8319 P (aux_decl_172 t) (aux_decl_764 ⊤ Λ)
  have image := ENNReal.toReal_mono (aux_ne_lem_227 P (d.summable (aux_decl_172 t) _ (aux_lem_33532 aux_sym_5968 hΛ))) hrel
  have below := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (aux_decl_172 t)) (aux_decl_764 (⊤ : A.M.Sub ι) Λ)
  have above := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 (aux_sym_7243 P) (aux_decl_172 t)) (A.red P (aux_decl_764 (⊤ : A.M.Sub ι) Λ))
  rw [aux_sym_3844.aux_eq_lem_7888 hle, A.aux_sym_9838, ← eq_of_matrix_lem_838] at image
  rw [A.aux_sym_9838] at above
  rw [← aux_eq_lem_15430, ← aux_eq_lem_15430, aux_sym_38, aux_sym_38, ← eq_of_matrix_lem_439, ← eq_of_matrix_lem_439, ← aux_sym_8649 P, ← A.aux_sym_1430]
  linarith

variable (d : AuxNs273 A) (ν : AuxNs3 A)

theorem card_le_lem_219 (hΛ : A.AuxNs457 Λ) : d.logSumDef_23 ν (aux_decl_255 (aux_decl_172 t) (aux_decl_764 ⊤ Λ)) ≤
    d.logSumDef_23 ν (Λ.aux_sym_254 (aux_sym_9362 ℚ t) : A.M.Sub ι) + aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  have hK := of_matrix_lem_368 (aux_decl_172 t) (aux_lem_33532 aux_sym_5968 hΛ)
  have cast : aux_sym_9362 ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have aux_sym_10069 := d.log_sum_le_of_matrix_lem ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matrix_card_le_lem_11 hK
  rw [← cast, d.eq_of_matrix_lem_790 hK] at cut
  rw [aux_eq_lem_11199] at aux_sym_10069 cut ⊢
  rw [aux_decl_255, aux_sym_4418, cast, matrix_eq_lem_102, aux_eq_lem_12115, d.aux_eq_zero_lem_23, Finset.sum_empty] at aux_sym_10069
  linarith

def aux_sym_2476 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * aux_sym_9945 (m + 2 * n)

theorem log_card_le_of_finset_lem_25 (hΛ : A.AuxNs457 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.logSumDef_23 ν Λ - d.logSumDef_23 ν (aux_sym_4418 (aux_decl_172 t) (aux_decl_764 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_decl_172 t) (aux_decl_764 ⊤ Λ) -
      aux_sym_2476 (Fintype.card ι) (Fintype.card κ) N ≤ d.logSumDef_23 ν (Λ.aux_sym_254 (aux_sym_9362 ℚ t) : A.M.Sub ι) := by
  have hS : A.AuxNs457 (aux_decl_764 (⊤ : A.M.Sub ι) Λ) := aux_lem_33532 aux_sym_5968 hΛ
  have norm : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_172 t)) N := by
    rintro k (i | j)
    · simpa [aux_decl_172] using ht k i
    · by_cases h : k = j
      · simpa [aux_decl_172, h] using hN
      · simpa [aux_decl_172, h] using zero_le_one.trans hN
  have aux_sym_10069 := d.log_sum_le_of_matrix_lem ν (aux_decl_172 t) hS s hs
  have law := d.log_card_le_of_matrix_lem_17 hS (zero_lt_one.trans_le hN) norm
  have cut := card_le_lem_219 t d ν hΛ
  have rank : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (aux_decl_172 t) (aux_decl_764 ⊤ Λ)) ≤ Fintype.card κ :=
    (aux_sym_3844.aux_le_lem_1915 le_top).trans_eq (by rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) := aux_lem_27594 (by omega)
  rw [d.eq_of_matrix_lem_790 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.aux_eq_lem_9917 ν aux_sym_5968 hΛ, d.aux_eq_zero_lem_1733, zero_add] at aux_sym_10069
  rw [aux_sym_2476]
  linarith

end AuxNs6798
end aux_sym_4249
