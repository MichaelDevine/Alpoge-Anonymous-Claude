module
public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Matrix.MatrixSubmoduleRingHom6
import Proofs.Measure.MeasureMatrixFilterLe7
import Proofs.Matrix.MatrixEnnrealEqZero2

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
  ext k (i | k')
  · simp [aux_decl_172]
  · by_cases h : k = k' <;> simp [aux_decl_172, h]

section Graph
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev aux_sym_38 : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).aux_sym_6126 Λ ⊓ aux_sym_254 (aux_decl_172 t) ⊥

omit [DecidableEq ι] in
theorem aux_iff_lem_50 {x : ι ⊕ κ → M.W} : x ∈ (aux_sym_38 t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ aux_sym_47 M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_252, Submodule.mem_top,
    true_and, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, aux_decl_172, aux_sym_573, aux_sym_7709,
    aux_sym_324, add_neg_eq_zero]

theorem aux_eq_lem_12115 : (aux_sym_38 t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.aux_sym_254 t := by
  refine AuxStruct26.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (aux_iff_lem_50 t Λ).1 hx
    rwa [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_573, aux_sym_324, aux_sym_2933, add_zero, h₂]
  · refine ⟨Sum.elim y (aux_sym_47 M.W t y), (aux_iff_lem_50 t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [aux_sym_573, aux_sym_324, aux_sym_2933, add_zero]; rfl

theorem matrix_eq_lem_102 : aux_sym_38 t Λ ⊓ aux_sym_254 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_573] using hp
  have hx := h0 ▸ (aux_iff_lem_50 t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem aux_eq_lem_15430 : aux_sym_3844.aux_sym_6360 (aux_sym_38 t Λ) = aux_sym_3844.aux_sym_6360 (M := M) (Λ.aux_sym_254 t) := by
  rw [aux_sym_3844.eq_of_matrix_lem_354 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), aux_eq_lem_12115, matrix_eq_lem_102, aux_sym_3844.aux_eq_zero_lem_1398,
    add_zero]

omit [DecidableEq ι] in
theorem aux_eq_lem_809 (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).aux_sym_6126 Λ).map (aux_decl_172 t) = ⊤ := by
  rw [aux_decl_172, AuxStruct26.Sub.matrix_eq_lem_72, h, top_sup_eq]
end Graph

variable {A : aux_sym_279} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem aux_eq_lem_11199 (Λ : A.M.Sub κ) : aux_decl_255 (aux_decl_172 t) (aux_decl_764 ⊤ Λ) = aux_sym_38 (aux_sym_9362 ℚ t) Λ := by
  rw [aux_sym_279.aux_decl_255, eq_of_matrix_lem_439]

theorem aux_le_lem_9387 (d : AuxNs273 A) (hΛ : A.AuxNs457 Λ) (P : Nat.Primes) :
    aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((A.red P Λ).aux_sym_254 (aux_sym_9362 _ t)) - aux_sym_3844.aux_sym_6360 (M := A.M) (Λ.aux_sym_254 (aux_sym_9362 ℚ t)) ≤
      A.aux_sym_9836 P (aux_decl_172 t) (aux_decl_764 ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := aux_decl_764 ⊤ Λ with hS
  have hQ := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 ℚ (aux_decl_172 t)) S
  rw [show S ⊓ aux_sym_254 (aux_sym_9362 ℚ (aux_decl_172 t)) ⊥ = aux_decl_255 (aux_decl_172 t) S from rfl, hS, aux_eq_lem_11199, aux_eq_lem_15430, ← hS] at hQ
  have h_step_23599 : A.red P S = (⊤ : (A.res P).M.Sub ι).aux_sym_6126 (A.red P Λ) := by
    rw [hS, aux_decl_764, A.aux_sym_1430, aux_sym_279.aux_sym_8649]
  have hK := aux_sym_3844.eq_of_matrix_lem_354 (aux_sym_9362 _ (aux_decl_172 t)) (A.red P S)
  rw [eq_of_matrix_lem_439, h_step_23599, aux_eq_lem_15430, ← h_step_23599, ← eq_of_matrix_lem_439, A.aux_sym_9838] at hK
  have hr := ENNReal.toReal_mono (aux_sym_279.aux_ne_lem_227 P
    (d.summable _ _ (aux_sym_279.aux_lem_33532 aux_sym_279.aux_sym_5968 hΛ))) (A.aux_sym_8319 P (aux_decl_172 t) S).2
  rw [aux_sym_3844.aux_eq_lem_7888 (A.aux_sym_8319 P (aux_decl_172 t) S).1, A.aux_sym_9838] at hr
  rw [aux_sym_279.eq_of_matrix_lem_838]; linarith

variable (d : AuxNs273 A) (ν : AuxNs3 A)

theorem card_le_lem_219 (hΛ : A.AuxNs457 Λ) : d.logSumDef_23 ν (aux_decl_255 (aux_decl_172 t) (aux_decl_764 ⊤ Λ)) ≤
    d.logSumDef_23 ν (Λ.aux_sym_254 (aux_sym_9362 ℚ t) : A.M.Sub ι) + aux_sym_9945 (Fintype.card ι + Fintype.card κ) := by
  have hG := aux_sym_279.of_matrix_lem_368 (aux_decl_172 t) (aux_sym_279.aux_lem_33532 aux_sym_279.aux_sym_5968 hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : aux_sym_9362 ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.log_sum_le_of_matrix_lem ν p hG ∅ (Finset.disjoint_empty_left _)
  have aux_sym_6589 := d.matrix_card_le_lem_11 hG
  rw [← d.eq_of_matrix_lem_790 hG, hp] at h
  rw [aux_eq_lem_11199] at h aux_sym_6589 ⊢
  rw [aux_sym_279.aux_decl_255, aux_sym_279.aux_sym_4418, hp, matrix_eq_lem_102, aux_eq_lem_12115, d.aux_eq_zero_lem_23] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def aux_sym_2476 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * aux_sym_9945 (m + 2 * n)

theorem log_card_le_of_finset_lem_25 (hΛ : A.AuxNs457 Λ) {N : ℝ} (hN : 1 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.logSumDef_23 ν Λ - d.logSumDef_23 ν (aux_sym_4418 (aux_decl_172 t) (aux_decl_764 ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_decl_172 t) (aux_decl_764 ⊤ Λ) -
      aux_sym_2476 (Fintype.card ι) (Fintype.card κ) N ≤ d.logSumDef_23 ν (Λ.aux_sym_254 (aux_sym_9362 ℚ t) : A.M.Sub ι) := by
  have hS := aux_sym_279.aux_lem_33532 (aux_sym_279.aux_sym_5968 (ι := ι)) hΛ
  have h := d.log_sum_le_of_matrix_lem ν (aux_decl_172 t) hS s hs
  have hk := card_le_lem_219 t d ν hΛ
  have hn : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_172 t)) N := by
    rw [eq_of_matrix_lem_439]; rintro k (i | k')
    · simpa [aux_decl_172] using ht k i
    · by_cases e : k = k' <;> simp [aux_decl_172, e, hN, zero_le_one.trans hN]
  have aux_sym_6589 := d.log_card_le_of_matrix_lem_17 hS (by linarith) hn
  rw [d.eq_of_matrix_lem_790 hS, Fintype.card_sum, add_assoc, ← two_mul] at aux_sym_6589
  have hl := aux_sym_3844.aux_le_lem_1915 (M := A.M) (le_top : (aux_decl_764 ⊤ Λ).map (aux_sym_9362 ℚ (aux_decl_172 t)) ≤ ⊤)
  rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : aux_sym_9945 (Fintype.card ι + Fintype.card κ) ≤ aux_sym_9945 (Fintype.card ι + 2 * Fintype.card κ) :=
    aux_lem_27594 (by omega)
  rw [d.aux_eq_lem_9917 ν aux_sym_279.aux_sym_5968 hΛ, d.aux_eq_zero_lem_1733, zero_add] at h
  unfold aux_sym_2476
  linarith

end AuxNs6798
end aux_sym_4249
