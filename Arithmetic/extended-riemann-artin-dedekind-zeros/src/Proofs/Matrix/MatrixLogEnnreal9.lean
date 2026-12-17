module

public import Proofs.Matrix.MatrixSubmoduleLog5
import Proofs.Matrix.MatrixEnnrealEqZero2
import Proofs.General.AuxLeLemmas180

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2280
open aux_sym_279 AuxStruct26.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem card_lem_17 (S T : M.Sub ι) :
    AuxStruct315.aux_decl_247 (AuxStruct26.Sub.aux_decl_151 fun _ : J => S : M.Sub (ι × J)) (AuxStruct26.Sub.aux_decl_151 fun _ : J => T) =
      Fintype.card J * AuxStruct315.aux_decl_247 S T := by
  simp only [AuxStruct315.aux_decl_247, ← aux_eq_lem_14642, ← aux_eq_lem_2226, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.sum_eq_lem_443, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem aux_eq_lem_2393 (S T : M.Sub κ) :
    AuxStruct315.aux_decl_247 ((⊤ : M.Sub ι).aux_sym_6126 S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).aux_sym_6126 T) = AuxStruct315.aux_decl_247 S T := by
  simp only [AuxStruct315.aux_decl_247, ← aux_eq_lem_4716, aux_eq_lem_6102, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_431, sup_idem, inf_idem]
  ring
end Sums

def aux_sym_7170 (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * aux_sym_9945 (m + n)

variable {A : aux_sym_279} (d : AuxNs273 A) {I : Nat.Primes → Type}

structure AuxNs2630 (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.AuxNs457 S
  nonneg : ∀ P, 0 ≤ ε P
  aux_sym_3816 : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  aux_sym_3679 : ∀ P i, AuxStruct315.aux_decl_247 (A.red P S) (X P i) ≤ 2 * ε P

theorem log_card_le_of_matrix_lem_14 {S : A.M.Sub ι} (hS : A.AuxNs457 S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.aux_sym_9836 P t S * Real.log P - aux_sym_7170 (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (aux_sym_4418 t S) + d.deg (aux_decl_255 t S) := by
  have aux_sym_10069 := d.log_sum_le_of_matrix_lem (AuxNs3.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.aux_eq_lem_12969] at aux_sym_10069
  have law := d.log_card_le_of_matrix_lem_17 hS (zero_lt_one.trans_le hN) ht
  rw [d.eq_of_matrix_lem_790 hS] at law
  have rank : aux_sym_3844.aux_sym_6360 (aux_sym_4418 t S) ≤ Fintype.card κ :=
    (aux_sym_3844.aux_le_lem_1915 le_top).trans_eq (by rw [aux_sym_3844.aux_eq_lem_930, A.mass, mul_one])
  simp only [aux_sym_7170, mul_comm (A.aux_sym_9836 _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace AuxNs2630
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : AuxNs2630 d S X ε β) (le : β ≤ β') : AuxNs2630 d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.aux_sym_3816 s).trans le, h.aux_sym_3679⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : AuxNs2630 d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    AuxNs2630 d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.aux_sym_3816, fun P i => by rw [eq]; exact h.aux_sym_3679 P i⟩
theorem aux_le_lem_6221 (h : AuxNs2630 d S X ε β) : -d.deg S ≤ β := by
  simpa using h.aux_sym_3816 ∅
theorem aux_lem_504 (h : AuxNs2630 d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.aux_sym_3816 s, d.nonpos S h.word]
theorem aux_sym_5050 (h : AuxNs2630 d S X ε β) (J : Type) [Fintype J] :
    AuxNs2630 d (AuxStruct26.Sub.aux_decl_151 fun _ : J => S : A.M.Sub (ι × J)) (fun P i => AuxStruct26.Sub.aux_decl_151 fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨aux_lem_31152 fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.sum_eq_lem_175 fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.aux_sym_3816 s) c0]
  · rw [aux_eq_lem_15439, card_lem_17]
    nlinarith [mul_le_mul_of_nonneg_left (h.aux_sym_3679 P i) c0]
theorem aux_lem_33076 (h : AuxNs2630 d S X ε β) (κ : Type) [Fintype κ] :
    AuxNs2630 d (aux_decl_764 (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).aux_sym_6126 (X P i)) ε β := by
  refine ⟨aux_lem_33532 aux_sym_5968 h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.aux_sym_6126 _ _ aux_sym_5968 h.word, d.aux_eq_zero_lem_858, zero_add]
    exact h.aux_sym_3816 s
  · simp only [aux_decl_764, A.aux_sym_1430, aux_sym_8649, aux_eq_lem_2393]
    exact h.aux_sym_3679 P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem aux_sym_4418 (h : AuxNs2630 d S X ε β) (hN : 1 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) :
    AuxNs2630 d (aux_sym_4418 t S) (fun P i => (X P i).map (aux_sym_9362 _ t)) (fun P => ε P + A.aux_sym_9836 P t S)
      (β + aux_sym_7170 (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨of_matrix_lem_316 _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.aux_sym_3816 s, log_card_le_of_matrix_lem_14 d h.word t hN ht s, d.nonpos _ (of_matrix_lem_368 t h.word)]
  · refine (le_add_of_nonneg_right (AuxStruct315.aux_le_lem_7355 _ _)).trans ((le_of_matrix_lem_45 P t S (X P i)
      (aux_ne_lem_227 P (d.summable t S h.word))).trans ?_)
    linarith [h.aux_sym_3679 P i]
theorem aux_decl_255 (h : AuxNs2630 d S X ε β) (hN : 1 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) :
    AuxNs2630 d (aux_decl_255 t S) (fun P i => X P i ⊓ aux_sym_254 (aux_sym_9362 _ t) ⊥) (fun P => ε P + A.aux_sym_9836 P t S)
      (β + aux_sym_7170 (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨of_matrix_lem_368 t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.aux_sym_3816 s, log_card_le_of_matrix_lem_14 d h.word t hN ht s, d.nonpos _ (of_matrix_lem_316 (aux_sym_9362 ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (AuxStruct315.aux_le_lem_7355 _ _)).trans ((le_of_matrix_lem_45 P t S (X P i)
      (aux_ne_lem_227 P (d.summable t S h.word))).trans ?_)
    linarith [h.aux_sym_3679 P i]
private theorem matrix_eq_lem_179 (R : Type) [CommRing R] [DecidableEq κ] :
    aux_sym_9362 R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem aux_sym_254 (t : Matrix ι κ ℤ) (h : AuxNs2630 d S X ε β) (hN : 1 ≤ N) (ht : matrixDef_16 (aux_sym_9362 ℚ t) N) :
    ∃ ε', AuxNs2630 d (S.aux_sym_254 (aux_sym_9362 ℚ t) : A.M.Sub κ) (fun P i => (X P i).aux_sym_254 (aux_sym_9362 _ t)) ε'
      (β + aux_sym_7170 (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        aux_sym_7170 (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.aux_lem_33076 κ).aux_decl_255 (AuxNs6798.aux_decl_172 t) hN (by
    rintro k (i | j)
    · simpa [AuxNs6798.aux_decl_172] using ht k i
    · simp [AuxNs6798.aux_decl_172, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).aux_sym_4418 (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [AuxNs6798.aux_eq_lem_11199, aux_sym_279.aux_sym_4418, matrix_eq_lem_179, AuxNs6798.aux_eq_lem_12115,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [AuxNs6798.eq_of_matrix_lem_439, matrix_eq_lem_179]
  exact (AuxNs6798.aux_eq_lem_12115 _ _).symm
end AuxNs2630
end AuxNs2280
end aux_sym_4249
