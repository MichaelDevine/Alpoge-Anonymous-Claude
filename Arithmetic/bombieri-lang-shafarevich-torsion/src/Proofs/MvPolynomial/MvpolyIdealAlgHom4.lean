import Mathlib
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Polynomial.PolyMatrixDet13
import Proofs.MvPolynomial.MvpolyMatrixDet119
import Proofs.Derivation.DerivationMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.E

noncomputable section

def mvpolyIdealComplexDef_44 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyIdealComplexDef_50 p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def complexDef_402 {n : ℕ} (C : AuxStruct209 n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ AuxNs297 N x i k ∧ AuxNs297 N' x i' k'}

def mvpolyDef_53 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (mvpolyIdealComplexDef_44 p F).Finite ∧ ∀ x ∈ mvpolyIdealComplexDef_44 p F, ∃ y ∈ aux_sym_2823 p, x = toC y

def mvpolyDef_115 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : AuxStruct209 n, C.V = mvpolyIdealComplexDef_50 p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def aux_sym_10280 : Prop := mvpolyDef_53 ∧ mvpolyDef_115

def AuxNs119 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), mvpolyIdealAlgHomDef_14 T p →
          ∀ C : AuxStruct209 n, C.V = mvpolyIdealComplexDef_50 p → ∀ P : AuxStruct203 n, Over P C → Indep P (C.S ∩ T)

def finsetDef_70 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : AuxStruct203 n, Over P C → Indep P (aux_sym_1422.H.AuxNs78 C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ complexDef_637 (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complexDef_349 N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (complexDef_402 C i k i' k' X).Finite ∧ ((complexDef_402 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def aux_sym_2639 : Prop := finsetDef_70

def auxDef_1697 : Prop := aux_sym_10280 → AuxNs119 → finsetDef_70 → aux_sym_1422.auxDef_12337

def auxDef_10279 : Prop := aux_sym_10280 ∧ AuxNs119 ∧ aux_sym_2639

def auxDef_5649 : Prop :=
  aux_sym_1422.I.aux_sym_5475 → aux_sym_1422.J.polyComplexDef_5 → aux_sym_1422.J.auxDef_1337 → aux_sym_1422.J.auxDef_9925 → aux_sym_1422.P.aux_sym_6704 → aux_sym_1422.P.aux_sym_2033 → mvpolyDef_53 → AuxNs119

def auxDef_8383 : Prop :=
  aux_sym_1422.P.aux_sym_2651 → aux_sym_1422.J.auxDef_1337 → aux_sym_1422.J.auxDef_9925 → aux_sym_1422.J.auxDef_6435 → aux_sym_1422.H.aux_sym_428 → finsetDef_70

theorem eq_of_mvpoly_ideal_lem {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AuxStruct209 n) (hC : C.V = mvpolyIdealComplexDef_50 p)
    (i k i' k' : Fin n) (X : ℝ) : mvpolyIdealComplexDef_21 p i k i' k' X = complexDef_402 C i k i' k' X := by
  unfold mvpolyIdealComplexDef_21 complexDef_402
  rw [hC]

theorem aux_subset_lem_189 {n : ℕ} (C : AuxStruct209 n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    complexDef_402 C i k i' k' X ⊆ complexDef_402 C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem aux_eq_lem_7913 {n : ℕ} (C : AuxStruct209 n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    complexDef_402 C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.aux_sym_95
  linarith

theorem mem_of_mvpoly_ideal_lem_29 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AuxStruct209 n) (hC : C.V = mvpolyIdealComplexDef_50 p)
    (y : Fin n → K) (hy : y ∈ aux_sym_2823 p) : toC y ∈ C.V := by
  rw [hC]
  exact alg_hom_complex_mem_of_mvpoly_lem_2 p y hy

theorem alg_hom_complex_eq_of_mvpoly_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : AuxStruct209 n) (hC : C.V = mvpolyIdealComplexDef_50 p)
    (y : Fin n → K) (hy : y ∈ aux_sym_2823 p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (mem_of_mvpoly_ideal_lem_29 p C hC y hy)

theorem aux_lem_9588 : auxDef_1697 := by
  intro aux_sym_4735 aux_sym_2947 h_step_27643 K h_step_43354 h_step_50792 iA n p hp hdim i k i' k' aux_sym_8036 h_step_44574 ε hε
  obtain ⟨C, h_step_35719, -, -⟩ := aux_sym_4735.2 K n p hp hdim
  have h_step_23585 : ∀ P : AuxStruct203 n, Over P C → Indep P (aux_sym_1422.H.AuxNs78 C.S i k i' k') :=
    fun P hP => aux_sym_2947 K n p hp hdim {i, k, i', k'} h_step_44574 C h_step_35719 P hP
  have h_step_35176 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ complexDef_637 (C.c a) := by
    intro a ha haS aux_sym_7610
    obtain ⟨y, hy, hy'⟩ := h_step_44574.1 a ha (C.c a) aux_sym_7610
    exact hy' (alg_hom_complex_eq_of_mvpoly_lem_2 p C h_step_35719 y hy a haS)
  have h_step_7053 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ complexDef_349 N (C.c a) (C.c b) := by
    intro a ha b hb haS h_step_23559 hab N hN
    obtain ⟨y, hy, hy'⟩ := h_step_44574.2 a ha b hb N hab
    rw [alg_hom_complex_eq_of_mvpoly_lem_2 p C h_step_35719 y hy a haS, alg_hom_complex_eq_of_mvpoly_lem_2 p C h_step_35719 y hy b h_step_23559] at hy'
    exact hy' hN
  obtain ⟨C0, aux_sym_9176⟩ := h_step_27643 n C i k i' k' aux_sym_8036 h_step_23585 h_step_35176 h_step_7053 ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [eq_of_mvpoly_ideal_lem p C h_step_35719]
  exact aux_sym_9176 X hX

theorem aux_exists_lem_342 : ∃ (C : AuxStruct209 1) (P : AuxStruct203 1), Over P C :=
  ⟨aux_sym_1422.I.polyComplexFinsetDef_3, aux_sym_1422.I.complexDef_401, aux_sym_1422.I.aux_lem_10877⟩

end

end aux_sym_1422.E
