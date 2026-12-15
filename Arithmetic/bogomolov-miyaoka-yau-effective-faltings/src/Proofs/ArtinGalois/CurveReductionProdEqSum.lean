module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1850

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem ArtinGaloisNs1850.prod_eq_of_sum_lem_20 {s : ArtinGaloisNs502} (inf good : Bool) {L : Set s.CoreArithmeticStruct60}
    {c : Fin (coreArithmeticDef_1262 s.σ.g 4) → s.CoreArithmeticStruct60} (hc : ∀ l, c l ∈ L)
    {γ : Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (coreArithmeticDef_1262 s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.coreArithmeticDef_362 * s.β.d)
    {i : Fin (coreArithmeticDef_1262 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.logSumDef_4) :
    ∃ t : ArtinGaloisNs1850 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : CoreArithmeticStruct444 s.σ.g → K) l,
        ∏ j, u j ^ (t.polynomialRingsDef_1234 l j : ℕ) = ∏ a, u (s.coreArithmeticDef_560 a) ^ γ l a := by
  let e : Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.coreArithmeticDef_560 a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.coreArithmeticDef_362 * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            polynomialRingsDef_1234 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            deriv_supp_norm_eq_zero_lem := fun l a j => ⟨e l j + if j = s.coreArithmeticDef_560 a then 1 else 0, by
              have := he l j
              show _ < s.σ.coreArithmeticDef_362 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            core_arithmetic_eq_lem_3954 := hc
            prop_fld_1144 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.coreArithmeticDef_560 a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem ArtinGaloisNs1850.convex_measure_eq_lem_4896 {s : ArtinGaloisNs502} (inf good : Bool) {L : Set s.CoreArithmeticStruct60}
    {c : Fin (coreArithmeticDef_1262 s.σ.g 4) → s.CoreArithmeticStruct60} (hc : ∀ l, c l ∈ L) {γ : Fin (coreArithmeticDef_1262 s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.coreArithmeticDef_362 * s.β.d) {i : Fin (coreArithmeticDef_1262 s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.logSumDef_4) :
    ∃ t : ArtinGaloisNs1850 s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : CoreArithmeticStruct444 s.σ.g → K) l, ∏ j, u j ^ (t.polynomialRingsDef_1234 l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.coreArithmeticDef_362 * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            polynomialRingsDef_1234 := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            deriv_supp_norm_eq_zero_lem := fun l a j => ⟨e l j + if j = s.coreArithmeticDef_560 a then 1 else 0, by
              have := he l j
              show _ < s.σ.coreArithmeticDef_362 * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            core_arithmetic_eq_lem_3954 := hc
            prop_fld_1144 := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem ArtinGaloisNs502.artin_galois_le_lem_612 (s : ArtinGaloisNs502) :
    s.σ.coreArithmeticDef_362 * s.β.d * (4 * s.wittSubspaceDef_754) ≤ s.logSumDef_4 ∧
      4 * s.wittSubspaceDef_754 + s.σ.coreArithmeticDef_362 * s.β.d ≤ s.logSumDef_4 ∧
      s.σ.coreArithmeticDef_362 * s.β.d * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) ≤ s.logSumDef_4 := by
  have hk : 1 ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.coreArithmeticDef_362 := by
    have := s.σ.two_le
    unfold WittSubspaceNs8.coreArithmeticDef_362
    omega
  have hy : 1 ≤ s.wittSubspaceDef_754 := by
    have : 1 ≤ s.σ.coreArithmeticDef_362 ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold ArtinGaloisNs502.wittSubspaceDef_754
    omega
  have hW : 4 * s.wittSubspaceDef_754 ≤ (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754 := Nat.mul_le_mul_right _ (by omega)
  show s.σ.coreArithmeticDef_362 * s.β.d * (4 * s.wittSubspaceDef_754) ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) * (s.σ.coreArithmeticDef_362 * s.β.d + 1) *
      ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) ∧
    4 * s.wittSubspaceDef_754 + s.σ.coreArithmeticDef_362 * s.β.d ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) * (s.σ.coreArithmeticDef_362 * s.β.d + 1) *
      ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) ∧
    s.σ.coreArithmeticDef_362 * s.β.d * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) ≤
      Fintype.card (CoreArithmeticStruct444 s.σ.g) * (s.σ.coreArithmeticDef_362 * s.β.d + 1) * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754)
  generalize (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754 = W at hW ⊢
  generalize s.σ.coreArithmeticDef_362 * s.β.d = x
  generalize s.wittSubspaceDef_754 = y at hy hW ⊢
  generalize Fintype.card (CoreArithmeticStruct444 s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) {f : CoreArithmeticStruct508 s.σ.g → X.K}

theorem coeff_prod_eq_lem_10 (hf : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1) (t : ArtinGaloisNs1850 s) (sc : CoreArithmeticStruct444 s.σ.g → X.F)
    (l a : Fin (coreArithmeticDef_1262 s.σ.g 4)) :
    C.primeSpectrumMatrixCoeffDef f t sc l a = ((C.matrixDef_10 (t.line l)).artinGaloisDef_116
      ((C.matrixDef_10 (t.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.polynomialRingsDef_1234 l c : ℕ))).coeff (t.index l) * sc (s.coreArithmeticDef_560 a) := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.deriv_supp_norm_eq_zero_lem l a c : ℕ) =
      sc (s.coreArithmeticDef_560 a) • ((C.matrixDef_10 (t.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.polynomialRingsDef_1234 l c : ℕ)) := by
    simp_rw [t.prop_fld_1144, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.matrixDef_10 (t.line l)).LinearRecurrenceNs ((C.matrixDef_10 (t.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.polynomialRingsDef_1234 l c : ℕ)) :=
    ((C.witt_subspace_prop_lem_222 hf (t.line l) (s.coreArithmeticDef_560 a)).mul
      (Frame.sum_prod_prop_lem_2 (fun c => (C.witt_subspace_prop_lem_222 hf (t.line l) c).smul (sc c)) _)).1
  show ((C.matrixDef_10 (t.line l)).artinGaloisDef_116 (∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.deriv_supp_norm_eq_zero_lem l a c : ℕ))).coeff
    (t.index l) = _
  rw [mvpoly_poly_tot_deg_le_lem_206, Frame.artin_galois_eq_lem_860 hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem artin_galois_exists_of_matrix_coeff_lem (hf : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1) (t : ArtinGaloisNs1850 s) {sc : CoreArithmeticStruct444 s.σ.g → X.F}
    (mvpoly_poly_supp_mem_lem_114 : ∀ a, sc (s.coreArithmeticDef_560 a) ≠ 0) {M : Matrix (Fin (coreArithmeticDef_1262 s.σ.g 4)) (Fin (coreArithmeticDef_1262 s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.matrixDef_10 (t.line l)).artinGaloisDef_116
      ((C.matrixDef_10 (t.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.polynomialRingsDef_1234 l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.primeSpectrumMatrixCoeffDef f t sc = 1 ∧ ∀ a j, sc (s.coreArithmeticDef_560 a) * N a j = M a j := by
  have h_step_hyp_57022 : C.primeSpectrumMatrixCoeffDef f t sc = (Matrix.of fun l a => ((C.matrixDef_10 (t.line l)).artinGaloisDef_116
      ((C.matrixDef_10 (t.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.polynomialRingsDef_1234 l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (coreArithmeticDef_1262 s.σ.g 4)) (Fin (coreArithmeticDef_1262 s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.coreArithmeticDef_560 a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.coeff_prod_eq_lem_10 hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.coreArithmeticDef_560 a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [h_step_hyp_57022, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (mvpoly_poly_supp_mem_lem_114 a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (mvpoly_poly_supp_mem_lem_114 a), one_mul]

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
