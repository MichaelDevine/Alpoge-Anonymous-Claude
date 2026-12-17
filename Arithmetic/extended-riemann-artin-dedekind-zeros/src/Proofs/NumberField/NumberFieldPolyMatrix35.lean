module
public import Proofs.Polynomial.PolyMatrixDet40
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10033 AuxNs6798

variable {O : Type} [CommRing O] {k : ℕ}

def matrixDef_292 (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (AuxNs5479 R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * matrixDef_277 (aux_sym_9587 i.1).adjugate e) i.2 j

theorem lt_of_matrix_lem_13 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem eq_of_ring_hom_lem_279 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem eq_of_matrix_ring_hom_lem_23 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← eq_of_ring_hom_lem_279 φ, ← Matrix.map_mul]
  rfl

theorem norm_coeff_le_of_poly_lem_8 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem norm_coeff_le_of_poly_lem_2 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact norm_coeff_le_of_poly_lem_8 ih ha hb m

theorem norm_le_of_matrix_complex_lem_8 {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖matrixDef_277 g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := norm_coeff_le_of_poly_lem_2 (norm_coeff_le_of_poly_lem_2 h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem matrix_eq_of_det_ring_hom_lem {K : Type} [Field K] (φ : O →+* K) (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (aux_sym_9587 v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (matrixDef_292 aux_sym_9587 R e).map φ = Matrix.of fun i j => matrixDef_76 ((aux_sym_9587 i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((aux_sym_9587 i.1).map φ).det = 1 := by
    rw [show ((aux_sym_9587 i.1).map φ).det = φ (aux_sym_9587 i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (aux_sym_9587 i.1).adjugate.map φ = ((aux_sym_9587 i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : matrixDef_277 ((aux_sym_9587 i.1).map φ).adjugate e = (matrixDef_277 ((aux_sym_9587 i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← eq_of_matrix_lem_552, Matrix.mul_adjugate, hK, one_smul, matrix_eq_lem_212]
  simp only [Matrix.map_apply, Matrix.of_apply, matrixDef_292, matrixDef_76]
  rw [eq_of_matrix_ring_hom_lem_23, eq_of_matrix_ring_hom_lem_38, hadj, hinv]

theorem eq_of_matrix_det_lem_82 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (φ : O →+* K) (D : AuxStruct29 M k)
    (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (aux_sym_9587 v).map φ) (one : ∀ v, (aux_sym_9587 v).det = 1)
    (e : ℕ) : D.aux_decl_973 e = (lam D.z D.R).aux_sym_254 ((matrixDef_292 aux_sym_9587 D.R e).map φ) := by
  have aux_sym_10077 : (matrixDef_292 aux_sym_9587 D.R e).map φ = Matrix.of fun i j => matrixDef_76 (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [matrix_eq_of_det_ring_hom_lem φ aux_sym_9587 one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [aux_sym_10077, D.i_inf_eq_lem_3]
  simp only [aux_sym_640, lam, aux_sym_3244, aux_sym_3844.i_inf_eq_lem, AuxStruct26.Sub.aux_eq_lem_255]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (AuxStruct26.Sub.aux_eq_lem_255 _ _ _).trans ((congrArg (fun t => AuxStruct26.Sub.aux_sym_254 t _) ?_).trans
    (AuxStruct26.Sub.aux_eq_lem_255 _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : AuxNs5479 D.R) (fun b hb => by simp [hb])]
  simp

theorem norm_le_of_matrix_ring_hom_lem (σ : O →+* ℂ) (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (aux_sym_9587 v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : AuxNs5479 R) (j : Fin e) :
    ‖σ (matrixDef_292 aux_sym_9587 R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [matrixDef_292]
  rw [eq_of_matrix_ring_hom_lem_23, eq_of_matrix_ring_hom_lem_38, lt_of_matrix_lem_13]
  split_ifs with hi
  · refine norm_le_of_matrix_complex_lem_8 (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem number_field_le_of_matrix_lem {L : Type} [Field L] [NumberField L] (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : AuxNs5479 R)
    (j : Fin e) : NumberField.house ((matrixDef_292 aux_sym_9587 R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact norm_le_of_matrix_ring_hom_lem (τ.comp (algebraMap (𝓞 L) L)) aux_sym_9587
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end aux_sym_9833.Field
