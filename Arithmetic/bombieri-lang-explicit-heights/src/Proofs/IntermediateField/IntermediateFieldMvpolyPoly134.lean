import Proofs.Derivation.DerivationMvpolyRingHomEq13

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs483

open MvPolynomial V.aux_sym_956

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def intermediateFieldDef_3 (i : ℕ) : aux_decl_864 N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem complex_eq_lem_564 {i : ℕ} (h : i < N) : (intermediateFieldDef_3 N η i : ℂ) = η i := by simp [intermediateFieldDef_3, h]

theorem aux_eq_zero_lem_447 {i : ℕ} (h : N ≤ i) : intermediateFieldDef_3 N η i = 0 := by simp [intermediateFieldDef_3, not_lt.mpr h]

theorem complex_list_eq_lem : (fun i => (intermediateFieldDef_3 N η i : ℂ)) = aux_sym_357 (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [complex_eq_lem_564 N η h, list_lem_14 N η h]
  · rw [aux_eq_zero_lem_447 N η h, eq_zero_of_list_lem_11 _ _ (by simpa using h)]
    simp

theorem intermediate_field_eq_lem_32 : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => intermediateFieldDef_3 N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => intermediateFieldDef_3 N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (complex_eq_lem_564 N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, complex_eq_lem_564 N η hi⟩
  rw [this]
  rfl

def aux_sym_10772 (l : Fin T.length) : aux_decl_864 N η := intermediateFieldDef_3 N η (T.get l)

def aux_sym_10779 : ℕ → aux_decl_864 N η := aux_sym_357 T (intermediateFieldDef_3 N η)

theorem aux_eq_lem_8867 {l : ℕ} (h : l < T.length) : aux_sym_10779 N η T l = aux_sym_10772 N η T ⟨l, h⟩ := by
  simp [aux_sym_10779, aux_sym_10772, eq_of_list_lem_132 _ _ h]

theorem aux_eq_lem_1410 : (fun l : Fin T.length => aux_sym_10779 N η T l) = aux_sym_10772 N η T := funext fun l => aux_eq_lem_8867 N η T l.2

theorem complex_eq_lem_624 (hT : ∀ i ∈ T, i < N) (l : ℕ) : (aux_sym_10779 N η T l : ℂ) = aux_sym_357 T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [aux_sym_10779, eq_of_list_lem_132 _ _ h, eq_of_list_lem_132 _ _ h, complex_eq_lem_564 N η (hT _ (List.getElem_mem h))]
  · simp [aux_sym_10779, eq_zero_of_list_lem_11 _ _ h]

def aux_sym_9507 : Subalgebra ℚ (aux_decl_864 N η) := Algebra.adjoin ℚ (Set.range (aux_sym_10772 N η T))

theorem aux_mem_lem_734 (l : ℕ) : aux_sym_10779 N η T l ∈ aux_sym_9507 N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [aux_eq_lem_8867 N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [aux_sym_10779, eq_zero_of_list_lem_11 _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem aeval_eq_lem_42 (a : aux_decl_864 N η) (k : ℕ) : aeval (aux_decl_83 a (intermediateFieldDef_3 N η)) (sig T k) = aux_sym_10779 N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, aux_sym_10779, eq_of_list_lem_132 _ _ h]
  · simp [sig, not_lt.mpr h, aux_sym_10779, eq_zero_of_list_lem_11 _ _ h]

def AuxNs4323 (D : MvPolynomial ℕ ℤ) (y : aux_decl_864 N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (aux_decl_83 (aeval (aux_sym_10779 N η T) D)⁻¹ (intermediateFieldDef_3 N η)) P = y

def aux_sym_96 (y : aux_decl_864 N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (aux_sym_10779 N η T) D ≠ 0 ∧ AuxNs4323 N η T D y

variable {N η T}

theorem AuxNs4323.add {D : MvPolynomial ℕ ℤ} {y z : aux_decl_864 N η} :
    AuxNs4323 N η T D y → AuxNs4323 N η T D z → AuxNs4323 N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem AuxNs4323.mul {D : MvPolynomial ℕ ℤ} {y z : aux_decl_864 N η} :
    AuxNs4323 N η T D y → AuxNs4323 N η T D z → AuxNs4323 N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem AuxNs4323.aux_sym_191 {D : MvPolynomial ℕ ℤ} {y : aux_decl_864 N η} : AuxNs4323 N η T D y → AuxNs4323 N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem of_mvpoly_lem_449 (D : MvPolynomial ℕ ℤ) (z : ℤ) : AuxNs4323 N η T D z := ⟨C z, by simp⟩

theorem of_mvpoly_lem_285 (D : MvPolynomial ℕ ℤ) (i : ℕ) : AuxNs4323 N η T D (intermediateFieldDef_3 N η i) := ⟨X (i + 1), by simp⟩

theorem aeval_of_mvpoly_lem_32 (D : MvPolynomial ℕ ℤ) : AuxNs4323 N η T D (aeval (aux_sym_10779 N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem aeval_of_mvpoly_lem_30 (D E : MvPolynomial ℕ ℤ) : AuxNs4323 N η T D (aeval (aux_sym_10779 N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [aeval_eq_lem_42]⟩

theorem AuxNs4323.aux_lem_129 {D E : MvPolynomial ℕ ℤ} {y : aux_decl_864 N η} (h : AuxNs4323 N η T D y)
    (hE : aeval (aux_sym_10779 N η T) E ≠ 0) : AuxNs4323 N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (aux_decl_83 (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (aux_decl_83 (aeval (aux_sym_10779 N η T) (D * E))⁻¹ (intermediateFieldDef_3 N η))
      (aux_decl_83 (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = aux_decl_83 (aeval (aux_sym_10779 N η T) D)⁻¹ (intermediateFieldDef_3 N η) := by
    funext i
    cases i with
    | zero =>
      simp only [aux_eq_lem_49, map_mul, aeval_X, aeval_bind₁, aeval_eq_lem_42, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem aux_sym_96.add {y z : aux_decl_864 N η} : aux_sym_96 N η T y → aux_sym_96 N η T z → aux_sym_96 N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.aux_lem_129 hE).add (mul_comm E D ▸ hz.aux_lem_129 hD)⟩

theorem aux_sym_96.mul {y z : aux_decl_864 N η} : aux_sym_96 N η T y → aux_sym_96 N η T z → aux_sym_96 N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.aux_lem_129 hE).mul (mul_comm E D ▸ hz.aux_lem_129 hD)⟩

theorem aux_sym_96.aux_sym_191 {y : aux_decl_864 N η} : aux_sym_96 N η T y → aux_sym_96 N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.aux_sym_191⟩

theorem aux_lem_29317 (z : ℤ) : aux_sym_96 N η T z := ⟨1, by simp, of_mvpoly_lem_449 1 z⟩

theorem aux_sym_96.pow {y : aux_decl_864 N η} (hy : aux_sym_96 N η T y) (n : ℕ) : aux_sym_96 N η T (y ^ n) := by
  induction n with
  | zero => simpa using aux_lem_29317 (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem aux_lem_19404 {a : aux_decl_864 N η} (ha : a ∈ aux_sym_9507 N η T) : aux_sym_96 N η T a := by
  obtain ⟨R, d, hd, h⟩ := mvpoly_aeval_lt_lem (aux_sym_10772 N η T) ha
  have hR : aeval (aux_sym_10772 N η T) R = aeval (aux_sym_10779 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← aux_eq_lem_1410]
    rfl
  have hd' : (d : aux_decl_864 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (aux_sym_10779 N η T) (C (d : ℤ)) = (d : aux_decl_864 N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (aux_sym_10779 N η T) (C (d : ℤ)))⁻¹ * aeval (aux_sym_10779 N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (aeval_of_mvpoly_lem_32 _).mul (aeval_of_mvpoly_lem_30 _ _)

theorem aux_lem_1758 {a : aux_decl_864 N η} (ha : a ∈ aux_sym_9507 N η T) (h0 : a ≠ 0) : aux_sym_96 N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := mvpoly_aeval_lt_lem (aux_sym_10772 N η T) ha
  have hR : aeval (aux_sym_10772 N η T) R = aeval (aux_sym_10779 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← aux_eq_lem_1410]
    rfl
  have hd' : (d : aux_decl_864 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (aux_sym_10779 N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : aux_decl_864 N η) * (aeval (aux_sym_10779 N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (of_mvpoly_lem_449 _ _).mul (aeval_of_mvpoly_lem_32 _)

theorem alg_hom_eval_of_poly_lem {y : aux_decl_864 N η} (hy : aux_sym_96 N η T y) (r : Polynomial (aux_sym_9507 N η T)) :
    aux_sym_96 N η T (r.eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (aux_lem_19404 a.2).mul (hy.pow n)

theorem aux_sym_96.aux_decl_130 {y : aux_decl_864 N η} (hy : aux_sym_96 N η T y) (halg : IsAlgebraic (aux_sym_9507 N η T) y) : aux_sym_96 N η T y⁻¹ := by
  by_cases aux_sym_3129 : y = 0
  · simpa [aux_sym_3129] using aux_lem_29317 (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have aux_sym_2439 : ((q.coeff 0 : aux_sym_9507 N η T) : aux_decl_864 N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have h_step_31961 : q.eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ aux_sym_3129)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) y *
      ((q.coeff 0 : aux_sym_9507 N η T) : aux_decl_864 N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at h_step_31961
    change q.divX.eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) y * y + ((q.coeff 0 : aux_sym_9507 N η T) : aux_decl_864 N η) = 0
      at h_step_31961
    rw [eq_mul_inv_iff_mul_eq₀ aux_sym_2439, eq_neg_of_add_eq_zero_right h_step_31961, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ aux_sym_3129, one_mul]
  rw [key]
  exact (alg_hom_eval_of_poly_lem hy _).aux_sym_191.mul (aux_lem_1758 (q.coeff 0).2 aux_sym_2439)

end aux_sym_5167.AuxNs5782.AuxNs483
