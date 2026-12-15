import Proofs.MatrixLinear.AbelianHeightsNs112MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.MatrixLinear.PolynomialRingsNs106MatrixLinearEqPart18
import Proofs.MatrixLinear.PolynomialRingsNs106MatrixLinearEqPart6
import Proofs.CoreArithmetic.PolynomialRingsNs106ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.AbelianHeightsNs112

open Module CoreArithmeticNs3662

namespace WittSubspaceWeightsNs

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def WittSubspaceNs64 (V : Submodule k F) (D : SchemesCurvesNs8 k F) : Prop :=
  V ≤ matrixDef_200 k D ∧ ∀ P : Place k F, ∃ s ∈ V, s ≠ 0 ∧ P.nat_deg_exists_lem s + D P = 0

theorem matrix_linear_le_lem_974 (A : SchemesCurvesNs8 k F) (P : Place k F) : A - Finsupp.single P 1 ≤ A :=
  sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)

variable [MatrixLinearNs232 k F]

theorem matrix_linear_le_lem_1494 (A : SchemesCurvesNs8 k F) (P : Place k F) : SchemesCurvesNs8.deg_ne_lem (A - Finsupp.single P 1) = A.deg_ne_lem - 1 := by
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258]
  congr 1
  exact Finsupp.sum_single_index rfl

theorem sum_le_lem_1482 {A B : SchemesCurvesNs8 k F} (h : A ≤ B) : A.deg_ne_lem ≤ B.deg_ne_lem := by
  have : 0 ≤ SchemesCurvesNs8.deg_ne_lem (B - A) := Finset.sum_nonneg fun P _ => Finsupp.le_def.mp (sub_nonneg.mpr h) P
  rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258] at this
  omega

variable (cl : LinearRecurrenceNs64)
include cl

theorem witt_subspace_le_lem_98 {A : SchemesCurvesNs8 k F} (h : matrixDef_200 k A ≠ ⊥) : 0 ≤ A.deg_ne_lem :=
  not_lt.mp fun h' => h (cl.val_fld_1184 k F A h')

theorem matrix_linear_iff_lem_1098 {A : SchemesCurvesNs8 k F} {P : Place k F} {s : F} (h : s ∈ matrixDef_200 k A) :
    s ∉ matrixDef_200 k (A - Finsupp.single P 1) ↔ s ≠ 0 ∧ P.nat_deg_exists_lem s + A P = 0 := by
  classical
  rw [cl.val_fld_2362] at h ⊢
  constructor
  · intro hn
    obtain ⟨Q, hQ⟩ := not_forall.mp hn
    have s0 : s ≠ 0 := fun e => hQ (.inl e)
    have h1 := (Q.matrix_linear_iff_lem_570 s0).mp (h Q)
    rw [Q.matrix_linear_iff_lem_570 s0, Finsupp.sub_apply, Finsupp.single_apply] at hQ
    split_ifs at hQ with e
    · subst e
      exact ⟨s0, by omega⟩
    · omega
  · rintro ⟨s0, e⟩ hn
    have := (P.matrix_linear_iff_lem_570 s0).mp (hn P)
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega

theorem matrix_linear_exists_of_submodule_lem_24 {V : Submodule k F} (hV : V ≠ ⊥) {A : SchemesCurvesNs8 k F} (h : V ≤ matrixDef_200 k A) : ∃ D ≤ A, WittSubspaceNs64 V D := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.deg_ne_lem < n := ⟨A.deg_ne_lem.toNat + 1, by omega⟩
  induction n generalizing A with
  | zero => exact absurd (witt_subspace_le_lem_98 cl (ne_bot_of_le_ne_bot hV h)) (by omega)
  | succ n ih =>
    by_cases hP : ∃ P, V ≤ matrixDef_200 k (A - Finsupp.single P 1)
    · obtain ⟨P, hP⟩ := hP
      obtain ⟨D, h1, h2⟩ := ih hP (by rw [matrix_linear_le_lem_1494]; omega)
      exact ⟨D, h1.trans (matrix_linear_le_lem_974 A P), h2⟩
    · refine ⟨A, le_rfl, h, fun P => ?_⟩
      obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp (not_exists.mp hP P)
      exact ⟨s, s1, (matrix_linear_iff_lem_1098 cl (h s1)).mp s2⟩

theorem finrank_le_lem_4 {A B : SchemesCurvesNs8 k F} (h : A ≤ B) : finrank k (matrixDef_200 k A) ≤ finrank k (matrixDef_200 k B) :=
  have := cl.val_fld_3990 k F B
  Submodule.finrank_mono (artin_galois_le_lem_3462 cl.val_fld_2362 h)

theorem finrank_iff_lem_2 {A : SchemesCurvesNs8 k F} : matrixDef_200 k A ≠ ⊥ ↔ 0 < finrank k (matrixDef_200 k A) := by
  have := cl.val_fld_3990 k F A
  rw [Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem finrank_iff_lem_4 {A : SchemesCurvesNs8 k F} {P : Place k F} : finrank k (matrixDef_200 k (A - Finsupp.single P 1)) < finrank k (matrixDef_200 k A) ↔
    ∃ s ∈ matrixDef_200 k A, s ≠ 0 ∧ P.nat_deg_exists_lem s + A P = 0 := by
  have := cl.val_fld_3990 k F A
  have := cl.val_fld_3990 k F (A - Finsupp.single P 1)
  constructor
  · intro h
    obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.mp fun h' => h.not_ge (Submodule.finrank_mono h')
    exact ⟨s, s1, (matrix_linear_iff_lem_1098 cl s1).mp s2⟩
  · rintro ⟨s, s1, s2⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (artin_galois_le_lem_3462 cl.val_fld_2362 (matrix_linear_le_lem_974 A P)) fun e => (matrix_linear_iff_lem_1098 cl s1).mpr s2 (e ▸ s1))

variable (X : Frame k F)
include X

theorem matrix_linear_mem_lem_20 {A B : SchemesCurvesNs8 k F} {s t : F} (hs : s ∈ matrixDef_200 k A) (ht : t ∈ matrixDef_200 k B) : s * t ∈ matrixDef_200 k (A + B) :=
  ((PolynomialRingsNs106.matrix_linear_eq_lem_4572 cl k F X).2 A).2.1 B s hs t ht

theorem finrank_le_lem_324 (A : SchemesCurvesNs8 k F) (P : Place k F) :
    finrank k (matrixDef_200 k A) ≤ finrank k (matrixDef_200 k (A - Finsupp.single P 1)) + 1 := by
  have h1 := cl.val_fld_1850 k F X A
  have h2 := cl.val_fld_1850 k F X (A - Finsupp.single P 1)
  have h3 := finrank_le_lem_4 cl (sub_le_sub_left (matrix_linear_le_lem_974 A P) X.K)
  rw [matrix_linear_le_lem_1494] at h2
  omega

theorem finrank_le_lem_210 {A B : SchemesCurvesNs8 k F} (hA : 0 < finrank k (matrixDef_200 k A)) (hB : 0 < finrank k (matrixDef_200 k B)) :
    finrank k (matrixDef_200 k A) + finrank k (matrixDef_200 k B) ≤ finrank k (matrixDef_200 k (A + B)) + 1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A.deg_ne_lem + B.deg_ne_lem < n := ⟨(A.deg_ne_lem + B.deg_ne_lem).toNat + 1, by omega⟩
  have := cl.val_fld_5518 k F
  obtain ⟨P⟩ : Nonempty (Place k F) := inferInstance
  induction n generalizing A B with
  | zero =>
    have := witt_subspace_le_lem_98 cl ((finrank_iff_lem_2 cl).mpr hA)
    have := witt_subspace_le_lem_98 cl ((finrank_iff_lem_2 cl).mpr hB)
    omega
  | succ n ih =>
    have a1 := fun h => ih (A := A - Finsupp.single P 1) h hB (by rw [matrix_linear_le_lem_1494]; omega)
    have mvpoly_poly_eq_lem_1986 := fun h => ih (B := B - Finsupp.single P 1) hA h (by rw [matrix_linear_le_lem_1494]; omega)
    rw [sub_add_eq_add_sub] at a1
    rw [← add_sub_assoc] at mvpoly_poly_eq_lem_1986
    have a2 := finrank_le_lem_324 cl X A P
    have polynomial_rings_eq_lem_4406 := finrank_le_lem_324 cl X B P
    have c1 := finrank_le_lem_4 cl (matrix_linear_le_lem_974 (A + B) P)
    by_cases a3 : finrank k (matrixDef_200 k (A - Finsupp.single P 1)) < finrank k (matrixDef_200 k A)
    · by_cases polynomial_rings_eq_lem_3516 : finrank k (matrixDef_200 k (B - Finsupp.single P 1)) < finrank k (matrixDef_200 k B)
      · obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := (finrank_iff_lem_4 cl).mp a3
        obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := (finrank_iff_lem_4 cl).mp polynomial_rings_eq_lem_3516
        have c2 := (finrank_iff_lem_4 cl (A := A + B) (P := P)).mpr ⟨s * t, matrix_linear_mem_lem_20 cl X s1 t1, mul_ne_zero s2 t2, by
          rw [cl.val_eq_lem_308 k F P s t s2 t2, Finsupp.add_apply]; omega⟩
        omega
      · omega
    · omega

omit X in
theorem matrix_zmod_mem_lem {A : SchemesCurvesNs8 k F} (h : 0 ≤ A) : 0 < finrank k (matrixDef_200 k A) :=
  (finrank_iff_lem_2 cl).mp ((Submodule.ne_bot_iff _).mpr
    ⟨_, artin_galois_le_lem_3462 cl.val_fld_2362 h (matrix_linear_mem_lem_2804 cl.val_fld_2362 cl.val_fld_270 1), by simp⟩)

theorem finrank_eq_lem_344 : finrank k (matrixDef_200 k X.K) = genus k F := by
  have h1 := cl.val_fld_1850 k F X X.K
  have h2 := cl.val_fld_3262 k F 0 le_rfl
  have h3 := matrix_zmod_mem_lem cl (A := (0 : SchemesCurvesNs8 k F)) le_rfl
  have h4 := cl.val_fld_2456 k F X
  rw [sub_self] at h1
  change _ ≤ (0 : ℤ) + 1 at h2
  omega

theorem finrank_le_of_submodule_lem_12 {V : Submodule k F} (hV : V ≠ ⊥) {D : SchemesCurvesNs8 k F} (h : V ≤ matrixDef_200 k D) (hD : D ≤ X.K) :
    2 * (finrank k V : ℤ) - 2 ≤ D.deg_ne_lem := by
  have := cl.val_fld_3990 k F D
  have h0 := Submodule.finrank_mono h
  have h1 := finrank_le_lem_210 cl X ((finrank_iff_lem_2 cl).mp (ne_bot_of_le_ne_bot hV h)) (matrix_zmod_mem_lem cl (sub_nonneg.mpr hD))
  have h2 := cl.val_fld_1850 k F X D
  rw [add_sub_cancel, finrank_eq_lem_344 cl X] at h1
  omega

theorem WittSubspaceNs64.mul {V : Submodule k F} {D B : SchemesCurvesNs8 k F} (h : WittSubspaceNs64 V D)
    (hB : 2 * (genus k F : ℤ) - 2 < B.deg_ne_lem - D.deg_ne_lem) : V * matrixDef_200 k B = matrixDef_200 k (D + B) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hs _ ht => matrix_linear_mem_lem_20 cl X (h.1 hs) ht)
    (PolynomialRingsNs106.matrix_linear_eq_lem_5966 cl (PolynomialRingsNs106.matrix_linear_eq_lem_4572 cl) k F X D B V h.1 h.2 (by rwa [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258]))

theorem sum_mem_lem_884 {a a' : F} (h : a ∈ X.R 7 0) (h' : a' ∈ X.R 7 0) : a * X.D a' - a' * X.D a ∈ X.R 15 0 := by
  unfold Frame.R at *
  rw [cl.val_fld_2362] at h h' ⊢
  intro P
  obtain ⟨z, hz⟩ := cl.val_fld_3306 k F P
  obtain ⟨z0, matrix_linear_mem_lem_1776⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P hz
  have e : ∀ g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) - a' * g ^ 7 * (g * X.D (a * g ^ 7)) := fun g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  have r : ∀ c : F, P.suppSumProdDef (-((7 : ℤ) • X.K + 0) P) c → P.suppSumProdDef 0 (c * (X.D z)⁻¹ ^ 7) := fun c hc => by
    refine P.sum_mem_lem_1812 ?_ (P.matrix_linear_le_lem_176 cl.val_eq_lem_308 hc (.inr le_rfl))
    rw [P.artin_galois_eq_lem_18 cl.val_eq_lem_308 (inv_ne_zero z0), P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 z0]
    simp [matrix_linear_mem_lem_1776]
  have d : ∀ c : F, P.suppSumProdDef 0 c → P.suppSumProdDef 0 ((X.D z)⁻¹ * X.D c) := fun c hc => by
    simpa using ((PolynomialRingsNs106.core_arithmetic_ne_zero_lem_644 cl k F X P z hz).2 c hc).1 1
  have w := P.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 (P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (r a (h P)) (d _ (r a' (h' P))))
    (P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (r a' (h' P)) (d _ (r a (h P))))
  rw [← e] at w
  have w' := P.matrix_linear_le_lem_176 cl.val_eq_lem_308 w (b := X.D z ^ 15) (.inr le_rfl)
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ z0, one_pow, mul_one, P.artin_galois_eq_lem_18 cl.val_eq_lem_308 z0] at w'
  refine P.sum_mem_lem_1812 ?_ w'
  simp [matrix_linear_mem_lem_1776]

theorem abs_exists_lem_228 (hg : 2 ≤ genus k F) :
    WittSubspaceNs64 (.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, φ = a * X.D a' - a' * X.D a}) ((15 : ℤ) • X.K + 0) := by
  refine ⟨Submodule.span_le.mpr ?_, fun P => ?_⟩
  · rintro _ ⟨a, h, a', h', rfl⟩
    exact sum_mem_lem_884 cl X h h'
  have h_eq_hyp_9174 : SchemesCurvesNs8.deg_ne_lem ((7 : ℤ) • X.K + 0) = 7 * (2 * genus k F - 2) := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_2456]
  obtain ⟨a, h, a0, a1⟩ := ((PolynomialRingsNs106.matrix_linear_eq_lem_4572 cl k F X).2 ((7 : ℤ) • X.K + 0)).2.2.2.2.1 (by omega) P
  obtain ⟨a', h', matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := ((PolynomialRingsNs106.matrix_linear_eq_lem_4572 cl k F X).2 ((7 : ℤ) • X.K + 0 - Finsupp.single P 1)).2.2.2.2.1
    (by rw [matrix_linear_le_lem_1494]; omega) P
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at mvpoly_poly_eq_lem_1986
  obtain ⟨z0, matrix_linear_mem_lem_1776⟩ := X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P (z := a' / a)
    (by rw [P.sum_prod_ne_zero_lem_10 cl.val_eq_lem_308 matrix_linear_eq_lem_4104 a0]; omega)
  have e : a * X.D a' - a' * X.D a = a ^ 2 * X.D (a' / a) := by
    rw [X.D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨_, Submodule.subset_span ⟨a, h, a', artin_galois_le_lem_3462 cl.val_fld_2362 (matrix_linear_le_lem_974 _ P) h', rfl⟩, ?_⟩
  rw [e, cl.val_eq_lem_308 k F P _ _ (pow_ne_zero 2 a0) z0, P.artin_galois_eq_lem_18 cl.val_eq_lem_308 a0]
  refine ⟨mul_ne_zero (pow_ne_zero 2 a0) z0, ?_⟩
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at a1 ⊢
  omega

end WittSubspaceWeightsNs

theorem matrix_linear_eq_lem_8932 (cl : LinearRecurrenceNs64) : MatrixLinearNs758 := by
  intro k K _ _ _ _ X hg
  have h := (WittSubspaceWeightsNs.abs_exists_lem_228 cl X hg).mul cl X (B := (17 : ℤ) • X.K + 0) (by
    simp only [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_2456 k K X]
    omega)
  have e : (32 : ℤ) • X.K + 0 = (15 : ℤ) • X.K + 0 + ((17 : ℤ) • X.K + 0) := by module
  unfold Frame.R at *
  rw [e, ← h, ← Submodule.span_eq (matrixDef_200 k ((17 : ℤ) • X.K + 0)), Submodule.span_mul_span, Submodule.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, h1, a', h2, rfl⟩, c, h3, rfl⟩
  exact ⟨a, h1, a', h2, c, h3, rfl⟩

end Arithmetic2.Parshin.AbelianHeightsNs112
