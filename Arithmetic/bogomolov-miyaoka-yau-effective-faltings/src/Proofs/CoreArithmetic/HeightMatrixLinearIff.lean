import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86
open scoped NNReal Classical

namespace CoreArithmeticNs778

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem matrix_linear_iff_lem_1026 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (n : ℤ) (D : SchemesCurvesNs8 Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : Place Ω F, P.suppSumProdDef (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.val_fld_2362 Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [MatrixLinearNs232 Ω F] in
theorem core_arithmetic_iff_lem_1052 {P : Place Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.suppSumProdDef a q ↔ P.suppSumProdDef a' q := by
  rw [h]

theorem core_arithmetic_iff_lem_252 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F) (n : ℤ)
    (E : SchemesCurvesNs8 Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x (E x) q = 0 := by
  have hz := x.matrix_linear_exists_lem_1188 hC.val_fld_3306
  obtain ⟨-, -, -, -, h5, -, -, -, h_eq_hyp_32, -⟩ := h_eq_hyp_8192 Ω F X x x.polynomial_rings_exists_lem_18 hz
  have hx : x.suppSumProdDef (-(n * X.K x) - (-(E + Finsupp.single x 1) : SchemesCurvesNs8 Ω F) x) q ↔
      x.suppSumProdDef (E x) (q / X.D x.polynomial_rings_exists_lem_18 ^ n) ∧ coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x (E x) q = 0 := by
    rw [core_arithmetic_iff_lem_1052 (a' := (E x + 1) - n * X.K x) (by simp; ring), h_eq_hyp_32, h5, h5]
    unfold coeff_eq_lem_6
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [matrix_linear_iff_lem_1026 hC, matrix_linear_iff_lem_1026 hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [core_arithmetic_iff_lem_1052 (a' := E P - n * X.K P) (by simp; ring), h_eq_hyp_32]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [core_arithmetic_iff_lem_1052 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [core_arithmetic_iff_lem_1052 (a' := E P - n * X.K P) (by simp; ring), h_eq_hyp_32] at this
    · have := h P
      rwa [core_arithmetic_iff_lem_1052 (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem core_arithmetic_le_lem_5626 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (n : ℤ) {E : SchemesCurvesNs8 Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [matrix_linear_iff_lem_1026 hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.sum_mem_lem_1812 (by simp at h1 ⊢; omega) (hq P)

theorem core_arithmetic_eq_lem_3018 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x i q := by
  obtain ⟨h1, h2, -⟩ := h_eq_hyp_8192 Ω F X x x.polynomial_rings_exists_lem_18 (x.matrix_linear_exists_lem_1188 hC.val_fld_3306)
  refine ⟨{ toFun := fun q => coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [coeff_eq_lem_6, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [coeff_eq_lem_6, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem core_arithmetic_exists_lem_1164 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F) (n : ℤ)
    (E : SchemesCurvesNs8 Ω F) (IsPolyCoeffNatDegLePred6 : 2 * (genus Ω F : ℤ) ≤ (n • X.K + -E).deg_ne_lem) :
    ∃ u ∈ X.R n (-E), coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x (E x) u ≠ 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hnb := hC.val_fld_6142 Ω F (n • X.K + -E) x IsPolyCoeffNatDegLePred6
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((core_arithmetic_iff_lem_252 hC h_eq_hyp_8192 X x n E q).mp hq).1
    · intro q hq
      exact (core_arithmetic_iff_lem_252 hC h_eq_hyp_8192 X x n E q).mpr ⟨hq, coeff_ne_zero_of_val_lem q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem core_arithmetic_mem_lem_1196 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F) {m : ℤ}
    {E : SchemesCurvesNs8 Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      coeff_eq_lem_6 X (m + 3) x.polynomial_rings_exists_lem_18 x (E x) (u * s) = coeff_eq_lem_6 X m x.polynomial_rings_exists_lem_18 x (E x) u * coeff_eq_lem_6 X 3 x.polynomial_rings_exists_lem_18 x 0 s := by
  have hz := x.matrix_linear_exists_lem_1188 hC.val_fld_3306
  obtain ⟨-, -, -, -, -, -, -, h_dvd_hyp_98, h_eq_hyp_32, -⟩ := h_eq_hyp_8192 Ω F X x x.polynomial_rings_exists_lem_18 hz
  have hD := X.matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 x hz
  rw [matrix_linear_iff_lem_1026 hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [matrix_linear_iff_lem_1026 hC]
    intro P
    have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (hu P) (hs P)
    exact (core_arithmetic_iff_lem_1052 (by simp; ring)).mp this
  · have hu' : x.suppSumProdDef (E x) (u / X.D x.polynomial_rings_exists_lem_18 ^ m) :=
      (h_eq_hyp_32 m (E x) u).mp ((core_arithmetic_iff_lem_1052 (by simp; ring)).mp (hu x))
    have hs' : x.suppSumProdDef 0 (s / X.D x.polynomial_rings_exists_lem_18 ^ (3 : ℤ)) :=
      (h_eq_hyp_32 3 0 s).mp ((core_arithmetic_iff_lem_1052 (by simp)).mp (hs x))
    have := h_dvd_hyp_98 (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem coeff_eq_zero_lem_296 (hC : LinearRecurrenceNs64) (h_eq_hyp_8192 : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : SchemesCurvesNs8 Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      coeff_eq_lem_6 X (m + 3 * j) x.polynomial_rings_exists_lem_18 x (E x) (u * s ^ j) = coeff_eq_lem_6 X m x.polynomial_rings_exists_lem_18 x (E x) u * coeff_eq_lem_6 X 3 x.polynomial_rings_exists_lem_18 x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_mem_lem_1196 hC h_eq_hyp_8192 X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨linear_recurrence_eq_lem_486, by rw [linear_recurrence_eq_lem_500, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (core_arithmetic_le_lem_5626 hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end CoreArithmeticNs778

end Arithmetic2.CoreArithmeticNs3662.Height
