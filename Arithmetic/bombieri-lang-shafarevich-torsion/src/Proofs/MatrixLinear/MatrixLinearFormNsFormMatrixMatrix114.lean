import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearFormNs
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def matrixMatrixDef_114 (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem matrix_eq_lem_2492 (E x y z : Matrix ι ι R) (n : ℕ) : matrixMatrixDef_114 E (x + n • y) z = matrixMatrixDef_114 E x z + n * matrixMatrixDef_114 E y z := by
  simp only [matrixMatrixDef_114, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem matrix_eq_lem_2246 (E x y z : Matrix ι ι R) (n : ℕ) : matrixMatrixDef_114 E z (x + n • y) = matrixMatrixDef_114 E z x + n * matrixMatrixDef_114 E z y := by
  simp only [matrixMatrixDef_114, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem matrix_eq_lem_1348 (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (IsAbsPropPred2 R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem matrix_linear_eq_of_matrix_lem_886 (E a b : Matrix ι ι ℤ) : ((matrixMatrixDef_114 E a b : ℤ) : R) = matrixMatrixDef_114 (IsAbsPropPred2 R E) (IsAbsPropPred2 R a) (IsAbsPropPred2 R b) := by
  have e : IsAbsPropPred2 R E.adjugate = (IsAbsPropPred2 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (IsAbsPropPred2 R E).det := (Int.castRingHom R).map_det E
  rw [matrixMatrixDef_114, Int.cast_mul, d, matrix_eq_lem_1348, matrix_eq_lem_372, matrix_eq_lem_372, matrix_eq_lem_372, e]
  rfl
theorem matrix_linear_eq_of_matrix_lem_464 {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    matrixMatrixDef_114 E (ρ * a * ρ') (ρ * b * ρ') = matrixMatrixDef_114 E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have linear_recurrence_eq_lem_486 : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have linear_recurrence_eq_lem_500 : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) linear_recurrence_eq_lem_486
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have linear_recurrence_eq_lem_320 : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have linear_recurrence_eq_lem_844 : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [matrixMatrixDef_114, matrixMatrixDef_114, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844]
end form

open scoped MatrixOrder in
theorem matrix_linear_lt_of_matrix_lem_12 {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < matrixMatrixDef_114 E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [matrixMatrixDef_114, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem polynomial_rings_exists_lem {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {PolynomialRingsNs756 : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < matrixMatrixDef_114 E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, PolynomialRingsNs756 a (a + 4 • b)) (inv : ∀ a a' b b', PolynomialRingsNs756 a a' → PolynomialRingsNs756 b b' → matrixMatrixDef_114 E a' b' = matrixMatrixDef_114 E a b) : ∀ a ∈ S, PolynomialRingsNs756 a a := by
  have nn : ∀ a ∈ S, 0 ≤ matrixMatrixDef_114 E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, matrixMatrixDef_114]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, matrixMatrixDef_114 E a a < n → PolynomialRingsNs756 a a from fun a m => h ((matrixMatrixDef_114 E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, coreArithmeticDef_2492, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b coreArithmeticDef_2492 z
    have witt_subspace_eq_lem_336 := inv _ _ _ _ r r
    have core_arithmetic_exists_lem_182 := nn _ (S.add_mem m (S.nsmul_mem coreArithmeticDef_2492 2))
    rw [matrix_eq_lem_2492, matrix_eq_lem_2246, matrix_eq_lem_2246] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    have matrix_linear_ne_zero_lem_334 := inv _ _ _ _ r (ih b coreArithmeticDef_2492 (by push_cast at *; omega))
    rw [matrix_eq_lem_2492] at matrix_linear_ne_zero_lem_334
    push_cast at matrix_linear_ne_zero_lem_334
    omega

def matrix_linear_le_lem_1950 : CoreArithmeticNs2548 →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp CoreArithmeticNs2548.subtype
theorem matrix_inj_zmod_eq_lem (a : Matrix ι ι ℤ) : matrix_linear_le_lem_1950.mapMatrix (IsAbsPropPred2 CoreArithmeticNs2548 a) = IsAbsPropPred2 (ZMod 4) a := by ext; simp
theorem inj (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) : Function.Injective (Int.cast : ℤ → CoreArithmeticNs2548) :=
  (injective_iff_map_eq_zero (Int.castRingHom CoreArithmeticNs2548)).2 fun b h => zero_dvd_iff.1 (core_arithmetic_eq_lem_5790.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : WittSubspaceNs1120 Γ ι}
theorem prod_eq_lem_6 (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem log_sum_prod_exists_lem (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem val_exists_lem_92 (matrix_linear_prop_lem_2132 : ArtinGaloisNs1668 L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, IsAbsPropPred2 CoreArithmeticNs2548 a' = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := matrix_linear_prop_lem_2132 s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, prod_eq_lem_6, Matrix.mul_one]⟩

theorem triv (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) (matrix_linear_eq_lem_9348 : AbelianHeightsNs446) {χ : Γ → CoreArithmeticNs2548} (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 χ L) (matrix_linear_prop_lem_2132 : ArtinGaloisNs1668 L L) {s : Γ} (hs : matrix_linear_le_lem_1950.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, IsAbsPropPred2 CoreArithmeticNs2548 a = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274
  have hs' : matrix_linear_le_lem_1950.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (matrix_linear_le_lem_1950.mapMatrix _), ← hs, ← map_mul, prod_eq_lem_6, map_one, hs]
  refine polynomial_rings_exists_lem (E := E) (PolynomialRingsNs756 := fun a a' => IsAbsPropPred2 CoreArithmeticNs2548 a' = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj core_arithmetic_eq_lem_5790 ?_
  · have := matrix_linear_lt_of_matrix_lem_12 pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← matrix_linear_eq_of_matrix_lem_886] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := val_exists_lem_92 matrix_linear_prop_lem_2132 s a m
    have f := congrArg matrix_linear_le_lem_1950.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, matrix_inj_zmod_eq_lem, matrix_inj_zmod_eq_lem] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (matrix_linear_eq_lem_9348 Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [matrix_linear_eq_of_matrix_lem_886, matrix_linear_eq_of_matrix_lem_886, p, q, matrix_linear_eq_of_matrix_lem_464 (log_sum_prod_exists_lem s) (prod_eq_lem_6 s) (hE s)]
end TorsionPoints.P.MatrixLinearFormNs

open Matrix TorsionPoints.P.MatrixLinearFormNs in
theorem TorsionPoints.P.card_le_lem_14 (core_arithmetic_eq_lem_5790 : TorsionPoints.IsPolynomialRingsExistsPred32) (matrix_linear_eq_lem_9348 : TorsionPoints.AbelianHeightsNs446) (h_step_hyp_6186 : TorsionPoints.IsMatrixLinearEqZeroPred12) : TorsionPoints.SurjCardStruct := by
  intro Γ ι _ _ _ L χ N Δ matrix_linear_eq_of_mvpoly_poly_lem_274 matrix_linear_prop_lem_2132 ⟨MatrixLinearNs996, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((matrix_linear_le_lem_1950.mapMatrix : Matrix ι ι CoreArithmeticNs2548 →+* _) : Matrix ι ι CoreArithmeticNs2548 →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ (s : Γ)⁻¹ = L.ρ t * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv core_arithmetic_eq_lem_5790 matrix_linear_eq_lem_9348 matrix_linear_eq_of_mvpoly_poly_lem_274 matrix_linear_prop_lem_2132 (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos MatrixLinearNs996, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c polynomial_rings_eq_of_matrix_lem_166 hc using fun g => val_exists_lem_92 matrix_linear_prop_lem_2132 (rep g) y my
  have IsSchemesCurvesNeZeroPred10 : IsAbsPropPred2 CoreArithmeticNs2548 (∑ g, c g) = ∑ g, L.ρ (rep g) * IsAbsPropPred2 CoreArithmeticNs2548 y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show IsAbsPropPred2 CoreArithmeticNs2548 (∑ g, c g) = ∑ g, IsAbsPropPred2 CoreArithmeticNs2548 (c g) from map_sum (Int.castRingHom CoreArithmeticNs2548).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => polynomial_rings_eq_of_matrix_lem_166 g).1, fun t mt => ?_⟩, fun z witt_subspace_eq_lem_2366 => ?_⟩
  · rw [IsSchemesCurvesNeZeroPred10, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, log_sum_prod_exists_lem, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj core_arithmetic_eq_lem_5790 (by
    rw [matrix_eq_lem_1348, matrix_eq_lem_1348, matrix_eq_lem_372, matrix_eq_lem_372, hc, Matrix.mul_assoc, ← witt_subspace_eq_lem_2366.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, log_sum_prod_exists_lem, Matrix.one_mul])
  have h := hy z ⟨witt_subspace_eq_lem_2366.1, fun s m => witt_subspace_eq_lem_2366.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]
