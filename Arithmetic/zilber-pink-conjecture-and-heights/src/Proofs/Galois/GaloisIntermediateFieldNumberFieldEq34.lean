import Proofs.Galois.GaloisNumberFieldMatrix31
import Proofs.Matrix.MatrixComplexDerivEq5
import Proofs.Matrix.MatrixDetZmodEq4
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq7
import Proofs.Matrix.MatrixZmodComplexEq4
import Proofs.Submodule.SubmoduleZmodFinsetLe
import Proofs.Matrix.MatrixRingHomComplexEq6

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 aux_sym_7951 Std auxDef_13887 aux_sym_8482 IsRat aux_sym_3395 aux_sym_4062 aux_decl_845 aux_sym_270 aux_sym_27)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem norm_eq_lem_101 (t : ℝ) : ‖aux_sym_2859.aux_sym_2758 t‖ = 1 := by simp [aux_sym_2859.aux_sym_2758, norm_exp]
theorem aux_ne_zero_lem_412 (t : ℝ) : aux_sym_2859.aux_sym_2758 t ≠ 0 := exp_ne_zero _
theorem aux_eq_lem_14222 : aux_sym_2859.aux_sym_2758 0 = 1 := by simp [aux_sym_2859.aux_sym_2758]
theorem eq_of_complex_lem_1000 (y z : ι → ℝ) (f : (ι → ℝ) → ℂ) : aux_sym_1065 E y (aux_sym_1065 E z f) = aux_sym_2859.aux_sym_2758 (aux_sym_165 E z y / 2) • aux_sym_1065 E (y + z) f :=
  (aux_sym_2859.aux_lem_1878 ι E 0).1 y z f
omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_16499 (N : ℕ) (x y : ι → ℤ) : aux_sym_53 N (x + y) = aux_sym_53 N x + aux_sym_53 N y := funext fun i => by simp [aux_sym_53, add_div]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_14646 {N : ℕ} (h : 0 < N) (M : ℕ) (x : ι → ℤ) : aux_sym_53 (N * M) (N • x) = aux_sym_53 M x := funext fun i => by
  simp [aux_sym_53, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_lem_32901 (x : ι → ℤ) : aux_sym_53 1 x = aux_sym_529 x := funext fun i => by simp [aux_sym_53, aux_sym_529]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_6825 {N : ℕ} (h : 0 < N) (x : ι → ℤ) : aux_sym_53 N (N • x) = aux_sym_529 x := by rw [← aux_lem_32901, ← aux_eq_lem_14646 h 1, mul_one]
omit [DecidableEq ι] in
theorem aux_eq_lem_7668 {N : ℕ} {σ : ℂ → ℂ} {u w c} (H : matrixComplexDef_29 E θ N σ u w c) (a b : ι → ℤ) :
    σ (aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2)) = aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N (u *ᵥ a)) (aux_sym_53 N (u *ᵥ b)) / 2) := by
  simpa only [aux_sym_2832.aux_sym_2758, aux_sym_2859.aux_sym_2758, ofReal_div, ofReal_ofNat] using H.2 a b
omit [DecidableEq ι] in
theorem aux_eq_lem_401 (y : ι → ℝ) (s : ℂ) : aux_sym_1065 E y (s • θ) = s • aux_sym_1065 E y θ := funext fun p => mul_left_comm _ _ _
omit [DecidableEq ι] in
theorem aux_eq_lem_3940 (E : Matrix ι ι ℤ) (N : ℕ) (a b : ι → ℤ) :
    aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2) = exp (2 * Real.pi * I / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [aux_sym_165, aux_sym_53, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← exp_int_mul, this, aux_sym_2859.aux_sym_2758]
  congr 1
  push_cast
  ring

omit [DecidableEq ι] in
theorem aux_eq_lem_10951 {N : ℕ} (h : 0 < N) {a a' b b' : ι → ℤ} (ha : aux_sym_27 N a = aux_sym_27 N a') (hb : aux_sym_27 N b = aux_sym_27 N b') :
    aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2) = aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a') (aux_sym_53 N b') / 2) := by
  have z := isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
  rw [aux_eq_lem_3940, aux_eq_lem_3940, ← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _),
    z.zpow_eq_one_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have e : ∀ a : ι → ℤ, ∀ i, (a i : ZMod (2 * N ^ 2)) = aux_sym_27 N a i := fun _ _ => rfl
  simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, e, ha, hb]

theorem aux_lem_7705 (T : aux_sym_4578 E J θ) {N : ℕ} (h : 0 < N) (a l : ι → ℤ) :
    ∃ z : ℂ, z ^ (2 * N) = 1 ∧ aux_sym_1065 E (aux_sym_53 N a) θ = z • aux_sym_1065 E (aux_sym_53 N (a + N • l)) θ := by
  have p := aux_sym_2859.D.aux_eq_lem_15002 E one_pos h l a
  have e := eq_of_complex_lem_1000 (E := E) (aux_sym_53 N a) (aux_sym_529 l) θ
  rw [aux_eq_lem_16499, aux_eq_lem_6825 h]
  rw [one_mul, aux_lem_32901] at p
  obtain t | t := T.aux_sym_5201 l <;> rw [t] at e
  · exact ⟨_, p, e⟩
  · exact ⟨_, ((even_two_mul N).neg_pow _).trans p, by rw [neg_smul, ← e, ← neg_one_smul ℂ θ, aux_eq_lem_401]; simp⟩

theorem complex_eq_lem_469 (T : aux_sym_4578 E J θ) {N : ℕ} (h : 0 < N) (a : ι → ℤ) :
    ∃ (z : ℂ) (c : ι → Fin N), z ^ (2 * N) = 1 ∧ ∀ p, aux_sym_1065 E (aux_sym_53 N a) θ p = z * aux_decl_224 E θ N p c := by
  have : ∀ i, ∃ (c : Fin N) (m : ℤ), a i + N * m = (c : ℕ) := fun i => by
    have := Int.emod_nonneg (a i) (show (N : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (a i) (show (0 : ℤ) < N by omega)
    exact ⟨⟨(a i % N).toNat, by omega⟩, -(a i / N), by rw [Int.toNat_of_nonneg (by omega), Int.emod_def]; ring⟩
  choose c m hc using this
  obtain ⟨z, aux_sym_7014, e⟩ := aux_lem_7705 T h a m
  exact ⟨z, c, aux_sym_7014, fun p => by rw [e, aux_decl_224, ← funext hc]; rfl⟩

theorem aux_lem_20501 (T : aux_sym_4578 E J θ) {N : ℕ} (h : 0 < N) {a a' : ι → ℤ} (ha : aux_sym_27 N a = aux_sym_27 N a') :
    aux_sym_1065 E (aux_sym_53 N a) θ = aux_sym_1065 E (aux_sym_53 N a') θ := by
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun ha i)
  have e0 : aux_sym_1065 E (aux_sym_529 (N • m)) (aux_sym_1065 E (aux_sym_529 (N • m)) θ) = θ := by
    obtain t | t := T.aux_sym_5201 (N • m) <;> rw [t]
    exacts [t, by rw [← neg_one_smul ℂ θ, aux_eq_lem_401, t]; simp]
  have e1 : aux_sym_529 (N • m) = aux_sym_53 N (N • N • m) := by rw [← aux_lem_32901, ← aux_eq_lem_14646 h, mul_one]
  have r : ∀ b, aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_53 N (N • N • m + N • N • m)) (aux_sym_53 N b) / 2) = 1 := fun b => by
    rw [aux_eq_lem_10951 h (a' := 0) (funext fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨-m i, by simp; ring⟩) rfl,
      aux_eq_lem_3940, zero_dotProduct, zpow_zero]
  have s : aux_sym_165 E (aux_sym_529 (N • m)) (aux_sym_529 (N • m)) = 0 := by
    have : (E.map (Int.cast : ℤ → ℝ))ᵀ = -E.map Int.cast := by rw [← transpose_map, T.aux_sym_5331.aux_sym_3752, Matrix.map_neg _ Int.cast_neg]
    rw [← add_self_eq_zero]
    nth_rw 1 [aux_sym_165, dotProduct_mulVec, ← mulVec_transpose, this, neg_mulVec, dotProduct_comm, dotProduct_neg]
    exact neg_add_cancel _
  rw [eq_of_complex_lem_1000, s, zero_div, aux_eq_lem_14222, one_smul, e1, ← aux_eq_lem_16499] at e0
  conv_lhs => rw [← e0, eq_of_complex_lem_1000, r, one_smul, ← aux_eq_lem_16499]
  congr 2
  ext i
  have := hm i
  simp only [Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast at this
  linear_combination -this

theorem eq_of_complex_lem_729 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {z : ℂ} {n : ℕ} (h : n ≠ 0)
    (hz : z ^ n = 1) : ν z = 1 :=
  (pow_eq_one_iff_of_nonneg zero_le h).1 ((map_pow _ _ _).symm.trans ((congrArg _ hz).trans (map_one _)))

theorem aux_lem_17471 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ}
    (h : ∀ i, ∃ (z : ℂ) (n : ℕ) (j : κ'), n ≠ 0 ∧ z ^ n = 1 ∧ x i = z * y j) : Le 0 x y := fun Γ _ ν t _ => by
  rw [pow_zero, one_mul]
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨z, n, j, n0, aux_sym_7014, e⟩ := h i
  rw [e, map_mul, eq_of_complex_lem_729 ν n0 aux_sym_7014, one_mul]
  exact Finset.le_sup (f := fun i => ν (y i)) (Finset.mem_univ j)

theorem complex_ne_zero_lem_8 {κ : Type} [Fintype κ] {x : κ → ℂ} (h : aux_sym_9507 x) : x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ aux_sym_1701 (s • x) := by
  obtain ⟨t, K, _, y, s, s0, aux_sym_3129, e, -⟩ := h
  refine ⟨fun h => aux_sym_3129 (funext fun i => Subtype.ext ((mul_eq_zero.1 ((e i).symm.trans (congrFun h i))).resolve_left s0)),
    s⁻¹, inv_ne_zero s0, fun i => ?_⟩
  rw [Pi.smul_apply, e, smul_eq_mul, inv_mul_cancel_left₀ s0]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (y i))

theorem finrank_alg_hom_le_of_galois_lem_2 (k K : AuxStruct297) [NumberField k] [NumberField K] [IsGalois ℚ K] (le : k ≤ K) {A : Type} [Group A] [Finite A]
    (S : Submonoid ((K ≃ₐ[ℚ] K) × A)) (h : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, x.1 ∈ k → σ x = x) → ∃ a, (σ, a) ∈ S) :
    ∃ G : Subgroup ((K ≃ₐ[ℚ] K) × A), (∀ γ ∈ G, γ ∈ S) ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp G.subtype).range := by
  refine ⟨⟨S, fun {x} hx => Submonoid.powers_le.2 hx
    ((isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))⟩, fun _ h => h, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ (IntermediateField.restrict le) K,
    ← (IntermediateField.restrictAlgEquiv le).toLinearEquiv.finrank_eq, ← IsGalois.card_fixingSubgroup_eq_finrank]
  refine Nat.mul_le_mul_left _ (Subgroup.card_le_of_le fun σ hσ => ?_)
  obtain ⟨a, ha⟩ := h σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict le x).2 hx⟩
  exact ⟨⟨_, ha⟩, rfl⟩

end aux_sym_2832.aux_sym_2594
