import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.ArtinGalois.CoreArithmeticNs2522NcardAbsEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Module PolynomialRingsNs1366

namespace CoreArithmeticNs3852

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ}

theorem core_arithmetic_eq_lem_7756 (b : MatrixLinearNs1568 (Fin g) N) : matrixDef_834 N X.Ω b = wittSubspaceDef_16 X.Ω N (polynomialRingsDef_1072 b) := by
  funext a
  have e : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  rw [matrixDef_834, witt_subspace_ne_zero_lem_248 X.absDef_314, wittSubspaceDef_16, e]

theorem core_arithmetic_eq_lem_5148 (N₀ : N ≠ 0) (b : MatrixLinearNs1568 (Fin g) N) : IsSubmoduleMatrixExistsPred2 X.lattice N (polynomialRingsDef_1072 b) := fun l hl => by
  obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, IsMatrixSumEqPred2, IsMatrixSumEqPred2, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem core_arithmetic_prop_lem_1830 (N₀ : N ≠ 0) (hN : Even N) (b : MatrixLinearNs1568 (Fin g) N) :
    MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (matrixDef_834 N X.Ω b) :=
  core_arithmetic_eq_lem_7756 b ▸ matrix_linear_prop_lem_704 hN (core_arithmetic_eq_lem_5148 N₀ b)

theorem sum_ne_zero_of_mvpoly_poly_lem_10 (X : PolynomialRingsNs1366 g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.ncard_abs_eq_zero_lem_2 n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.ncard_abs_eq_zero_lem_2 n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem core_arithmetic_dvd_lem_40 {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end CoreArithmeticNs3852

open CoreArithmeticNs3852 in
theorem artinGaloisDef_914 : CoreArithmeticNs3852 := by
  unfold CoreArithmeticNs3852 IsAbelianHeightsEqPred1064
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have polynomial_rings_prop_lem_2038 : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, CoreArithmeticNs1308 σ.1 (X.action σ) (matrixDef_834 N X.Ω b) (c • matrixDef_834 N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := matrix_linear_ne_zero_lem_348 (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [core_arithmetic_eq_lem_7756]; exact hc _ (core_arithmetic_eq_lem_5148 N₀ b)⟩
  have ne : ∀ a, ∃ b, matrixDef_834 N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact abs_ne_zero_lem_314 X.absDef_314 hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, core_arithmetic_prop_lem_1830 N₀ hN, H, H₀, polynomial_rings_prop_lem_2038⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := core_arithmetic_dvd_lem_40 _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * coreArithmeticDef_2762 g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, matrixLinearDef_724, mem, -⟩ := artin_galois_eq_of_galois_finrank_lem_4 _ c₀
  refine ⟨L, _, ‹_›, i, matrixLinearDef_724.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (matrixDef_834 N X.Ω b a / matrixDef_834 N X.Ω b₀ a) = matrixDef_834 N X.Ω b a / matrixDef_834 N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := polynomial_rings_prop_lem_2038 σ hσ
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (matrixDef_834 N X.Ω b' a) = κ * (c • matrixDef_834 N X.Ω b') a :=
      hκ _ _ (core_arithmetic_prop_lem_1830 N₀ hN b')
        ((submoduleMatrixDef_4 X.Ω X.lattice (N ^ 2)).smul_mem c (core_arithmetic_prop_lem_1830 N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ inf_place_fld_8, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, matrixDef_834 N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end CoreArithmeticNs2522.AbelianHeightsNs4
