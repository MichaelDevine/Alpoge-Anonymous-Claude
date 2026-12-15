import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
theorem matrix_linear_lt_lem_312 (base : IsConvexMeasureEqPred2) (alg : ArtinGaloisStruct436) (sum_le_lem_864 : WittSubspaceNs26) (lv : F.CanonicalHeights) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (val_fld_3346 : F.PolynomialRingsNs1912) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : IsSubmoduleEqZeroPred8 := by
  intro D M K _ _ M0 core_arithmetic_le_lem_4224 W hW b a ha
  have core_arithmetic_ne_zero_lem_70 : 0 < 3 * M := by omega
  have val_iff_lem_160 := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) core_arithmetic_ne_zero_lem_70 val_iff_lem_160
  obtain ⟨⟨U₀, c1, c2, matrix_linear_eq_lem_12938⟩, -⟩ := prod_mem_of_submodule_lem_12 D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.cen U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => core_arithmetic_le_lem_4224 a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (matrix_linear_eq_lem_12938 _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 core_arithmetic_ne_zero_lem_70 val_iff_lem_160 hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, polynomial_rings_eq_lem_4406, ⟨y, core_arithmetic_le_lem_1694, y2⟩, polynomial_rings_exists_lem_690, -, val_fld_2500, val_fld_2352⟩ := sum_le_lem_864 D _ _ θ 𝒯 core_arithmetic_ne_zero_lem_70 val_iff_lem_160 hb _ X
  obtain ⟨_, -, z, matrix_linear_mem_lem_1776, -⟩ := polynomial_rings_exists_lem_690 y core_arithmetic_le_lem_1694 y2
  obtain ⟨t1, t2⟩ := val_fld_2500 z matrix_linear_mem_lem_1776
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 polynomial_rings_eq_lem_4406, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := polynomial_rings_exists_lem_690 x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s core_arithmetic_le_lem_1694).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (matrix_linear_le_lem_842 D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show arithmeticAction 1 x = artinGaloisDef_1108 ℝ 1 *ᵥ x from rfl, matrix_eq_lem_1670, one_mulVec]⟩
  have top := ((val_fld_3346 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show arithmeticAction γ x ∈ D.submoduleAbsDef ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, matrix_linear_mem_lem_2534⟩)
    have q : artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ artinGaloisDef_1108 ℝ γ *ᵥ x' = artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ artinGaloisDef_1108 ℝ γ *ᵥ x := congrArg (artinGaloisDef_1108 ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := val_fld_2352 (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : CoreArithmeticNs1920 D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨witt_subspace_eq_lem_336, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (core_arithmetic_exists_lem_182 s t)⟩) a ha) ha)

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
