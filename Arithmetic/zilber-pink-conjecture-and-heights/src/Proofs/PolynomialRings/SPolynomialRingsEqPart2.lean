import Proofs.ArtinGalois.MatrixLinearNs1834SuppCoeffIff
import Proofs.MatrixLinear.SCoreArithmeticExists

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
open PureShimuraBounds.MatrixLinearNs1292 (ArtinGaloisNs3068 SumStruct4 IsSubmoduleIffPred48 ArtinGaloisNs2522 IsMatrixCardExistsPred2 witt_subspace_le_of_fin_place_ideal_lem_2 abs_lt_lem_418 artin_galois_le_lem_900 up polynomial_rings_eq_lem_4406 mvpoly_poly_iff_lem_86 coeff_ne_zero_lem_18 polynomial_rings_eq_of_coeff_lem_18 artin_galois_eq_lem_796 artin_galois_eq_lem_6822 sum_le_lem_114 sum_prod_le_lem_38 sum_mem_lem_512 coeff_exists_lem_14 matrix_card_sum_le_lem matrix_eq_lem_2300 artin_galois_iff_lem_370 artin_galois_eq_lem_10188)
open PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs1834
open PureShimuraBounds.PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_le_lem_102 polynomial_rings_le_of_abs_lem_8 poly_coeff_nat_deg_ne_zero_lem polynomial_rings_eq_lem_1320)
theorem polynomial_rings_eq_lem_2918 {𝔉 𝔊 : ℕ → ℕ} (hg : ArtinGaloisNs3068 𝔉 𝔊) (ln : SumStruct4 𝔉) : PureShimuraBounds.MatrixLinearNs1292.MatrixStruct62 𝔊 :=
    fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M N₀ H H' φ φ' J' val_fld_1388 h_submodule_hyp_14 h_submodule_hyp_28 U U' e b₀ ci cm sβ R' R u r => by
  obtain ⟨u, h_eq_hyp_2736, h_eq_hyp_6174, matrixLinearDef_936⟩ := u
  have l := witt_subspace_le_of_fin_place_ideal_lem_2 hg.1 N₀
  have := matrix_linear_eq_lem_13222 R
  obtain ⟨K, γ, α, δ, k⟩ := mvpolyPolyDef_32 M
  obtain ⟨e', (r' : ArtinGaloisNs3170 β _ e')⟩ := k.f.matrix_eq_lem_686 (matrix_linear_eq_lem_584 U')
  have q := matrix_linear_eq_lem_6776 r'
  obtain ⟨e1, e2, -⟩ := k.matrix_linear_eq_lem_12274 r'
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := u.sub
  obtain ⟨Ψ, mvpolyPolyIdealDef_138, hΨ⟩ := mvpoly_poly_eq_lem_1570 hg.1 (abs_lt_lem_418 hg.1 b₀) (ci.trans l) k.f (cm.trans l) (sβ.mono l) (artinGaloisDef_1432 hg.1 b₀ ln k.f cm sβ)
    ((det_norm_le_of_matrix_card_lem k.f).trans (cm.trans l)) fun p q => ⟨(h_eq_hyp_6174 p q).1.trans l, fun w => ((h_eq_hyp_6174 p q).2 w).trans (Int.ofNat_le.2 l)⟩
  have polynomial_rings_eq_lem_2330 := PureShimuraBounds.MatrixLinearNs1292.CoreArithmeticNs3798.mono (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 2) (matrix_linear_prop_of_card_lem hg.1 b₀ ln ci k.f cm sβ (X := idealSumDef U') (artin_galois_eq_lem_7556 b₀ fun p => by
    split_ifs; exacts [mvpoly_poly_iff_lem_86 b₀, polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b₀)]) r')
  extract_lets Γ at matrixLinearDef_936
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : LinearRecurrenceNs94) Y, Γ (mvpoly_poly_eq_lem_12 σ Y) = mvpoly_poly_eq_lem_12 σ (Γ Y) := fun σ Y => by simp only [Γ, ← matrix_linear_eq_lem_1956, mvpoly_poly_eq_lem_1534]
  clear_value Γ
  refine ⟨e', matrix_eq_lem_1524 ((matrix_eq_lem_2202 _ _).trans (k.f.ext (q.mul (matrix_linear_eq_lem_6776 r)) q fun _ => ?_)), fun b y => ?_, artin_galois_le_lem_3490 (fun w₀ => ⟨⟨e1, e2, matrix_linear_exists_lem_1050 k R q fun t => by
    rwa [matrix_linear_eq_lem_11794], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => matrix_linear_eq_lem_11360 k R q u.iso, w₀.2.imp fun _ => And.right⟩)
    ⟨polynomial_rings_eq_lem_2330, Ψ, fun i j => polynomial_rings_eq_lem_1320 (mvpolyPolyIdealDef_138 i j) (hg.mvpoly_poly_tot_deg_ne_zero_lem N₀ 8), fun g G hG s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 => ?_⟩⟩
  · rw [idealSumDef, idealSumDef, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := matrix_linear_eq_lem_4056 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 σ) (wittMvpolyPolyDef_84 _ (y σ))
  · simpa only [map_mul, mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794, map_zero, RingEquiv.symm_symm] using congrArg (mvpoly_poly_eq_lem_12 σ)
      (k.f.inj ((tensor_liouville_eq_lem_36 k x).mul q) .mvpoly_poly_eq_lem_20 y σ.symm)
  obtain ⟨X, v⟩ := matrix_linear_exists_lem_1408 k q s2 witt_subspace_eq_lem_2272
  have h_step_hyp_33472 := hΨ g X v
  rw [← hG] at h_step_hyp_33472
  have y := fun t => matrixLinearDef_936.2 (mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 (K.s t).symm)
      (k.f.inj (v.mul (Q.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 q)) (Q.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 q) s2 (K.s t))) (matrix_linear_eq_lem_9962 k R q v witt_subspace_eq_lem_2272 t) (det_eq_lem_352 k v witt_subspace_eq_lem_3180 t) (k.f.spec v witt_subspace_le_lem_560 _)
  simp only [o] at y
  have s := matrix_linear_eq_lem_10850 k R v h_step_hyp_33472 s1 o fun t => (y t).2.2.2
  have R₁ : ArtinGaloisNs912 D J E h ν 𝔪 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ)).mulVecLin) := by
    rw [show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Top.U.matrix_eq_lem_1778, mulVecLin_one, LinearMap.comp_id]; exact M.separable_eq_lem_16.1
  refine ⟨fun d => k.f.ext h_step_hyp_33472 .mvpoly_poly_eq_lem fun σ => by rw [k.f.inj v .mvpoly_poly_eq_lem d σ, matrixLinearDef_936.1], k.f.ext' (h_step_hyp_33472.mul q) (v.mul q) fun t => by
    simpa only [map_mul, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    matrix_linear_prop_lem_2132 k R h_step_hyp_33472 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := matrix_linear_eq_lem_4056 k R b
    exact k.f.ext' (v'.mul h_step_hyp_33472) (h_step_hyp_33472.mul v') fun t => by
      simpa only [map_mul, matrix_linear_eq_lem_10090] using congrArg (mvpoly_poly_eq_lem_12 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Top.U.matrix_eq_lem_1778, one_mulVec] using matrix_linear_prop_lem_2132 k R₁ h_step_hyp_33472 s (fun t => (y t).2.2.1 _
      fun Y b => M.separable_eq_lem_16.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.separable_eq_lem_16.1.ran _))) x
end PureShimura.MatrixLinearNs1342.S
