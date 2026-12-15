import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs524PolyProdStruct
import Proofs.MatrixLinear.ArtinGaloisMainNs2MatrixLinear1186
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisMainNsMainArtinGaloisStruct126
import Proofs.AbelianHeights.AbelianHeightsNs270AbelianHeightsNe
import Proofs.AbelianHeights.CAbelianHeightsEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.F AbelianHeightsNs446.F.ArtinGaloisMainNs

noncomputable section

section h_step_hyp_57834

variable {K : Type} [Field K] [CharZero K]

local notation "AlgClosureLoc6" => AlgebraicClosure K

theorem artin_galois_eq_lem_7208 (W : WeierstrassCurve K) [W.IsElliptic] (l : AlgClosureLoc6) (hl : IsAbelianHeightsPropPred24 W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_35444⟩ := hl
  have val_fld_2436 := congrArg WeierstrassCurve.b₂ h_step_hyp_35444
  have val_fld_3474 := congrArg WeierstrassCurve.b₄ h_step_hyp_35444
  have h_eq_hyp_5020 := congrArg WeierstrassCurve.b₆ h_step_hyp_35444
  have hD := congrArg WeierstrassCurve.Δ h_step_hyp_35444
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange AlgClosureLoc6).b₂ = algebraMap K AlgClosureLoc6 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (CoreArithmeticNs2748 l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, CoreArithmeticNs2748, polynomial_rings_le_lem_2]; ring] at val_fld_2436
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange AlgClosureLoc6).b₂ = algebraMap K AlgClosureLoc6 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange AlgClosureLoc6).b₄ = algebraMap K AlgClosureLoc6 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (CoreArithmeticNs2748 l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, CoreArithmeticNs2748, polynomial_rings_le_lem_2]] at val_fld_3474
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange AlgClosureLoc6).b₂ = algebraMap K AlgClosureLoc6 W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange AlgClosureLoc6).b₄ = algebraMap K AlgClosureLoc6 W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange AlgClosureLoc6).b₆ = algebraMap K AlgClosureLoc6 W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (CoreArithmeticNs2748 l).b₆ = 0 by simp [WeierstrassCurve.b₆, CoreArithmeticNs2748, polynomial_rings_le_lem_2]] at h_eq_hyp_5020
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange AlgClosureLoc6).Δ = algebraMap K AlgClosureLoc6 W.Δ from WeierstrassCurve.map_Δ ..,
    show (CoreArithmeticNs2748 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, CoreArithmeticNs2748, polynomial_rings_le_lem_2]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at val_fld_2436 val_fld_3474 h_eq_hyp_5020 hD
  have hu : (ConvexMeasureNs1758.u : AlgClosureLoc6) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K AlgClosureLoc6 W.b₂ = -4 * (1 + l) * (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 - 12 * ConvexMeasureNs1758.r := by
    field_simp at val_fld_2436; linear_combination val_fld_2436
  have h_step_hyp_38566 : algebraMap K AlgClosureLoc6 W.b₄ =
      2 * l * (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 4 - ConvexMeasureNs1758.r * algebraMap K AlgClosureLoc6 W.b₂ - 6 * ConvexMeasureNs1758.r ^ 2 := by
    field_simp at val_fld_3474; linear_combination val_fld_3474
  have h_step_hyp_34224 : algebraMap K AlgClosureLoc6 W.b₆ = -(2 * ConvexMeasureNs1758.r * algebraMap K AlgClosureLoc6 W.b₄) -
      ConvexMeasureNs1758.r ^ 2 * algebraMap K AlgClosureLoc6 W.b₂ - 4 * ConvexMeasureNs1758.r ^ 3 := by
    field_simp at h_eq_hyp_5020; linear_combination h_eq_hyp_5020
  have h_ne_zero_hyp_420 : algebraMap K AlgClosureLoc6 W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K AlgClosureLoc6)).mpr W.isUnit_Δ.ne_zero
  have h_finrank_ne_zero_hyp_2 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) h_ne_zero_hyp_420
  have h_ne_zero_hyp_608 : l ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (by rw [h]; ring)
  have val_fld_1682 : l - 1 ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (by rw [h]; ring)
  have hu2 : (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have matrix_linear_le_lem_662 : ConvexMeasureNs1758.r ≠ ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 := fun h => hu2 (by linear_combination -h)
  have h_ne_hyp_266 : ConvexMeasureNs1758.r ≠ ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * l :=
    fun h => mul_ne_zero hu2 h_ne_zero_hyp_608 (by linear_combination -h)
  have h12 : ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 ≠ ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * l :=
    fun h => mul_ne_zero hu2 val_fld_1682 (by linear_combination -h)
  refine ⟨⟨![ConvexMeasureNs1758.r, ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2, ConvexMeasureNs1758.r + (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * l], (ConvexMeasureNs1758.u : AlgClosureLoc6), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination h_step_hyp_34224 + 2 * (ConvexMeasureNs1758.r - ConvexMeasureNs1758.r) * h_step_hyp_38566 + (ConvexMeasureNs1758.r - ConvexMeasureNs1758.r) ^ 2 * hb2
    · linear_combination h_step_hyp_34224 + 2 * (ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * h_step_hyp_38566 + ((ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2) ^ 2 * hb2
    · linear_combination h_step_hyp_34224 + 2 * ((ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * l) * h_step_hyp_38566 + ((ConvexMeasureNs1758.u : AlgClosureLoc6) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact h_ne_zero_hyp_608 h | exact h_ne_zero_hyp_608 h.symm | exact val_fld_1682 (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end h_step_hyp_57834

theorem finrank_le_of_nat_deg_lem_2 {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "AlgClosureLoc6" => AlgebraicClosure K

theorem artin_galois_mem_lem_1180 : ArtinGaloisStruct126 := fun K _ _ W _ fr => (AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr).2.1

theorem artin_galois_mem_lem_160 {W : WeierstrassCurve K} (fr : Frame W) (x : AlgClosureLoc6)
    (h : ∀ σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ CoreArithmeticNs2718 W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (CoreArithmeticNs2718 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.poly_mem_lem_46 j))

theorem sum_mem_lem_26 {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : ArtinGaloisNs1088 W} (hS : MatrixLinearNs708 W N T)
    (fr : Frame W) (σ : AlgClosureLoc6 ≃ₐ[K] AlgClosureLoc6) (he : ∀ i, σ (fr.e i) = fr.e i) (p : AlgClosureLoc6[X])
    (hp : p.map (σ : AlgClosureLoc6 →+* AlgClosureLoc6) = p) :
    σ (∑ᶠ Q ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T N), p.eval (wittSubspaceDef_1026 Q)) =
      ∑ᶠ Q ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T N), p.eval (wittSubspaceDef_1026 Q) := by
  have hfin := artin_galois_finite_lem_30 artin_galois_mem_lem_1180 hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : AlgClosureLoc6 ≃+* AlgClosureLoc6).toAddEquiv (fun Q => p.eval (wittSubspaceDef_1026 Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (artin_galois_eq_lem_5136 fr σ he)) (artin_galois_prop_lem_1812 artin_galois_mem_lem_1180 hS fr N σ he)
  intro Q _
  rw [artin_galois_eq_lem_5312]
  have e2 : (σ : AlgClosureLoc6 →+* AlgClosureLoc6) (p.eval (wittSubspaceDef_1026 Q)) = (p.map (σ : AlgClosureLoc6 →+* AlgClosureLoc6)).eval ((σ : AlgClosureLoc6 →+* AlgClosureLoc6) (wittSubspaceDef_1026 Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem artin_galois_eq_lem_4576 : AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524.PolyProdStruct := by
  intro K _ _ W _ N l h_step_hyp_4362 hst hN
  obtain ⟨T, hT, h_step_hyp_59844⟩ := hst
  have hS : MatrixLinearNs708 W N T := ⟨hN, hT, h_step_hyp_59844⟩
  obtain ⟨fr, rfl⟩ := artin_galois_eq_lem_7208 W l h_step_hyp_4362
  have h_inj_hyp_264 : Function.Injective (AddMonoidHom.mk' fr.IsConvexMeasureExistsPred2 (artin_galois_mem_lem_1180 K W fr)) :=
    (AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr).2.2.1
  have h_step_hyp_384 : addOrderOf (fr.IsConvexMeasureExistsPred2 T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.IsConvexMeasureExistsPred2 (artin_galois_mem_lem_1180 K W fr)) h_inj_hyp_264 T
  have h_le_hyp_2696 : fr.ArtinGaloisNs2926 N T N = AddSubgroup.zmultiples (fr.IsConvexMeasureExistsPred2 T) := by
    simp [Frame.ArtinGaloisNs2926, Nat.div_self (by omega : 0 < N)]
  have h_step_hyp_23872 : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have core_arithmetic_eq_lem_1284 : lin_indep_iff_of_mvpoly_poly_lem fr.lam (fr.ArtinGaloisNs2926 N T N) ∈ CoreArithmeticNs2718 W := by
    apply artin_galois_mem_lem_160 fr
    intro σ he
    exact sum_mem_lem_26 hS fr σ he _ (by rw [← Polynomial.derivative_map, h_step_hyp_23872 σ (artin_galois_eq_lem_5136 fr σ he)])
  have polynomial_rings_eq_lem_2624 : matrix_linear_iff_of_mvpoly_poly_lem_2 fr.lam (fr.ArtinGaloisNs2926 N T N) ∈ CoreArithmeticNs2718 W := by
    have e : matrix_linear_iff_of_mvpoly_poly_lem_2 fr.lam (fr.ArtinGaloisNs2926 N T N) = ∑ᶠ Q ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (wittSubspaceDef_1026 Q) := by
      unfold matrix_linear_iff_of_mvpoly_poly_lem_2; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply artin_galois_mem_lem_160 fr
    intro σ he
    exact sum_mem_lem_26 hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        h_step_hyp_23872 σ (artin_galois_eq_lem_5136 fr σ he), map_ofNat])

  set C0 := fr.ArtinGaloisNs2926 N T N with val_fld_5594
  have hl : fr.lam ∈ CoreArithmeticNs2718 W := fr.artinGaloisDef_810.2
  have log_height_abs_le_lem : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ CoreArithmeticNs2718 W := fun n => natCast_mem (CoreArithmeticNs2718 W) n
  have h4 : (4 : AlgebraicClosure K) ∈ CoreArithmeticNs2718 W := by exact_mod_cast log_height_abs_le_lem 4
  have h5 : (5 : AlgebraicClosure K) ∈ CoreArithmeticNs2718 W := by exact_mod_cast log_height_abs_le_lem 5
  have h7 : (7 : AlgebraicClosure K) ∈ CoreArithmeticNs2718 W := by exact_mod_cast log_height_abs_le_lem 7
  have norm_le_lem_26 : polynomial_rings_le_lem_2 fr.lam ∈ CoreArithmeticNs2718 W := by unfold polynomial_rings_le_lem_2; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * lin_indep_iff_of_mvpoly_poly_lem fr.lam C0 ∈ CoreArithmeticNs2718 W := sub_mem hl (mul_mem h5 core_arithmetic_eq_lem_1284)
  have hc0 : -4 * polynomial_rings_le_lem_2 fr.lam * lin_indep_iff_of_mvpoly_poly_lem fr.lam C0 - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 fr.lam C0 ∈ CoreArithmeticNs2718 W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) norm_le_lem_26) core_arithmetic_eq_lem_1284) (mul_mem h7 polynomial_rings_eq_lem_2624)
  let convexMeasureDef_680 : (CoreArithmeticNs2718 W)[X] := X ^ 3 + C (⟨polynomial_rings_le_lem_2 fr.lam, norm_le_lem_26⟩ : CoreArithmeticNs2718 W) * X ^ 2 +
    C (⟨fr.lam - 5 * lin_indep_iff_of_mvpoly_poly_lem fr.lam C0, hc1⟩ : CoreArithmeticNs2718 W) * X + C (⟨_, hc0⟩ : CoreArithmeticNs2718 W)
  have h_step_hyp_21130 : convexMeasureDef_680.map (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [convexMeasureDef_680, g]
  have h_nat_deg_hyp_26 : convexMeasureDef_680.natDegree = 3 := by simp only [convexMeasureDef_680]; compute_degree!
  have h_step_hyp_11892 : convexMeasureDef_680.Monic := by simp only [convexMeasureDef_680]; monicity!
  have h_le_hyp_1700 : convexMeasureDef_680 ≠ 0 := h_step_hyp_11892.ne_zero
  set P := g fr.lam C0 with h_step_hyp_50862
  have h_step_hyp_51942 : P.Monic := by rw [← h_step_hyp_21130]; exact h_step_hyp_11892.map _
  have hPdeg : P.natDegree = 3 := by rw [← h_step_hyp_21130, Polynomial.natDegree_map, h_nat_deg_hyp_26]
  have h_step_hyp_704 : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp h_step_hyp_704, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic h_step_hyp_704 h_step_hyp_51942, habc]
    simp

  let K1 : IntermediateField (CoreArithmeticNs2718 W) (AlgebraicClosure K) := IntermediateField.adjoin (CoreArithmeticNs2718 W) (convexMeasureDef_680.rootSet (AlgebraicClosure K))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨h_le_hyp_1700, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h_step_hyp_21130]
    exact hx
  have ha : a ∈ K1 := witt_subspace_prop_of_mvpoly_poly_lem_138 a (by rw [hP]; simp)
  have hb : b ∈ K1 := witt_subspace_prop_of_mvpoly_poly_lem_138 b (by rw [hP]; simp)
  have hc : c ∈ K1 := witt_subspace_prop_of_mvpoly_poly_lem_138 c (by rw [hP]; simp)
  have h_mem_hyp_2634 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : CoreArithmeticNs2718 W)
  have hfd : FiniteDimensional (CoreArithmeticNs2718 W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨convexMeasureDef_680, h0, h1⟩)
  have h_finite_hyp_66 : FiniteDimensional ℚ K1 := Module.Finite.trans (CoreArithmeticNs2718 W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 W) K1).injective
      to_finiteDimensional := h_finite_hyp_66 }
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (CoreArithmeticNs2718 W) K1
    have h2 := AbelianHeightsNs446.F.artin_galois_eq_lem_3592 K W
    have h3 := finrank_le_of_nat_deg_lem_2 (E := AlgebraicClosure K) convexMeasureDef_680 (le_of_eq h_nat_deg_hyp_26)
    rw [← h1]
    calc Module.finrank ℚ (CoreArithmeticNs2718 W) * Module.finrank (CoreArithmeticNs2718 W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, h_inj_hyp_328, hm⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (AlgebraicClosure K) ℂ ι fr.lam
  have h_finite_hyp_136 : Finite C0 := by
    rw [h_le_hyp_2696]
    have hfo : IsOfFinAddOrder (fr.IsConvexMeasureExistsPred2 T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, h_step_hyp_27810⟩ := AbelianHeightsNs446.F.artin_galois_eq_lem_10422 (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have mvpoly_poly_coeff_eq_lem_106 : C0.map m = AddSubgroup.zmultiples (m (fr.IsConvexMeasureExistsPred2 T)) := by
    rw [h_le_hyp_2696, AddMonoidHom.map_zmultiples]
  have h_step_hyp_47720 : addOrderOf (m (fr.IsConvexMeasureExistsPred2 T)) = N := by
    rw [addOrderOf_injective m h_inj_hyp_328, h_step_hyp_384]
  have val_fld_4140 := AbelianHeightsNs446.C.abelian_heights_eq_lem_454 K W fr
  have h_ne_zero_hyp_608 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr val_fld_4140.1
  have val_fld_1682 : ι fr.lam ≠ 1 := fun h => val_fld_4140.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, h_le_hyp_8582, h_step_hyp_51896⟩ := matrix_linear_eq_lem_7540 (ι fr.lam) h_ne_zero_hyp_608 val_fld_1682 (m (fr.IsConvexMeasureExistsPred2 T)) N hN h_step_hyp_47720
  refine ⟨ι, Λ, h_le_hyp_8582, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, h_mem_hyp_2634⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, IsPolyCoeffNatDegLePred6⟩
  rw [h_step_hyp_51896, ← mvpoly_poly_coeff_eq_lem_106, h_step_hyp_27810, ← h_step_hyp_50862, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem artin_galois_eq_lem_9914 : AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524.PolyProdStruct := ArtinGaloisMainNs2.artin_galois_eq_lem_4576

end AbelianHeightsNs446.MatrixLinearNs1640
