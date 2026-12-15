import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.WMvpolyPolyTot
import Proofs.ArtinGalois.YComputableAbsExists
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs1812.Y
open MvPolynomial Set UniformPoints2.W UniformPoints2.Y UniformPoints2.PolynomialRingsNs1966.W
open MatrixLinearNs2212 (PolynomialRingsNs8 U)
open DynamicalSetting (ArtinGaloisStruct462)
theorem artin_galois_eq_lem_4546 (s : ℕ) : AbelianHeightsNs314 20 6 s (matrix_linear_le_lem_4 s) :=
  have m : AbelianHeightsNs314 20 2 s ((s + 1) ^ s) := .pow (.computable_eq_lem_30 .coreArithmeticDef_56) .coreArithmeticDef_56
  show AbelianHeightsNs314 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .computable_eq_lem_30 (.add (.add (.mul m m) (.mul .coreArithmeticDef_56 .coreArithmeticDef_56)) .coreArithmeticDef_56)
theorem abs_sum_eq_lem_10 (z x : ℕ) : (U 30 ∘ fun n => U 9 (SchemesCurvesNs264 19 (100 ^ 4) (n + z))) x ≤ SchemesCurvesNs264 19 (101 ^ 4) (x + z) := by
  have a : AbelianHeightsNs314 19 (100 ^ 4) (x + z) (SchemesCurvesNs264 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 30 _) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 9 _) a)).mono
theorem artin_galois_eq_lem_9100 (core_arithmetic_eq_lem_22208 : UniformPoints2.Y.IsPolynomialRingsExistsPred142) (artin_galois_prop_lem_316 : UniformPoints2.Y.IsPolynomialRingsExistsPred126) (mvpoly_poly_submodule_iff_lem_2 : UniformPoints2.Y.IsMvpolyPolyExistsPred76) (matrix_linear_mem_of_mvpoly_poly_lem_134 : MatrixLinearNs2212.IsFinrankExistsPred134) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (sub : UniformBounds.IsMatrixLinearEqPred912) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) : UniformPoints2.Y.IsMvpolyPolyCoeffExistsPred12 := by
  intro val_iff_lem_160 wp
  obtain ⟨C₁, b₁, artin_galois_prop_lem_316⟩ := artin_galois_prop_lem_316 val_iff_lem_160
  obtain ⟨C₂, b₂, mvpoly_poly_submodule_iff_lem_2⟩ := mvpoly_poly_submodule_iff_lem_2 val_iff_lem_160 wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, artinGaloisDef_1138, hg⟩ := UniformPoints2.CombinatoricsGraphNs196.abs_sum_le_of_matrix_det_lem T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (artinGaloisDef_1138 i)⟩
  choose a am ha using fun i => coeff_sum_exists_of_mvpoly_poly_lem (d _ (artinGaloisDef_1138 i)).1
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra ArtinGaloisStruct462 k := (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 ArtinGaloisStruct462 k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have core_arithmetic_ne_zero_lem_70 := Nat.le_mul_self ((s + 1) ^ s)
  have matrix_linear_le_lem_512 := Nat.mul_le_mul_right s l
  have mvpolyPolyIdealDef_138 (i : Fin n) : PolynomialRingsNs8 (matrix_linear_le_lem_4 s) (map (Int.castRingHom ArtinGaloisStruct462) (threeSiteGhzOrWittVar N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((coeff_tot_deg_le_lem_4 i).trans (by unfold matrix_linear_le_lem_4; omega)), fun m => by
      rw [coeff_map]
      exact MatrixLinearNs2212.artin_galois_le_lem_1626 ((mvpoly_poly_ideal_eq_zero_lem_2 i m).trans_lt (by unfold matrix_linear_le_lem_4; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ matrix_linear_le_lem_4 s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold matrix_linear_le_lem_4
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra ArtinGaloisStruct462 E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom ArtinGaloisStruct462) (threeSiteGhzOrWittVar N s i)) = aeval x (g i) := by
    rw [ha i, card_eq_lem_386]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (artinGaloisDef_1138 _)).2 α
  have matrix_det_deriv_eq_lem_18 (E : Type) [Field E] [Algebra k E] [Algebra ArtinGaloisStruct462 E] : matrix_norm_sum_eq_lem (range fun i : Fin n => map (Int.castRingHom ArtinGaloisStruct462) (threeSiteGhzOrWittVar N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, matrix_linear_le_lem_2338, gp⟩ := core_arithmetic_eq_lem_22208 K _ (fun n => U 9 (SchemesCurvesNs264 19 (100 ^ 4) (n + matrix_linear_le_lem_4 s))) (fun _ _ h => MatrixLinearNs2212.core_arithmetic_le_lem_1444 le_rfl (core_arithmetic_le_lem_1754 le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans core_arithmetic_le_lem_340).trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have mvpolyPolyIdealDef_116 : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom ArtinGaloisStruct462) (threeSiteGhzOrWittVar N s i), PolynomialRingsNs8 (m + matrix_linear_le_lem_4 s) A := forall_mem_range.2 fun i => (mvpolyPolyIdealDef_138 i).mono (Nat.le_add_left _ _)
  replace matrix_linear_le_lem_2338 := matrix_linear_le_lem_2338.mono (Nat.le_add_right m (matrix_linear_le_lem_4 s))
  obtain ⟨r, hr, P, polynomial_rings_eq_lem_3520, ⟨x, wittSubspaceDef_836, xz⟩, matrix_det_eq_lem_252⟩ := mvpoly_poly_submodule_iff_lem_2 (m + matrix_linear_le_lem_4 s) K _ N _ η (by omega) mvpolyPolyIdealDef_116 matrix_linear_le_lem_2338 (artin_galois_prop_lem_316 (m + matrix_linear_le_lem_4 s) K _ N _ _ (by omega) mvpolyPolyIdealDef_116 η matrix_linear_le_lem_2338
    (gp.norm_sum_le_lem (((b₁ _).trans (core_arithmetic_le_lem_1754 (by omega) (by norm_num) le_rfl)).trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _)))
    ⟨e, (congrArg (UniformBounds.GeneralPosition.Dominates e) (matrix_det_deriv_eq_lem_18 K)).mpr (complexAnalyticDef_134 sub sum_iff_lem_44 dom)⟩)
  have c₂ : AbelianHeightsNs314 19 (100 ^ 3) (m + matrix_linear_le_lem_4 s) (C₂ (m + matrix_linear_le_lem_4 s)) := b₂ _
  have c₁ : AbelianHeightsNs314 19 (100 ^ 3) (m + matrix_linear_le_lem_4 s) N := .coreArithmeticDef_56
  have c₀ : AbelianHeightsNs314 19 (100 ^ 3 + 1) (m + matrix_linear_le_lem_4 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .coreArithmeticDef_56
  have c₃ : AbelianHeightsNs314 19 (100 ^ 4) (m + matrix_linear_le_lem_4 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (AbelianHeightsNs314.computable_eq_lem_30 (b := 1) (c₀.add (AbelianHeightsNs314.mul (hr.trans c₂) c₁))).mono
  have c₄ : AbelianHeightsNs314 19 (100 ^ 4) (m + matrix_linear_le_lem_4 s) (C₂ (m + matrix_linear_le_lem_4 s)) := c₂.mono
  have h_step_hyp_20200 : AbelianHeightsNs314 20 6 s (101 ^ 4) := .pow .abelian_heights_le_lem_14 .abelian_heights_le_lem_14
  have c₆ : AbelianHeightsNs314 20 10 s (100 ^ 3) := .pow .abelian_heights_le_lem_14 .abelian_heights_le_lem_14
  have h_le_hyp_1694 : AbelianHeightsNs314 20 (100 ^ 1) s (SchemesCurvesNs264 19 (100 ^ 3) (m + matrix_linear_le_lem_4 s)) := (bound (artin_galois_eq_lem_4546 s) h_step_hyp_20200 c₆ (abs_sum_eq_lem_10 _) (by omega) hm).mono
  exact (congrArg (CoreArithmeticNs198 _ _) (matrix_det_deriv_eq_lem_18 k)).mp (matrix_linear_prop_of_matrix_lem matrixMatrixDef_114 ht mem (fun A v => (mvpolyPolyIdealDef_116 A v).mono core_arithmetic_le_lem_340) gp c₃ (polynomial_rings_eq_lem_3520.mono c₄) (polynomial_rings_eq_lem_3520.1.trans (c₂.trans h_le_hyp_1694)) wittSubspaceDef_836 xz matrix_det_eq_lem_252)
end UniformPoints2.ArtinGaloisNs1812.Y
