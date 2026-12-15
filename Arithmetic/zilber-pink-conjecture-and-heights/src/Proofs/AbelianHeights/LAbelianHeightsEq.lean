import Proofs.MatrixLinear.IMatrixCardNe
import Proofs.MatrixLinear.MatrixLinearNs2404MatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisEq
import Proofs.CoreArithmetic.LFinrankExistsPred138
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.MatrixLinear.ArtinGaloisNs1838MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticInjNsMatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs1418AbsLe2070
import Proofs.CombinatoricsGraph.ICombinatoricsGraphEq
import Proofs.CoreArithmetic.MatrixLinearNs748CoreArithmeticNs706
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.L
open MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs748
theorem abelian_heights_eq_lem_2010 (h : CoreArithmeticNs706) : MatrixLinearNs1842.SubmoduleMatrixCardStruct10 := I.matrix_linear_eq_lem_6448 h.h0 h.h1 CoreArithmeticInjNs.matrix_linear_le_lem_1698 I.IsMatrixSumEqPred2 h.nz
theorem abelian_heights_eq_lem_1494 (x : Ext) (h : CoreArithmeticNs706) : IsFinrankExistsPred164 :=
  have artinGaloisDef_1592 := MatrixLinearNs2404.matrix_linear_eq_lem_1290 ArtinGaloisNs1838.matrix_linear_eq_lem_9410
  artin_galois_eq_lem_4900 x h.h0 h.h1 (CoreArithmeticInjNs.matrix_linear_lt_lem_254 x h.h0 h.h1 h.matrix_linear_eventually_of_submodule_lem_4) (ConvexMeasureNs2008.convex_measure_eq_lem_5772 h.h0) (CoreArithmeticInjNs.matrix_linear_eq_lem_12668 h.nz x h.h0 h.h1 h.matrix_linear_eventually_of_submodule_lem_4 (MatrixLinearNs1698.card_exists_lem_18 x.fr.val_fld_5668))
    (MatrixLinearNs2298.matrix_linear_eq_lem_11496 artinGaloisDef_1592) (matrix_linear_exists_of_zmod_lem x) (matrix_linear_eq_lem_1078 x) (matrix_linear_eq_lem_6304 ArtinGaloisNs1838.matrix_linear_eq_lem_9410 x.artin_galois_le_lem_818.1 x.artin_galois_le_lem_818.2.1) (artin_galois_eq_lem_1760 x h.h0 h.h1 (abelian_heights_eq_lem_2010 h) h.matrix_linear_eventually_of_submodule_lem_4 finrank_matrix_le_lem_2 h.pt
      (card_eq_lem_558 (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572)) (matrix_linear_eq_lem_6180 h.h0 h.h1 (abelian_heights_eq_lem_2010 h) h.polynomial_rings_not_lem_24 h.nz h.matrix_linear_le_lem_512 (card_eq_lem_426 h.h1 h.p1 h.witt_subspace_eq_lem_336) h.matrix_linear_ne_zero_lem_334)
      (artin_galois_eq_lem_4088 x.fr CoreArithmeticNs1418.card_eq_lem_134) (artin_galois_eq_lem_2372 x) (MatrixLinearNs1906.matrix_linear_eq_lem_6482 x.fr.val_fld_1586 artinGaloisDef_1592))
theorem abelian_heights_eq_lem_1680 (go : IsWittSubspaceEqPred1046) {g M : ℕ} (l : ConvexMeasureSitesNs 6 g M) : MatrixLinearNs618 g M (CoreArithmeticNs1418.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.discr_finrank_dvd_lem (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem abelian_heights_eq_lem_1080 (x : Ext) (h : CoreArithmeticNs706) (go : IsWittSubspaceEqPred1046) : IsFinrankExistsPred138 := by
  intro g M l r R scheme_eq_lem_284 T k _ y hy
  obtain ⟨c, b, lc⟩ := abelian_heights_eq_lem_1494 x h g M _ (abelian_heights_eq_lem_1680 go (l.mono (by norm_num) le_rfl)) r R scheme_eq_lem_284.1 ((Nat.le_add_left r g).trans scheme_eq_lem_284.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (CoreArithmeticNs1418.up b))⟩
  have : 0 ≤ MatrixLinearNs1842.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem abelian_heights_eq_lem_2642 (x : Ext) (h : CoreArithmeticNs706) (go : IsWittSubspaceEqPred1046) {g M : ℕ} (l : ConvexMeasureSitesNs 6 g M) : MatrixLinearNs1842.IsFinrankExistsPred108 g M := fun r =>
  (abelian_heights_eq_lem_1494 x h g M _ (abelian_heights_eq_lem_1680 go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end ArtinGaloisNs298.L
