import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs2760TensorPower
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial ProjectiveVarieties.MatrixLinearNs2760 in
theorem ProjectiveVarieties.polynomial_rings_eq_lem_1132 : CoreArithmeticNs14 → CoreArithmeticStruct16 → ArtinGaloisNs68 → PolynomialRingsNs2126 → IsArtinGaloisExistsPred108 → IsArtinGaloisEqPred280 := by
  intro o u convex_measure_eq_lem_4656 core_arithmetic_eq_lem_8462 up s N n d a b p E _ _ τ δ₀ F a0 matrix_linear_eq_lem_4104 _ polynomial_rings_eq_lem_2166 finrankDef_12 R _ _ l S x D pt artinGaloisDef_1108 r ψ artin_galois_prop_of_mvpoly_poly_lem_186
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  obtain ⟨s₁, absDef_436⟩ := core_arithmetic_eq_lem_8462 E R r ψ artinGaloisDef_1108 artin_galois_prop_of_mvpoly_poly_lem_186
  refine ⟨s₁ + 4, fun L _ _ _ _ ι tensorPower w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers L).injective
  letI : Algebra AlgebraicNumbers R := ((algebraMap E R).comp (algebraMap AlgebraicNumbers E)).toAlgebra
  haveI : IsScalarTower AlgebraicNumbers E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have abelianHeightsDef_526 := artin_galois_prop_of_mvpoly_poly_lem_186.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.artin_galois_eq_lem_2130 AlgebraicNumbers E R pt.frame.fg artinGaloisDef_1108 r ψ artin_galois_prop_of_mvpoly_poly_lem_186 (Fin (s₁ + 4)) L ι tensorPower).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := ncard_supp_eq_zero_of_lin_indep_lem (K := UniformBounds.Φ AlgebraicNumbers ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, matrixLinearDef_936, hg⟩ := matrixDef (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, matrix_det_prod_eq_lem_42⟩ := absDef_436 L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ abelianHeightsDef_526)) tensorPower matrixLinearDef_936 fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.mvpoly_poly_log_height_le_lem_8 s N d).2 E F polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420).1
  have tm : ∀ φ : E →+* Ω, complexAnalyticDef_134 φ (mvpoly_poly_log_height_le_lem_8 d F) = mvpoly_poly_log_height_le_lem_8 d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.mvpoly_poly_log_height_le_lem_8 s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, complexAnalyticDef_134, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' artinGaloisDef_1108 li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' artinGaloisDef_1108 matrix_det_prod_eq_lem_42
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.val_fld_4424 L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have supp_coeff_eq_lem_16 : ∀ (φ : E →+* Ω) α, (mvpolyPolySuppDef_76 (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.matrixSumMatrixDef_20 s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := convex_measure_eq_lem_4656 s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 matrix_linear_eq_lem_4104 (((o.val_fld_1050 s N n d a b E F).2 Ω _).2 polynomial_rings_eq_lem_2166)
    (((o.val_fld_1050 s N n d a b E F).2 Ω _).2 polynomial_rings_eq_lem_2166) p1 p2 (MvPolynomial.ext _ _ fun α => (supp_coeff_eq_lem_16 _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := ideal_prime_eq_zero_lem (k := AlgebraicNumbers) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap AlgebraicNumbers E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap AlgebraicNumbers L c) = algebraMap L Ω (algebraMap AlgebraicNumbers L c) from hj ⟨_, (UniformBounds.Φ AlgebraicNumbers ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := finrankDef_12 D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, log_sum_prod_exists_lem, -, -, abelian_heights_eq_lem_2914⟩ := o.matrixSumMatrixDef_20 s N E F
    obtain ⟨-, -, -, -, -, -, val_fld_1812, -⟩ := o.matrixSumMatrixDef_20 s N Ω (map (j.comp (algebraMap E L)) F)
    have c := supp_coeff_eq_lem_16 (j.comp (algebraMap E L)) α
    rw [hY, val_fld_1812 Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(abelian_heights_eq_lem_2914 AlgebraicNumbers D').1, log_sum_prod_exists_lem (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
