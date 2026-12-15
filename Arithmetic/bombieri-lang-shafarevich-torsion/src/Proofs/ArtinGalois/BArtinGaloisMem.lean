import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.ArtinGaloisNs3178MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs1956ArtinGaloisEq
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial Set SmoothHypersurfaces ArtinGaloisNs3178

theorem artin_galois_mem_lem_1164 : PolynomialRingsStruct298 → IsPolynomialRingsMemPred24 := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top polynomial_rings_iff_lem_218 tac_step_4 O matrix_linear_eventually_lem_124 polynomial_rings_eq_lem_7340 l' S' ι κ val_mem_fld
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := matrix_linear_eventually_lem_124 }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have core_arithmetic_eq_zero_lem_944 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have wittSubspaceDef_836 : ∀ i j, x' i j ∈ O := fun i j => core_arithmetic_eq_zero_lem_944 i j ▸ (val_mem_fld i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (core_arithmetic_eq_zero_lem_944 i _).trans (div_self (val_mem_fld i).2.1)
  have MatrixLinearNs1222 : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, matrix_linear_eq_of_mvpoly_poly_lem_4 φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have matrixLinearDef_1328 : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [core_arithmetic_eq_zero_lem_944, core_arithmetic_eq_zero_lem_944, div_div_div_cancel_right₀ (val_mem_fld i).2.1]
  have wittMvpolyPolyDef_84 := fun i => (val_mem_fld i).1
  have v2 := fun i => ArtinGaloisNs1956.tensor_liouville_prop_lem_2 (val_mem_fld i).2.2.2
  simp only [← hx] at v2
  simp only [← core_arithmetic_eq_zero_lem_944]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (ArtinGaloisNs1956.matrix_det_ne_zero_lem_64 (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (polynomial_rings_iff_lem_218.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => ArtinGaloisNs1956.artin_galois_eq_zero_of_mvpoly_poly_lem_112 δ φ (fun c => matrix_linear_eq_zero_of_det_lem _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => MatrixLinearNs1222 i _) (v2 i).1 fun j h => by
        by_cases ideal_zmod_eventually_lem : j = l' i
        · rw [ideal_zmod_eventually_lem, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((wittMvpolyPolyDef_84 i j).2 ⟨ideal_zmod_eventually_lem, u⟩)
          exact s (i, r)
      refine ArtinGaloisNs1956.artin_galois_eq_zero_lem_958 δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [matrixLinearDef_1328, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (ArtinGaloisNs1956.matrix_det_prod_eq_lem_10 _ fun r v => polynomial_rings_iff_lem_218.dual r (.inl v)).trans hΔ.symm
  refine ArtinGaloisNs1956.fin d1 ?_
  obtain ⟨D', M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := matrixDef_10 D _ (dt.trans_ne d1)
  simp only [dt] at abelian_heights_eq_lem_2914
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (mvpolyPolyMvpolyDef G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have abelianHeightsDef_260 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have complexAnalyticDef_38 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have complexAnalyticDef_128 : ∀ i, (eval₂ φ (x' i) (mvpolyPolyMvpolyDef G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := mvpoly_poly_exists_lem_126 (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (abelianHeightsDef_260.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [matrixLinearDef_1328]
      exact div_mem (IntermediateField.subset_adjoin k W (complexAnalyticDef_38 i j)) (IntermediateField.subset_adjoin k W (complexAnalyticDef_38 i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine polynomial_rings_mem_lem_438 (B := Algebra.adjoin k W) (le W ?_) (o.artin_galois_prop_lem_1672 k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => artin_galois_exists_of_submodule_lem _ Algebra.subset_adjoin ?_) fun O' IsConvexMeasureLePred102 => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [polynomial_rings_eq_lem_7340 i, wittSubspaceDef_836 _ _, (v2 i).2]
  · have matrix_exists_lem_224 : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => polynomial_rings_iff_lem_218.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono abelianHeightsDef_260 ((hy i).1 u))
        rw [this.trans (log_sum_prod_exists_lem r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have abs_ne_zero_lem_140 := fun i => core_arithmetic_prop_of_tendsto_lem_2 (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono abelianHeightsDef_260 (hφ c))
      (fun c => artin_galois_exists_of_submodule_lem _ (abelianHeightsDef_260.trans Algebra.subset_adjoin) (forall_mem_range.2 matrix_exists_lem_224) _ (hφ c)) (fun j => Algebra.subset_adjoin (complexAnalyticDef_38 i j))
      (fun j => G (ι i j)) (κ i) (fun j => MatrixLinearNs1222 i _) rfl (v2 i).1 (Algebra.subset_adjoin (complexAnalyticDef_128 i)) fun j h => by
        by_cases ideal_zmod_eventually_lem : j = l' i
        · rw [ideal_zmod_eventually_lem, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((wittMvpolyPolyDef_84 i j).2 ⟨ideal_zmod_eventually_lem, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from log_sum_prod_exists_lem r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [matrix_exists_lem_224 i, (abs_ne_zero_lem_140 _).1 _, (abs_ne_zero_lem_140 i).2]
  · obtain ⟨u, mu, v⟩ := tac_step_4 O' IsConvexMeasureLePred102
    refine ⟨u, mu, ?_⟩
    rw [MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14, abelian_heights_eq_lem_2914, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end ProjectiveVarieties.B
