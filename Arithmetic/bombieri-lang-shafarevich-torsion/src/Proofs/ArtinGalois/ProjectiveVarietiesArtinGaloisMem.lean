import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ArtinGalois.ArtinGaloisNs3178MatrixLinearEq
set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial Set SmoothHypersurfaces ArtinGaloisNs3178

theorem artin_galois_mem_lem_1196 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsPolynomialRingsIffPred42 → ComplexAnalyticNs154 → Integral := by
  intro _ _ cc IsSubmoduleAbsExistsPred82 artin_galois_prop_lem_1672 N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top polynomial_rings_iff_lem_218 tac_step_4 O l' matrix_linear_eventually_lem_124 polynomial_rings_eq_lem_7340 val_mem_fld
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := matrix_linear_eventually_lem_124 }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have core_arithmetic_eq_zero_lem_944 : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have wittSubspaceDef_836 : ∀ i j, x' i j ∈ O := fun i j => core_arithmetic_eq_zero_lem_944 i j ▸ (val_mem_fld i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (core_arithmetic_eq_zero_lem_944 i _).trans (div_self (val_mem_fld i).1)
  have MatrixLinearNs1222 : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, matrix_linear_eq_of_mvpoly_poly_lem_4 φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 polynomial_rings_eq_lem_7340) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, wittSubspaceDef_836 i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun i => IsSubmoduleAbsExistsPred82 N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, wittSubspaceDef_836 i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (MatrixLinearNs1222 i j))
  have v1 := fun i => tensor_liouville_prop_lem_2 (u1 i)
  have v2 := fun i => tensor_liouville_prop_lem_2 (core_arithmetic_eq_lem_20322 i)
  simp only [ev] at v1 v2
  have linear_recurrence_eq_lem_476 : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => matrix_linear_eq_zero_of_det_lem _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => linear_recurrence_eq_lem_476 _)
    fun j j' => (polynomial_rings_iff_lem_218.dual _ (.inr (i, j'))).trans (by simp)
  have matrix_linear_eq_lem_12938 := fun i => (ch i).2.2 (l' i) (S' i) (val_mem_fld i).1
  simp only [← hx, ← core_arithmetic_eq_zero_lem_944] at matrix_linear_eq_lem_12938
  have core_arithmetic_eq_lem_11810 : (∏ i, eval₂ φ (x' i) (artinGaloisDef_1432 γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at matrix_linear_eq_lem_12938
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((matrix_linear_eq_lem_12938 i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (val_mem_fld i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (artinGaloisDef_1432 γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (artinGaloisDef_1432 γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (val_mem_fld i).1) (d0 i)).2 (matrix_linear_eq_lem_12938 i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (artinGaloisDef_1432 γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (artinGaloisDef_1432 γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ core_arithmetic_eq_lem_11810
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (matrix_det_prod_eq_lem_10 _ (fun r v => polynomial_rings_iff_lem_218.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (linear_recurrence_eq_lem_476 _) fun s => (polynomial_rings_iff_lem_218.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [core_arithmetic_eq_zero_lem_944, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := matrixDef_10 D _ (dt.trans_ne d1)
  simp only [dt] at abelian_heights_eq_lem_2914
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (mvpolyPolyMvpolyDef G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have abelianHeightsDef_260 : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have complexAnalyticDef_38 : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have complexAnalyticDef_128 : ∀ i, (eval₂ φ (x' i) (mvpolyPolyMvpolyDef G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := mvpoly_poly_exists_lem_126 (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (abelianHeightsDef_260.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (complexAnalyticDef_38 u.1 u.2)) (IntermediateField.subset_adjoin k W (complexAnalyticDef_38 u.1 l))
      rwa [core_arithmetic_eq_zero_lem_944, core_arithmetic_eq_zero_lem_944, div_div_div_cancel_right₀ (val_mem_fld u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine polynomial_rings_mem_lem_438 (B := Algebra.adjoin k W) (le W ?_) (artin_galois_prop_lem_1672 k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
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

end ProjectiveVarieties
