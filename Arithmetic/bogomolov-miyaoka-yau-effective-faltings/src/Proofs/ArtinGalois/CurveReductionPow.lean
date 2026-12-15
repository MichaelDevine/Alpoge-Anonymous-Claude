module
public import Proofs.ArtinGalois.CurveReductionSchemesCurvesMem
public import Proofs.ArtinGalois.CurveReductionArtinGaloisProd

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance h_step_hyp_12996 (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem LinearRecurrenceNs.pow {u : K} (hu : η.LinearRecurrenceNs u) (k : ℕ) : η.LinearRecurrenceNs (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem inj_eq_lem_84 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem inj_prop_lem_130 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (inj_eq_lem_84 Q).symm

omit [CharZero F] in
private theorem artin_galois_eq_zero_lem_968 : η.mvpolyPolyProdDef 0 = 0 := by
  simpa using artin_galois_eq_lem_10562 (η := η) (0 : F[X])

omit [CharZero F] in
private theorem artin_galois_eq_lem_9912 : η.mvpolyPolyProdDef 1 = 1 := by
  simpa using artin_galois_eq_lem_10562 (η := η) (1 : F[X])

private theorem coeff_eq_lem_990 (u : K) (j : ℕ) :
    (η.coeffSumDef u).coeff j = η.mvpolyPolyProdDef ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [coeffSumDef, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), artin_galois_eq_zero_lem_968]

private theorem coeff_eq_lem_300 (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.degree_2 = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem coeff_prop_lem_28 (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (coeff_prop_lem_42 hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem LinearRecurrenceNs.coeff_prop_lem_20 {u : K} (hu : η.LinearRecurrenceNs u) (j : ℕ) :
    η.LinearRecurrenceNs ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  coeff_prop_lem_28 (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem LinearRecurrenceNs.artin_galois_prop_lem_2818 {u : K} (hu : η.LinearRecurrenceNs u) :
    (η.coeffSumDef u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, coeff_eq_lem_990]
  exact mvpoly_poly_eq_lem_612 (hu.coeff_prop_lem_20 j)

theorem coeff_nat_deg_eq_lem_48 (u : K) : (η.coeffSumDef u).natDegree = η.degree_2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [coeff_eq_lem_990, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), artin_galois_eq_zero_lem_968]
  · rw [coeff_eq_lem_990, coeff_eq_lem_300, artin_galois_eq_lem_9912]
    exact one_ne_zero

theorem artin_galois_eq_zero_lem_814 (u : K) : (η.coeffSumDef u).Monic := by
  rw [Monic, leadingCoeff, coeff_nat_deg_eq_lem_48, coeff_eq_lem_990, coeff_eq_lem_300, artin_galois_eq_lem_9912]

theorem LinearRecurrenceNs.artin_galois_eq_zero_lem_124 {u : K} (hu : η.LinearRecurrenceNs u) : aevalAeval η.T u (η.coeffSumDef u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have mvpoly_poly_coeff_eq_lem_106 : (η.coeffSumDef u).map (aeval (R := F) η.T).toRingHom =
      ((η.coeffSumDef u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.coeffSumDef u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [mvpoly_poly_coeff_eq_lem_106, aeval_map_algebraMap,
    hu.artin_galois_prop_lem_2818, Algebra.aeval_self_charpoly_lmul]

theorem MatrixLinearNs102.coeff_nat_deg_le_lem_50 {D : ℕ} {u : K} (hu : η.MatrixLinearNs102 D u) (j : ℕ) :
    ((η.coeffSumDef u).coeff j).natDegree ≤ (η.degree_2 - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with h_step_hyp_13634
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.degree_2 - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := coeff_prop_lem_28 _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [finrank_coeff_eq_lem_2] at h
  rw [coeff_eq_lem_990]
  apply nat_deg_abs_le_lem_22 (η := η)
  rw [inj_eq_lem_84, mvpoly_poly_eq_lem_612 (hr.coeff_prop_lem_20 j)]
  refine ⟨hr.coeff_prop_lem_20 j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem LinearRecurrenceNs.coeff_sum_mem_lem_114 {u : K} (hu : η.LinearRecurrenceNs u) {j : ℕ} (hj : j ≤ η.degree_2) :
    ∑ i ∈ Finset.range j, (η.coeffSumDef u).coeff (η.degree_2 - i) * η.artinGaloisDef_116 (u ^ (j - i)) =
      -(j : F[X]) * (η.coeffSumDef u).coeff (η.degree_2 - j) := by
  apply inj_prop_lem_130 (η := η)
  unfold degree_2 at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, coeff_eq_lem_990, mvpoly_poly_eq_lem_612 (hu.coeff_prop_lem_20 _),
    ← finrank_coeff_sum_mem_lem (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, coeff_eq_lem_990, mvpoly_poly_eq_lem_612 (hu.coeff_prop_lem_20 _), ← (hu.pow _).prod_mem_lem_156]

theorem LinearRecurrenceNs.det_sum_eq_of_poly_finrank_lem {u : K} (hu : η.LinearRecurrenceNs u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.degree_2 * aeval (AdjoinSimple.gen F η.T) ((η.coeffSumDef u).coeff 0) := by
  rw [coeff_eq_lem_990, mvpoly_poly_eq_lem_612 (hu.coeff_prop_lem_20 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem LinearRecurrenceNs.coeff_eq_lem_388 {u : K} (hu : η.LinearRecurrenceNs u) (c : F) (j : ℕ) :
    (η.coeffSumDef (c • u)).coeff j = c ^ (η.degree_2 - j) • (η.coeffSumDef u).coeff j := by
  have hcu : η.LinearRecurrenceNs (c • u) := IsIntegral.smul c hu
  apply inj_prop_lem_130 (η := η)
  rw [coeff_eq_lem_990, coeff_eq_lem_990, mvpoly_poly_eq_lem_612 (hcu.coeff_prop_lem_20 j), ← algebraMap_smul F⟮η.T⟯ c u,
    finrank_coeff_eq_lem_2, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), mvpoly_poly_eq_lem_612 (hu.coeff_prop_lem_20 j),
    Algebra.smul_def, map_pow]
  rfl

theorem LinearRecurrenceNs.artin_galois_eq_zero_lem_802 {u : K} (hu : η.LinearRecurrenceNs u)
    (h : ∀ j, j < η.degree_2 → η.artinGaloisDef_116 (u ^ (j + 1)) = 0) : u = 0 := by
  refine artin_galois_eq_zero_of_finrank_lem_8 (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).prod_mem_lem_156, h j hj, map_zero]

end Frame

end Arithmetic2.CurveReduction
