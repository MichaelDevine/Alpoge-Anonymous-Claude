module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceMem
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq7

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance h_step_11458 (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem AuxNs19.pow {u : K} (hu : η.AuxNs19 u) (k : ℕ) : η.AuxNs19 (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem aeval_eq_of_poly_lem_6 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem aeval_injective_lem_2 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (aeval_eq_of_poly_lem_6 Q).symm

omit [CharZero F] in
private theorem aux_eq_zero_lem_2089 : η.aux_sym_131 0 = 0 := by
  simpa using aeval_eq_of_poly_lem_67 (η := η) (0 : F[X])

omit [CharZero F] in
private theorem aux_eq_lem_15589 : η.aux_sym_131 1 = 1 := by
  simpa using aeval_eq_of_poly_lem_67 (η := η) (1 : F[X])

private theorem coeff_eq_lem_191 (u : K) (j : ℕ) :
    (η.polyFinsetCoeffDef u).coeff j = η.aux_sym_131 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [polyFinsetCoeffDef, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), aux_eq_zero_lem_2089]

private theorem coeff_eq_lem_62 (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.aux_sym_327 = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem coeff_of_subring_lem (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (coeff_lem_72 hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem AuxNs19.coeff_lem_37 {u : K} (hu : η.AuxNs19 u) (j : ℕ) :
    η.AuxNs19 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  coeff_of_subring_lem (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem AuxNs19.aeval_lem_73 {u : K} (hu : η.AuxNs19 u) :
    (η.polyFinsetCoeffDef u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, coeff_eq_lem_191]
  exact aeval_eq_lem_32 (hu.coeff_lem_37 j)

theorem poly_eq_lem_191 (u : K) : (η.polyFinsetCoeffDef u).natDegree = η.aux_sym_327 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [coeff_eq_lem_191, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), aux_eq_zero_lem_2089]
  · rw [coeff_eq_lem_191, coeff_eq_lem_62, aux_eq_lem_15589]
    exact one_ne_zero

theorem poly_lem_139 (u : K) : (η.polyFinsetCoeffDef u).Monic := by
  rw [Monic, leadingCoeff, poly_eq_lem_191, coeff_eq_lem_191, coeff_eq_lem_62, aux_eq_lem_15589]

theorem AuxNs19.aux_eq_zero_lem_331 {u : K} (hu : η.AuxNs19 u) : aevalAeval η.T u (η.polyFinsetCoeffDef u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have aux_sym_5060 : (η.polyFinsetCoeffDef u).map (aeval (R := F) η.T).toRingHom =
      ((η.polyFinsetCoeffDef u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.polyFinsetCoeffDef u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [aux_sym_5060, aeval_map_algebraMap,
    hu.aeval_lem_73, Algebra.aeval_self_charpoly_lmul]

theorem AuxNs314.poly_coeff_le_lem_28 {D : ℕ} {u : K} (hu : η.AuxNs314 D u) (j : ℕ) :
    ((η.polyFinsetCoeffDef u).coeff j).natDegree ≤ (η.aux_sym_327 - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with h_step_12036
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.aux_sym_327 - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := coeff_of_subring_lem _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [finrank_coeff_lem] at h
  rw [coeff_eq_lem_191]
  apply poly_le_of_aeval_lem_6 (η := η)
  rw [aeval_eq_of_poly_lem_6, aeval_eq_lem_32 (hr.coeff_lem_37 j)]
  refine ⟨hr.coeff_lem_37 j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem AuxNs19.poly_finset_mem_lem_10 {u : K} (hu : η.AuxNs19 u) {j : ℕ} (hj : j ≤ η.aux_sym_327) :
    ∑ i ∈ Finset.range j, (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - i) * η.polyTraceDef (u ^ (j - i)) =
      -(j : F[X]) * (η.polyFinsetCoeffDef u).coeff (η.aux_sym_327 - j) := by
  apply aeval_injective_lem_2 (η := η)
  unfold aux_sym_327 at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, coeff_eq_lem_191, aeval_eq_lem_32 (hu.coeff_lem_37 _),
    ← trace_finrank_mem_lem (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, coeff_eq_lem_191, aeval_eq_lem_32 (hu.coeff_lem_37 _), ← (hu.pow _).aux_sym_4869]

theorem AuxNs19.aux_lem_503 {u : K} (hu : η.AuxNs19 u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.aux_sym_327 * aeval (AdjoinSimple.gen F η.T) ((η.polyFinsetCoeffDef u).coeff 0) := by
  rw [coeff_eq_lem_191, aeval_eq_lem_32 (hu.coeff_lem_37 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem AuxNs19.coeff_eq_lem_73 {u : K} (hu : η.AuxNs19 u) (c : F) (j : ℕ) :
    (η.polyFinsetCoeffDef (c • u)).coeff j = c ^ (η.aux_sym_327 - j) • (η.polyFinsetCoeffDef u).coeff j := by
  have hcu : η.AuxNs19 (c • u) := IsIntegral.smul c hu
  apply aeval_injective_lem_2 (η := η)
  rw [coeff_eq_lem_191, coeff_eq_lem_191, aeval_eq_lem_32 (hcu.coeff_lem_37 j), ← algebraMap_smul F⟮η.T⟯ c u,
    finrank_coeff_lem, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), aeval_eq_lem_32 (hu.coeff_lem_37 j),
    Algebra.smul_def, map_pow]
  rfl

theorem AuxNs19.aux_eq_zero_lem_1738 {u : K} (hu : η.AuxNs19 u)
    (h : ∀ j, j < η.aux_sym_327 → η.polyTraceDef (u ^ (j + 1)) = 0) : u = 0 := by
  refine eq_zero_of_trace_finrank_lem_2 (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).aux_sym_4869, h j hj, map_zero]

end Frame

end aux_sym_5167.aux_sym_3096
