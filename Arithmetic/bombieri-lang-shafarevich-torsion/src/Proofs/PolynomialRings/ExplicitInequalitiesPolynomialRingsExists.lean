module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem polynomial_rings_exists_lem_516 {𝒞 : Cone} {p : ℕ} (hp : 0 < p)
    {v : ConvexMeasureNs106 𝒞.depth} (core_arithmetic_eq_lem_15176 : 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2 = 0) :
    ∃ y, 𝒞.wt y = 0 ∧ v = IsWittSubspaceLtPred 𝒞 (.inr y) := by
  rcases witt_subspace_exists_lem_136 v with ⟨l | y, rfl⟩ | ⟨m, rfl⟩
  · simp [IsWittSubspaceLtPred, Cone.mvpolyPolyIdealDef] at core_arithmetic_eq_lem_15176
  · exact ⟨y, by simpa [IsWittSubspaceLtPred, Cone.mvpolyPolyIdealDef] using core_arithmetic_eq_lem_15176, rfl⟩
  · simp [IsMvpolyPolyWeightedHomogEqPred2, Cone.mvpolyPolyIdealDef, hp.ne'] at core_arithmetic_eq_lem_15176

theorem polynomial_rings_lt_lem_148 : IsWittSubspaceEqPred746 := by
  classical
  intro h_lt_hyp_276 val_fld_454 𝒞 c ⟨q, hq, hc⟩ p _ k D _ x g w P hx hP
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let matrix_linear_eq_lem_11738 : ConvexMeasureNs106 𝒞.depth → Polynomial ℤ :=
    fun v => Sum.elim (fun _ => 1) (fun y => (q y).map constantCoeff) v.1.1
  let s := (Finset.univ.filter (𝒞.wt · = 0)).image fun y => IsWittSubspaceLtPred 𝒞 (.inr y)
  have hs : ∀ v : ConvexMeasureNs106 𝒞.depth, 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2 = 0 →
      v ∈ s ∧ (matrix_linear_eq_lem_11738 v).Monic ∧ v.1.2 = 0 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨y, hy, rfl⟩ := polynomial_rings_exists_lem_516 hp core_arithmetic_eq_lem_15176
    exact ⟨Finset.mem_image_of_mem _ (by simpa using hy), (hq y hy).1.map _, rfl⟩
  choose P' hhom IsPolyCoeffNatDegLePred6 h_step_hyp_24042 zmodDef_48 using fun f =>
    h_lt_hyp_276 _ k _ (fun v => v.1.2) matrix_linear_eq_lem_11738 s hs w (P f) (hP.homogeneous f)
  have hsum : ∑ v ∈ s, (matrix_linear_eq_lem_11738 v).natDegree ≤ c := by
    simp only [s]
    rw [Finset.sum_image fun _ _ _ _ h => Sum.inr_injective (inj_exists_lem_46 𝒞 h)]
    exact (Finset.sum_le_sum fun y _ => Polynomial.natDegree_map_le).trans hc
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (S : Type) [CommRing S] [Algebra k S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S),
      (∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0) →
        ∀ f, ev k _ y (P' f) = ev k _ y (P f) := by
    intro S _ _ y hy f
    rw [ev]
    refine zmodDef_48 f S _ fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨z, hz, rfl⟩ := polynomial_rings_exists_lem_516 hp core_arithmetic_eq_lem_15176
    exact val_fld_454 𝒞 z (q z) hz (hq z hz).2 S _ hy
  have matrix_linear_exists_lem_288 : ∀ (S : Type) [CommRing S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsWittSubspacePropPred52 y →
      ∀ G ∈ 𝒞.I, aeval (fun l => (y l).coeff 0) G = 0 :=
    fun _ _ _ hy G hG => coeff_eq_zero_of_mvpoly_poly_lem_14 (hy.1 G hG)
  refine ⟨P', ⟨hhom, fun f => (h_step_hyp_24042 f).trans (hP.discr_log_abs_le_lem_54 f), fun j => ?_, ?_, ?_⟩,
    fun f => (IsPolyCoeffNatDegLePred6 f).trans (Nat.add_le_add_left hsum w)⟩
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rwa [matrix_linear_eq_of_mvpoly_poly_lem_12 k (x j) (matrix_linear_exists_lem_288 k _ (hx j))]⟩
  · intro S _ _ y hy f f'
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 S y (matrix_linear_exists_lem_288 S y hy), matrix_linear_eq_of_mvpoly_poly_lem_12 S y (matrix_linear_exists_lem_288 S y hy)]
    exact hP.cross S y hy f f'
  · intro S _ _ y hy f t ht
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 S _ (by simpa only [coeff_eq_of_witt_lem_92 ht] using matrix_linear_exists_lem_288 S y hy), matrix_linear_eq_of_mvpoly_poly_lem_12 S y (matrix_linear_exists_lem_288 S y hy)]
    exact hP.scale S y hy f t ht

end Arithmetic2.AbelianHeights.ExplicitInequalities
