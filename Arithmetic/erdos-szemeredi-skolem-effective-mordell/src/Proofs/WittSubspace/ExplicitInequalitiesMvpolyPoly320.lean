module

public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def mvpolyPolyDef_320 (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem weighted_homog_prop_lem_20 (c : 𝒞.θ → k) :
    (mvpolyPolyDef_320 c).IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.mvpolyPolyIdealDef (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.mvpolyPolyIdealDef (.inl a))
    rw [zero_add] at h
    exact h

private theorem sum_eq_lem_678 {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (mvpolyPolyDef_320 c) = ∑ a, c a • z (.inl a) := by
  simp [mvpolyPolyDef_320, Algebra.smul_def]

theorem witt_subspace_eq_lem_1504 : IsWittSubspaceEqPred944 := by
  intro h_eventually_hyp_156 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := h_eventually_hyp_156 k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (IsWittSubspaceLtPred 𝒞) (mvpolyPolyDef_320 c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [coeff_eq_of_mvpoly_poly_lem_150, sum_eq_lem_678]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((weighted_homog_eq_of_mvpoly_poly_lem_14 p
      (weighted_homog_prop_lem_20 c)).pow m).mul (hP.homogeneous f)
  · exact (witt_subspace_le_of_mvpoly_poly_lem_62
      (by simpa using (weighted_homog_eq_of_mvpoly_poly_lem _).pow m) _).trans
      (hP.discr_log_abs_le_lem_54 f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, coeff_eq_of_witt_lem_92 ht, hP.scale S y hy f t ht]

end Arithmetic2.AbelianHeights.ExplicitInequalities
