module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyNat

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

structure Cone.WittSubspaceNs132 (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  IsMatrixLinearIffPred80 : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.mvpolyPolyIdealDef m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.WittSubspaceNs132.cone_2 {𝒞 : Cone} (E : 𝒞.WittSubspaceNs132) : Cone :=
  { 𝒞 with
    I := E.I
    IsMatrixLinearIffPred80 := E.IsMatrixLinearIffPred80
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    abs_mem_lem_180 := fun α i => E.le (𝒞.abs_mem_lem_180 α i)
    Δ := E.Δ
    weighted_homog_exists_fld := E.homogeneous
    matrix_det_dvd_fld := fun α => (𝒞.matrix_det_dvd_fld α).trans (E.dvd α)
    span := E.span }

def Cone.wittSubspaceDef_918 (𝒞 : Cone) (N : ℤ) : 𝒞.WittSubspaceNs132 where
  I := 𝒞.I
  le := le_rfl
  IsMatrixLinearIffPred80 := 𝒞.IsMatrixLinearIffPred80
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.weighted_homog_exists_fld α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace ExplicitInequalities

theorem witt_prop_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_32 {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : ArtinGaloisNs1088 p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((witt_prop_of_prime_lem_8 k S hN).pow n).mul_right_eq_zero.mp h

theorem witt_subspace_prop_lem_472 {𝒞 : Cone} (E : 𝒞.WittSubspaceNs132) {c : ℕ}
    (h : 𝒞.IsMvpolyPolyNatDegExistsPred12 c) : E.cone_2.IsMvpolyPolyNatDegExistsPred12 c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_440 {𝒞 : Cone} (E : 𝒞.WittSubspaceNs132) {N : ℕ} (hN : 0 < N)
    (h_exists_hyp_278 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.cone_2.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₀) :
    𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have h_dvd_hyp_62 : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have h_step_hyp_18460 : ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
      (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsWittSubspacePropPred52 y → E.cone_2.IsWittSubspacePropPred52 y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (h_exists_hyp_278 G hG).elim fun _ hn =>
      witt_subspace_eq_zero_of_mvpoly_poly_lem_32 (MatrixLinearNs370.AlgClosureLoc6 p) h_dvd_hyp_62 hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((witt_prop_of_prime_lem_8 (MatrixLinearNs370.AlgClosureLoc6 p) S h_dvd_hyp_62).map _).mul hα).pow n)
  obtain ⟨P, IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, h_step_hyp_28838⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => h_step_hyp_18460 _ _ (hx j)
  exact ⟨P, IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, fun S _ _ y hy => h_step_hyp_28838 S y (h_step_hyp_18460 S y hy)⟩

end ExplicitInequalities

end Arithmetic2.AbelianHeights
