import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.C.MatrixLinearNs2768

theorem ArtinGaloisStruct2 {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ z : Fin n → R, IsTranscendenceBasis k z := by
  obtain ⟨ι, z, b⟩ := exists_isTranscendenceBasis' k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  exact ⟨z ∘ e.symm, b.comp_equiv e.symm⟩

variable {N d : ℕ} {K L J : Type} [Field K] [Field L]

theorem ideal_prime_eq_zero_lem (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N L) (h : ∀ j α, (G j).coeff α ∈ Set.range φ) (hG : ∀ j, (G j).IsHomogeneous d) :
    ∃ G₀ : J → CombinatoricsGraphNs8 N K, complexAnalyticDef_134 φ G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d := by
  have : ∀ j, G j ∈ Set.range (map φ) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j α
  choose G₀ e using this
  exact ⟨G₀, _root_.funext e, fun j => IsHomogeneous.of_map φ.injective (e j ▸ hG j)⟩

theorem card_abs_prod_le_lem [Fintype J] (fb : IsIdealCoeffSumExistsPred) (gb : IsDerivSumIffPred) (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N K) (h : (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))).IsPrime) :
    (IsAbsExistsPred10 (gen G)).IsPrime := by
  let _ := φ.toAlgebra
  rw [((gb N K J G).2.2.2 L φ).1] at h
  have h1 : ((IsAbsExistsPred10 (gen G)).map (map (algebraMap K L))).IsPrime := (fb N K L _).2.1 ▸ h
  rw [← (fb N K L (IsAbsExistsPred10 (gen G))).1]
  exact Ideal.comap_isPrime _ _

theorem matrix_det_ne_zero_of_lin_indep_lem_4 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B') (G : J → CombinatoricsGraphNs8 N A) :
    complexAnalyticDef_134 g (complexAnalyticDef_134 f G) = complexAnalyticDef_134 (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem lin_indep_exists_lem [CharZero K] [Fintype J] (convexMeasureDef_320 : IsMatrixLinearEqPred1886) {n a b : ℕ} (φ : K →+* L) (G : J → CombinatoricsGraphNs8 N K)
    (hG : ∀ j, (G j).IsHomogeneous d) (h : IsMatrixLinearExistsPred82 n d a b (complexAnalyticDef_134 φ G)) : IsMatrixLinearExistsPred82 n d a b G := by
  obtain ⟨u, u0, hu⟩ := convexMeasureDef_320 N n d a b K K J G hG
  have h1 := hu L φ ((map_ne_zero φ).2 u0) h
  rwa [show complexAnalyticDef_134 (algebraMap K K) G = G from _root_.funext fun j => map_id (G j)] at h1

theorem lift [Algebra K ℂ] : ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K _) = algebraMap K ℂ :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩

end ProjectiveVarieties.C.MatrixLinearNs2768
