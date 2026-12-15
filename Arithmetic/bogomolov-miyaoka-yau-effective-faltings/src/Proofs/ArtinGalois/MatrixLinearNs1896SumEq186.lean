import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs336

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem sum_eq_lem_186 (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (matrix_linear_prop_of_mvpoly_poly_lem_16 e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ matrix_linear_prop_of_mvpoly_poly_lem_16 e = l :=
    e.ext fun i => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  exact LinearMap.congr_fun h w

theorem artin_galois_eq_lem_2968 (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => matrix_linear_prop_of_mvpoly_poly_lem_16 e (f k)) (matrix_linear_prop_of_mvpoly_poly_lem_16 f w) = matrix_linear_prop_of_mvpoly_poly_lem_16 e w := by
  have h : (bind₁ (fun k => matrix_linear_prop_of_mvpoly_poly_lem_16 e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ matrix_linear_prop_of_mvpoly_poly_lem_16 f = matrix_linear_prop_of_mvpoly_poly_lem_16 e :=
    f.ext fun k => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  exact LinearMap.congr_fun h w

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_32 (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => matrix_linear_prop_of_mvpoly_poly_lem_16 e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [artin_galois_eq_lem_2968] at h1
  simpa [matrix_linear_prop_of_mvpoly_poly_lem_16, bind₁_X_left] using h1

theorem artin_galois_eq_zero_lem_8 {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (artin_galois_eq_zero_lem_8 V ev T γ hT m b hb) (hT c hc)

end ArtinGaloisNs336

theorem ArtinGaloisNs336 : IsArtinGaloisEqPred2104 := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.val_fld_5836
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : ArtinGaloisMemNs S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨core_arithmetic_eq_lem_154 K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (IsAbelianHeightsLePred24 Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (IsAbelianHeightsLePred24 Ω (ℓ k) : K)) (bind₁ (fun i => matrix_linear_prop_of_mvpoly_poly_lem_16 f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ArtinGaloisNs336.artin_galois_ne_zero_of_mvpoly_poly_lem_32 e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (IsAbelianHeightsLePred24 Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => IsAbelianHeightsLePred24 Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (IsAbelianHeightsLePred24 Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (IsAbelianHeightsLePred24 Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have artin_galois_eq_lem_5610 : (fun k => l (f k)) = fun k => (IsAbelianHeightsLePred24 Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← artin_galois_eq_lem_5610, aeval_bind₁] at hℓ
    simpa only [ArtinGaloisNs336.sum_eq_lem_186] using hℓ
  refine val_ne_zero_lem_58.mpr ⟨_, matrix_linear_eq_of_mvpoly_poly_lem_12, fun V hV => ?_⟩
  have hg : ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [ArtinGaloisNs336.sum_eq_lem_186, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (IsAbelianHeightsLePred24 Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V := by
      have := val_le_lem_96 (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    polynomial_rings_iff_lem_6 (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := val_le_lem (γ' := matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact ArtinGaloisNs336.artin_galois_eq_zero_lem_8 V _ _ _ hg m a ha) h3
  rw [core_arithmetic_le_lem_6606, abs_sum_prod_mem_lem_12]
  exact h4

end Arithmetic2.Parshin.MatrixLinearNs1896
