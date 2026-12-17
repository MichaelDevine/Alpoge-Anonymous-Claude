import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs977

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem aeval_eq_lem_11 (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (aux_sym_378 e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ aux_sym_378 e = l :=
    e.ext fun i => by simp [aux_sym_378]
  exact LinearMap.congr_fun h w

theorem aux_eq_lem_4894 (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => aux_sym_378 e (f k)) (aux_sym_378 f w) = aux_sym_378 e w := by
  have h : (bind₁ (fun k => aux_sym_378 e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ aux_sym_378 f = aux_sym_378 e :=
    f.ext fun k => by simp [aux_sym_378]
  exact LinearMap.congr_fun h w

theorem ne_zero_of_mvpoly_lem_25 (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => aux_sym_378 f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => aux_sym_378 e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [aux_eq_lem_4894] at h1
  simpa [aux_sym_378, bind₁_X_left] using h1

theorem aux_lem_531 {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (aux_lem_531 V ev T γ hT m b hb) (hT c hc)

end AuxNs977

theorem AuxNs977 : auxDef_13276 := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.fld_2584
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : aux_sym_6166 S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨aux_decl_224 K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (aux_sym_2745 Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (aux_sym_2745 Ω (ℓ k) : K)) (bind₁ (fun i => aux_sym_378 f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply AuxNs977.ne_zero_of_mvpoly_lem_25 e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (aux_sym_2745 Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => aux_sym_2745 Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (aux_sym_2745 Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (aux_sym_2745 Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have aux_sym_6075 : (fun k => l (f k)) = fun k => (aux_sym_2745 Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have aux_sym_398 : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← aux_sym_6075, aeval_bind₁] at hℓ
    simpa only [AuxNs977.aeval_eq_lem_11] using hℓ
  refine aux_iff_lem_1130.mpr ⟨_, aux_sym_398, fun V hV => ?_⟩
  have hg : ∀ a ∈ aux_sym_378 e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ aux_decl_53 (aux_decl_224 K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [AuxNs977.aeval_eq_lem_11, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (aux_sym_2745 Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ aux_decl_53 (aux_decl_224 K S) V := by
      have := alg_hom_le_of_finset_lem (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    aux_sym_206 (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := aux_le_lem_72 (γ' := aux_decl_53 (aux_decl_224 K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact AuxNs977.aux_lem_531 V _ _ _ hg m a ha) h3
  rw [aux_lem_32305, aux_eq_lem_6359]
  exact h4

end aux_sym_5167.AuxNs6225.AuxNs4727
