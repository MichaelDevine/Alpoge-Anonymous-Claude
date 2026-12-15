import Proofs.WittSubspace.VAbelianHeights36Part2

section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def primePrimeDef {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def mvpolyPolyDef_278 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMvpolyPolyPropPred4 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → mvpolyPolyDef_1352 c x ϑ a = 0 → ∀ k, abelianHeightsDef_36 c x (a.coeff k) = 0

def ArtinGaloisStruct378 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    MatrixLinearNs402 (primePrimeDef c) c' → ∀ f, abelianHeightsDef_36 c x f = 0 → abelianHeightsDef_36 c' x' f = 0

def IsMvpolyPolyEqZeroPred8 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMvpolyPolyPropPred4 c x ϑ W →
  mvpolyPolyDef_1352 c x ϑ W = 0 → (∀ f, abelianHeightsDef_36 c x dl * v f = mvpolyPolyDef_1352 c x ϑ (el f)) →
  (∀ f, abelianHeightsDef_36 c x f = 0 → abelianHeightsDef_36 c' x' f = 0) → IsUnit (abelianHeightsDef_36 c' x' dl) → mvpolyPolyDef_1352 c' x' Θ W = 0 →
  (∀ f, abelianHeightsDef_36 c' x' dl * v' f = mvpolyPolyDef_1352 c' x' Θ (el f)) →
    MatrixLinearNs402 (primePrimeDef (mvpolyPolyDef_278 c x ϑ v)) (mvpolyPolyDef_278 c' x' Θ v')

end Arithmetic2.V.ArtinGaloisNs3096

end

end

section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial

theorem polynomial_rings_eq_of_mvpoly_poly_lem_358 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mvpolyPolyDef_90 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem mvpoly_poly_eq_lem_690 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x f = (mvpolyPolyDef_90 γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : abelianHeightsDef_36 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvpolyPolyDef_90 γ ι).toRingHom := by
    apply polynomial_rings_eq_of_mvpoly_poly_lem_358
    intro i
    cases i <;> simp [abelianHeightsDef_36, mvpolyPolyDef_90]
  exact RingHom.congr_fun h f

theorem polynomial_rings_eq_lem_6494 : ArtinGaloisStruct378 := by
  unfold ArtinGaloisStruct378
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_exists_hyp_278 f hf
  set F := mvpolyPolyDef_90 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply polynomial_rings_eq_of_mvpoly_poly_lem_358
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← mvpoly_poly_eq_lem_690]
    exact hf
  have mvpoly_poly_coeff_eq_lem_106 : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) mvpoly_poly_coeff_eq_lem_106
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [mvpoly_poly_eq_lem_690, eval₂_eq_eval_map, ← hF]
  have witt_subspace_eq_zero_lem_174 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_exists_hyp_278 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [witt_subspace_eq_zero_lem_174, map_zero]

end Arithmetic2.V.ArtinGaloisNs3096

end

end

section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def MatrixLinearNs2056 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, abelianHeightsDef_36 c x dl * v f = mvpolyPolyDef_1352 c x Θ (el f)) →
      abelianHeightsDef_36 c x dl ^ N * aeval (mvpolyPolyDef_278 c x Θ v) g = mvpolyPolyDef_1352 c x Θ a

theorem poly_eq_lem_144 (n : ℤ) : MatrixLinearNs2056 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [mvpolyPolyDef_1352, Polynomial.eval₂_C]; simp [abelianHeightsDef_36]⟩

theorem mvpoly_poly_abs_eq_lem_54 (n : (γ ⊕ ι) ⊕ Option Φ) : MatrixLinearNs2056 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [mvpolyPolyDef_278, mvpolyPolyDef_1352, abelianHeightsDef_36]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [mvpolyPolyDef_278, mvpolyPolyDef_1352]⟩
  · exact ⟨1, el f, fun S _ c x Θ v core_arithmetic_eq_lem_15176 => by simpa [mvpolyPolyDef_278] using core_arithmetic_eq_lem_15176 f⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_852 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : MatrixLinearNs2056 dl el g)
    (hh : MatrixLinearNs2056 dl el h) :
    MatrixLinearNs2056 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 := ha S c x Θ v core_arithmetic_eq_lem_15176
  have h2 := hb S c x Θ v core_arithmetic_eq_lem_15176
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_278 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : MatrixLinearNs2056 dl el g)
    (hh : MatrixLinearNs2056 dl el h) :
    MatrixLinearNs2056 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 := ha S c x Θ v core_arithmetic_eq_lem_15176
  have h2 := hb S c x Θ v core_arithmetic_eq_lem_15176
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem mvpoly_poly_eq_zero_lem_6 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : MatrixLinearNs2056 dl el g :=
  MvPolynomial.induction_on g (poly_eq_lem_144 dl el) (fun _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_852 dl el)
    (fun _ n hp => polynomial_rings_prop_of_mvpoly_poly_lem_278 dl el hp (mvpoly_poly_abs_eq_lem_54 dl el n))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_176 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : mvpolyPolyDef_1352 c x Θ W = 0) :
    mvpolyPolyDef_1352 c x Θ (a %ₘ W) = mvpolyPolyDef_1352 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_50 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, abelianHeightsDef_36 c x (r.coeff k) = 0) :
        mvpolyPolyDef_1352 c x Θ r = 0 := by
  have mvpoly_poly_coeff_eq_lem_106 : r.map (abelianHeightsDef_36 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [mvpolyPolyDef_1352, ← Polynomial.eval_map, mvpoly_poly_coeff_eq_lem_106, Polynomial.eval_zero]

theorem polynomial_rings_eq_lem_5468 : IsMvpolyPolyEqZeroPred8 := by
  unfold IsMvpolyPolyEqZeroPred8 MatrixLinearNs402
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW artin_galois_exists_of_submodule_matrix_lem val_fld_2606 core_arithmetic_eq_lem_15176 hrel hunit hΘ hv' g hg
  rw [primePrimeDef, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvpoly_poly_eq_zero_lem_6 dl el g
  have hK := ha K c x ϑ v core_arithmetic_eq_lem_15176
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : mvpolyPolyDef_1352 c x ϑ (a %ₘ W) = 0 := (polynomial_rings_eq_of_mvpoly_poly_lem_176 c x ϑ a W val_fld_2606).trans hK.symm
  have h_step_hyp_40776 := artin_galois_exists_of_submodule_matrix_lem (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : mvpolyPolyDef_1352 c' x' Θ (a %ₘ W) = 0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_50 c' x' Θ _ fun k => hrel _ (h_step_hyp_40776 k)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_176 c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end Arithmetic2.V.ArtinGaloisNs3096

end

end
