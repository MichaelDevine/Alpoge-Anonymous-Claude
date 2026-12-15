module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096
open MvPolynomial

theorem polynomial_rings_eq_of_mvpoly_poly_lem_358 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mvpolyPolyDef_90 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem mvpoly_poly_eq_lem_690 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x f = (mvpolyPolyDef_90 γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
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
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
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
