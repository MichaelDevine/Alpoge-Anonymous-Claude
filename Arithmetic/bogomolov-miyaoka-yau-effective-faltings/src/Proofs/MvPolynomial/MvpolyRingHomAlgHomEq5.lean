module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735
open MvPolynomial

theorem eq_of_mvpoly_ring_hom_lem_19 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mvpolyAlgHomAevalDef (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem aeval_eval_eq_of_mvpoly_lem_19 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x f = (mvpolyAlgHomAevalDef γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : aux_sym_636 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvpolyAlgHomAevalDef γ ι).toRingHom := by
    apply eq_of_mvpoly_ring_hom_lem_19
    intro i
    cases i <;> simp [aux_sym_636, mvpolyAlgHomAevalDef]
  exact RingHom.congr_fun h f

theorem aux_lem_29021 : auxDef_8132 := by
  unfold auxDef_8132
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_step_32556 f hf
  set F := mvpolyAlgHomAevalDef γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply eq_of_mvpoly_ring_hom_lem_19
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← aeval_eval_eq_of_mvpoly_lem_19]
    exact hf
  have aux_sym_5060 : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) aux_sym_5060
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [aeval_eval_eq_of_mvpoly_lem_19, eval₂_eq_eval_map, ← hF]
  have aux_sym_6647 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_step_32556 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [aux_sym_6647, map_zero]

end aux_sym_5167.V.AuxNs6735
