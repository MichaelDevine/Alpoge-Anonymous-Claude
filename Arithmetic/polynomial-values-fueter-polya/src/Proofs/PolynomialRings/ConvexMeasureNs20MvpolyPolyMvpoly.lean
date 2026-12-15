module
public import Proofs.PolynomialRings.ConvexMeasureNs20MvpolyPolyIdealPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
open MvPolynomial

namespace PolynomialRingsNs670

variable {m k : ℕ}

def mvpolyPolyMvpolyDef_278 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_146 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    mvpolyPolyMvpolyDef_278 P (rename (Fin.castAdd k) f) = f := by
  simp [mvpolyPolyMvpolyDef_278, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem surj_prop_of_mvpoly_poly_lem (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (mvpolyPolyMvpolyDef_278 P) :=
  fun f => ⟨rename (Fin.castAdd k) f, polynomial_rings_eq_of_mvpoly_poly_lem_146 P f⟩

theorem ideal_mem_of_mvpoly_poly_lem_46 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (mvpolyPolyMvpolyDef_278 P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (mvpolyPolyMvpolyDef_278 P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [mvpolyPolyMvpolyDef_278, Fin.append_left]
    · simp only [AlgHom.comp_apply, mvpolyPolyMvpolyDef_278, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_520 (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    mvpolyPolyIdealDef_22 I P = I.comap (mvpolyPolyMvpolyDef_278 P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, polynomial_rings_eq_of_mvpoly_poly_lem_146] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [mvpolyPolyMvpolyDef_278, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (mvpolyPolyMvpolyDef_278 P f)) + rename (Fin.castAdd k) (mvpolyPolyMvpolyDef_278 P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (ideal_mem_of_mvpoly_poly_lem_46 P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def mvpolyPolyMvpolyDef_8 (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ mvpolyPolyIdealDef_22 I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, polynomial_rings_eq_of_mvpoly_poly_lem_520]; rfl :
      mvpolyPolyIdealDef_22 I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (mvpolyPolyMvpolyDef_278 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (surj_prop_of_mvpoly_poly_lem P)))

end PolynomialRingsNs670

open PolynomialRingsNs670 in
theorem mvpoly_poly_surj_eq_lem_6 : PolynomialRingsNs670 := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (mvpolyPolyMvpolyDef_8 I P)⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_520]
  constructor
  · intro h
    have hs : Function.Surjective
        (mvpolyPolyMvpolyDef_278 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := surj_prop_of_mvpoly_poly_lem P
    have hk : RingHom.ker (mvpolyPolyMvpolyDef_278 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (mvpolyPolyMvpolyDef_278 P) := fun x hx => by
      have hx' : mvpolyPolyMvpolyDef_278 P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (mvpolyPolyMvpolyDef_278 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (mvpolyPolyMvpolyDef_278 P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (mvpolyPolyMvpolyDef_278 P) I

end Arithmetic2.TorusFourierNs28.ConvexMeasureNs20
