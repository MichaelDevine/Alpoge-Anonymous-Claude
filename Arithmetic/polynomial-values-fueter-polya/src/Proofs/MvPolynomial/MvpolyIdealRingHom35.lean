module
public import Proofs.MvPolynomial.MvpolyIdeal5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs66
open MvPolynomial

namespace AuxNs2104

variable {m k : ℕ}

def mvpolyAlgHomAevalDef_23 (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem eq_of_mvpoly_lem_27 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    mvpolyAlgHomAevalDef_23 P (rename (Fin.castAdd k) f) = f := by
  simp [mvpolyAlgHomAevalDef_23, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem surjective_of_mvpoly_lem (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (mvpolyAlgHomAevalDef_23 P) :=
  fun f => ⟨rename (Fin.castAdd k) f, eq_of_mvpoly_lem_27 P f⟩

theorem ideal_mem_of_mvpoly_lem_7 (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (mvpolyAlgHomAevalDef_23 P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (mvpolyAlgHomAevalDef_23 P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [mvpolyAlgHomAevalDef_23, Fin.append_left]
    · simp only [AlgHom.comp_apply, mvpolyAlgHomAevalDef_23, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem comap_eq_of_mvpoly_ideal_lem (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    mvpolyIdealDef_6 I P = I.comap (mvpolyAlgHomAevalDef_23 P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, eq_of_mvpoly_lem_27] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [mvpolyAlgHomAevalDef_23, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (mvpolyAlgHomAevalDef_23 P f)) + rename (Fin.castAdd k) (mvpolyAlgHomAevalDef_23 P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (ideal_mem_of_mvpoly_lem_7 P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def mvpolyIdealRingHomDef (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ mvpolyIdealDef_6 I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, comap_eq_of_mvpoly_ideal_lem]; rfl :
      mvpolyIdealDef_6 I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (mvpolyAlgHomAevalDef_23 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (surjective_of_mvpoly_lem P)))

end AuxNs2104

open AuxNs2104 in
theorem aux_lem_32254 : AuxNs2104 := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (mvpolyIdealRingHomDef I P)⟩
  rw [comap_eq_of_mvpoly_ideal_lem]
  constructor
  · intro h
    have hs : Function.Surjective
        (mvpolyAlgHomAevalDef_23 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := surjective_of_mvpoly_lem P
    have hk : RingHom.ker (mvpolyAlgHomAevalDef_23 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (mvpolyAlgHomAevalDef_23 P) := fun x hx => by
      have hx' : mvpolyAlgHomAevalDef_23 P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (mvpolyAlgHomAevalDef_23 P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (mvpolyAlgHomAevalDef_23 P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (mvpolyAlgHomAevalDef_23 P) I

end aux_sym_5167.AuxNs6785.AuxNs66
