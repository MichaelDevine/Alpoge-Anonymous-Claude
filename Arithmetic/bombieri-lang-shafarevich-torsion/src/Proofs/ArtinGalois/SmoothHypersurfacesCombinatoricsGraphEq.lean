import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace SmoothHypersurfaces

namespace ArtinGaloisNs256

theorem combinatorics_graph_eq_lem_462 (up : ArtinGaloisStruct228) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : ArtinGaloisNs30 A) : ArtinGaloisNs30 B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def MatrixLinearNs2216 (K : Type) [Field K] : Prop := ArtinGaloisNs30 K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem matrix_linear_eq_lem_192 (up : ArtinGaloisStruct228) (st : ArtinGaloisStruct78) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : MatrixLinearNs2216 k) :
    MatrixLinearNs2216 k⟮x⟯ := by
  obtain ⟨matrix_linear_le_lem_2338, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ matrix_linear_le_lem_2338, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨combinatorics_graph_eq_lem_462 up e.toAlgHom.toRingHom e.surjective (st k matrix_linear_le_lem_2338), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end ArtinGaloisNs256

theorem artin_galois_eq_lem_6360 : IsArtinGaloisEqPred380 → ArtinGaloisStruct228 → ArtinGaloisStruct78 → ArtinGaloisStruct560 := by
  intro q up st K _ _ fg
  have h : ArtinGaloisNs256.MatrixLinearNs2216 (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => ArtinGaloisNs256.MatrixLinearNs2216 L) ?_ (fun L x h => ArtinGaloisNs256.matrix_linear_eq_lem_192 up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨ArtinGaloisNs256.combinatorics_graph_eq_lem_462 up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact ArtinGaloisNs256.combinatorics_graph_eq_lem_462 up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end SmoothHypersurfaces
