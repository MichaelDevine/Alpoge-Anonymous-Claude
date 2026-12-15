import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs742

theorem artin_galois_eq_lem_1664 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : IntermediateField K Ω}
    (γ : Ω ≃ₐ[B] Ω) {a : Ω} (ha : a ∈ B) : γ a = a :=
  γ.commutes ⟨a, ha⟩

def wittSubspaceDef_24 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) : (Ω ≃ₐ[B] Ω) →* (Ω ≃ₐ[A] Ω) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => artin_galois_eq_lem_1664 γ (h a.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem artin_galois_eq_lem_8514 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) (γ : Ω ≃ₐ[B] Ω) (a : Ω) : wittSubspaceDef_24 h γ a = γ a := rfl

theorem schemes_curves_prop_lem_6 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (z : F)
    (hz : ∀ c : Ω, z ≠ algebraMap Ω F c) : Transcendental Ω z := by
  intro ha
  have hi := ha.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact hz c hc.symm

theorem artin_galois_finite_lem_26 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {ι : Type} [Finite ι]
    (N : ι → CoreArithmeticNs172 L t) :
    FiniteDimensional L⟮t⟯ (⨆ i, (N i).1 : IntermediateField L⟮t⟯ Ω) := by
  have : ∀ i, FiniteDimensional L⟮t⟯ (N i).1 := fun i => (N i).2
  exact IntermediateField.finiteDimensional_iSup_of_finite

end ArtinGaloisNs742

theorem ArtinGaloisNs742 : IsMatrixLinearEqPred846 := by
  intro k L Ω F _ _ _ _ _ _ t ht C Φ
  have := ht.closed
  choose core_arithmetic_eq_of_matrix_lem_476 h_step_hyp_24042 using C.cont
  refine ⟨?_, ?_⟩
  ·
    let MatrixLinearNs996 : IntermediateField L⟮t⟯ Ω := ⨆ u : Φ, (core_arithmetic_eq_of_matrix_lem_476 u.1).1
    have h0 : FiniteDimensional L⟮t⟯ MatrixLinearNs996 := ArtinGaloisNs742.artin_galois_finite_lem_26 fun u : Φ => core_arithmetic_eq_of_matrix_lem_476 u.1
    have := C.N.2
    let N' : CoreArithmeticNs172 L t := ⟨C.N.1 ⊔ MatrixLinearNs996, IntermediateField.finiteDimensional_sup _ _⟩
    have hle : C.N.1 ≤ N'.1 := le_sup_left
    refine ⟨⟨N', C.X, C.ρ.comp (ArtinGaloisNs742.wittSubspaceDef_24 hle), fun γ c => C.mvpoly_poly_eq_lem_416 _ c, fun γ => C.fix _,
      fun f => ⟨core_arithmetic_eq_of_matrix_lem_476 f, fun γ hγ => h_step_hyp_24042 f _ hγ⟩⟩, rfl, hle, fun γ u hu => ?_⟩
    show C.ρ (ArtinGaloisNs742.wittSubspaceDef_24 hle γ) u = u
    refine h_step_hyp_24042 u _ fun a ha => ?_
    rw [ArtinGaloisNs742.artin_galois_eq_lem_8514]
    refine ArtinGaloisNs742.artin_galois_eq_lem_1664 γ ?_
    exact le_sup_right (a := C.N.1) ((le_iSup (fun u : Φ => (core_arithmetic_eq_of_matrix_lem_476 u.1).1) ⟨u, hu⟩) ha)
  · intro b w z hw
    have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := by
      intro c hc
      have := (hw c).2
      rw [hc, sub_self, map_zero] at this
      exact absurd this (ne_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have matrix_linear_mem_lem_1702 := ArtinGaloisNs742.schemes_curves_prop_lem_6 z hnc
    have hfin : FiniteDimensional Ω⟮z⟯ F := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_748 Ω F z hnc).1
    obtain ⟨n, v, hinj, hlist⟩ := k.val_fld_790 L Ω F b.1 (k.artin_galois_eq_lem_106 ht b) z matrix_linear_mem_lem_1702 hfin
    have hs : ∀ i j : Fin (n + 1), ∃ f : F, i ≠ j → v i f ≠ v j f := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · by_contra hc
        push Not at hc
        exact hij (hinj (Valuation.ext fun f => (hc f).2))
    choose sep hsep using hs
    let S : Finset F :=
      insert z (Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) => sep p.1 p.2)
    refine ⟨⟨⨆ f : S, (core_arithmetic_eq_of_matrix_lem_476 f.1).1, ArtinGaloisNs742.artin_galois_finite_lem_26 fun f : S => core_arithmetic_eq_of_matrix_lem_476 f.1⟩,
      fun γ hγ h_cont_hyp_126 => ?_⟩
    have hfix : ∀ f ∈ S, C.ρ γ f = f := fun f hf =>
      h_step_hyp_24042 f γ fun a ha => hγ a ((le_iSup (fun f : S => (core_arithmetic_eq_of_matrix_lem_476 f.1).1) ⟨f, hf⟩) ha)
    let w' : Valuation F ℝ≥0 := w.comap (C.ρ γ : F →+* F)
    have hg : ArtinGaloisNs1820 b.1 w' z := by
      intro c
      have hz : C.ρ γ z = z := hfix z (Finset.mem_insert_self _ _)
      have hb : b.1 (γ c) = b.1 c := (h_cont_hyp_126 c).symm
      refine ⟨?_, ?_⟩
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [C.mvpoly_poly_eq_lem_416, (hw _).1, hb]
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [map_sub, C.mvpoly_poly_eq_lem_416, hz, (hw _).2, hb]
    obtain ⟨i, hi⟩ := (hlist w').1 hg
    obtain ⟨j, hj⟩ := (hlist w).1 hw
    have hij : i = j := by
      by_contra coeff_ne_zero_of_val_lem
      apply hsep i j coeff_ne_zero_of_val_lem
      rw [hi, hj]
      simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
      rw [hfix]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    intro f
    have := congrArg (fun v : Valuation F ℝ≥0 => v f) (hi.symm.trans (hij ▸ hj))
    simpa [w', Valuation.comap_apply, RingEquiv.coe_toRingHom] using this

end Arithmetic2.Parshin.CoreArithmeticNs12
