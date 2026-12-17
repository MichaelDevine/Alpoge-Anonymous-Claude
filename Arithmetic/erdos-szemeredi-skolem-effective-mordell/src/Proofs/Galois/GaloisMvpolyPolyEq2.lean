import Proofs.Galois.GaloisIntermediateFieldSubmodule2

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open Function

section h_step_32288

open Polynomial
open scoped Pointwise

theorem eq_of_ring_hom_finset_lem_2 {B F : Type*} [CommRing B] [CommRing F] [IsDomain F]
    (e e' : B →+* F) (O : Finset B) (x : B) (hx : x ∈ O)
    (h : ∀ n, e ((∏ y ∈ O, (X - C y)).coeff n) = e' ((∏ y ∈ O, (X - C y)).coeff n)) :
    ∃ y ∈ O, e' x = e y := by
  have hm : (∏ y ∈ O, (X - C y)).map e = (∏ y ∈ O, (X - C y)).map e' := by
    ext n
    simp only [Polynomial.coeff_map]
    exact h n
  have h0 : ((∏ y ∈ O, (X - C y)).map e').eval (e' x) = 0 := by
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  rw [← hm, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨y, hy, hy0⟩ := h0
  refine ⟨y, hy, ?_⟩
  simpa [sub_eq_zero] using hy0

theorem coeff_prod_eq_of_ring_hom_lem {B : Type*} [CommRing B] (g : B →+* B) (hg : Injective g)
    (O : Finset B) (hO : ∀ y ∈ O, g y ∈ O) (n : ℕ) :
    g ((∏ y ∈ O, (X - C y)).coeff n) = (∏ y ∈ O, (X - C y)).coeff n := by
  classical
  have h_step_5657 : O.image g = O :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hO y hy)
      (by rw [Finset.card_image_of_injective O hg])
  rw [← Polynomial.coeff_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← Finset.prod_image (f := fun y => X - C y) hg.injOn, h_step_5657]

def ringHomAlgHomSubringDef_2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (S : Subring Ω)
    (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) : S →+* S :=
  (σ.toRingEquiv.toRingHom.comp S.subtype).codRestrict S (fun x => h σ x x.2)

theorem eq_of_alg_hom_subring_lem_2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) (x : S) :
    (ringHomAlgHomSubringDef_2 S h σ x : Ω) = σ x := rfl

theorem of_alg_hom_subring_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ τ : Ω ≃ₐ[L] Ω) :
    (ringHomAlgHomSubringDef_2 S h σ).comp (ringHomAlgHomSubringDef_2 S h τ) =
      ringHomAlgHomSubringDef_2 S h (σ * τ) := by
  ext x
  rfl

theorem ring_hom_eq_of_alg_hom_subring_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) :
    ringHomAlgHomSubringDef_2 S h 1 = RingHom.id S := by
  ext x
  rfl

theorem injective_of_alg_hom_subring_lem {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) :
    Injective (ringHomAlgHomSubringDef_2 S h σ) := fun _ _ hab =>
  Subtype.ext (σ.injective (congrArg Subtype.val hab))

theorem alg_hom_mem_lem_54 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    [Algebra.IsIntegral L Ω] (x : Ω) (Z : Set Ω) : IsOpen {σ : Ω ≃ₐ[L] Ω | σ x ∈ Z} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set (Ω ≃ₐ[L] Ω)), ?_,
    (stabilizer_isOpen_of_isIntegral x).leftCoset σ, ⟨1, one_mem _, mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have h_step_2274 : τ x = x := hτ
  show (σ * τ) x ∈ Z
  rw [AlgEquiv.mul_apply, h_step_2274]
  exact hσ

theorem alg_hom_eq_of_galois_ring_hom_lem_3 {L Ω F : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]
    [Field F] (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F)
    (he : ∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) (t : Finset S) :
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ a ∈ t, e' a = e (ringHomAlgHomSubringDef_2 S h σ a) := by
  classical
  set ρ := ringHomAlgHomSubringDef_2 S h with hρ
  let x : MvPolynomial S S := ∑ a ∈ t, MvPolynomial.X a * MvPolynomial.C a
  let Ψ : (t → S) → MvPolynomial S S := fun w =>
    ∑ b : t, MvPolynomial.X (b : S) * MvPolynomial.C (w b)
  have h_step_29898 : ∀ σ, MvPolynomial.map (ρ σ) x = Ψ (fun b => ρ σ b) := by
    intro σ
    simp only [x, Ψ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    exact (Finset.sum_coe_sort t (fun a => MvPolynomial.X a * MvPolynomial.C (ρ σ a))).symm
  let aux_sym_1032 : Set (MvPolynomial S S) := Set.range fun σ => MvPolynomial.map (ρ σ) x
  have hfin : aux_sym_1032.Finite := by
    let W : Set (t → S) := {w | ∀ a : t, (w a : Ω) ∈ (minpoly L ((a : S) : Ω)).rootSet Ω}
    have hpi : (Set.univ.pi fun a : t => (minpoly L ((a : S) : Ω)).rootSet Ω).Finite :=
      Set.Finite.pi (fun a => Polynomial.rootSet_finite _ _)
    have hinj : Injective fun (w : t → S) (a : t) => (w a : Ω) := fun w w' hw =>
      funext fun a => Subtype.ext (congrFun hw a)
    have hW : W.Finite :=
      (hpi.preimage hinj.injOn).subset (fun w hw a _ => hw a)
    refine (hW.image Ψ).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨fun b => ρ σ b, fun a => ?_, (h_step_29898 σ).symm⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [hρ, eq_of_alg_hom_subring_lem_2, ← AlgEquiv.coe_toAlgHom,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let O := hfin.toFinset
  have h_step_30374 : x ∈ O := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, by simp only [hρ, ring_hom_eq_of_alg_hom_subring_lem, MvPolynomial.map_id]⟩
  have hO : ∀ σ, ∀ y ∈ O, MvPolynomial.map (ρ σ) y ∈ O := by
    intro σ y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨τ, rfl⟩ := hy
    exact ⟨σ * τ, by simp only [hρ, MvPolynomial.map_map, of_alg_hom_subring_lem]⟩
  obtain ⟨y, hy, hxy⟩ := eq_of_ring_hom_finset_lem_2 (MvPolynomial.map e) (MvPolynomial.map e') O x h_step_30374
    (by
      intro n
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      set d := ((∏ y ∈ O, (X - C y)).coeff n).coeff m
      have hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ (d : Ω) = d := by
        intro σ
        have := congrArg (fun p : MvPolynomial S S => p.coeff m)
          (coeff_prod_eq_of_ring_hom_lem (MvPolynomial.map (ρ σ))
          (MvPolynomial.map_injective _ (injective_of_alg_hom_subring_lem S h σ)) O (hO σ) n)
        simp only [MvPolynomial.coeff_map] at this
        exact congrArg Subtype.val this
      obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (d : Ω)).2 hfix
      exact he d c hc.symm)
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨σ, rfl⟩ := hy
  refine ⟨σ, fun a ha => ?_⟩
  have := congrArg (MvPolynomial.eval fun b => if b = a then (1 : F) else 0) hxy
  simpa [x, map_sum, MvPolynomial.map_X, MvPolynomial.map_C, ha] using this

end h_step_32288

theorem aux_lem_16653 : AuxNs446 := by
  intro L Ω F _ _ _ _ _ S h e e' he
  classical
  let aux_sym_8737 : S → Set (Ω ≃ₐ[L] Ω) := fun a => {σ | e' a = e (ringHomAlgHomSubringDef_2 S h σ a)}
  have hC : ∀ a, IsClosed (aux_sym_8737 a) := by
    intro a
    have h_step_12015 : aux_sym_8737 a = {σ : Ω ≃ₐ[L] Ω | σ (a : Ω) ∈ {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}} := by
      ext σ
      exact ⟨fun hσ => ⟨_, hσ⟩, fun ⟨_, hσ⟩ => hσ⟩
    rw [h_step_12015, ← isOpen_compl_iff]
    exact alg_hom_mem_lem_54 (L := L) (a : Ω) {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}ᶜ
  by_contra aux_sym_8036
  have hdis : Disjoint (Set.univ : Set (Ω ≃ₐ[L] Ω)) (⋂ a, aux_sym_8737 a) := by
    rw [Set.disjoint_left]
    intro σ _ hσ
    exact aux_sym_8036 ⟨σ, fun x => Set.mem_iInter.1 hσ x⟩
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed aux_sym_8737 hC hdis
  obtain ⟨σ, hσ⟩ := alg_hom_eq_of_galois_ring_hom_lem_3 S h e e' he u
  exact Set.disjoint_left.1 hu (Set.mem_univ σ) (Set.mem_iInter₂.2 fun a ha => hσ a ha)

end aux_sym_5167.aux_sym_6953.aux_sym_8254
