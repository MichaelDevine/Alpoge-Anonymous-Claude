module
public import Proofs.Derivation.DerivationMvpolyMatrixEq24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417.AuxNs4726.Field
open MvPolynomial aux_sym_5167.V.AuxNs417.AuxNs4726.Derivation aux_sym_5167.V.AuxNs417.AuxNs4726.AuxNs386

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure AuxNs4142 (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  fld_511 : S.auxDef_12805 lead
  minimal : p ∈ ((mvpolyIdealDef_34 S) lead).minimalPrimes
  det_fld : (mvpolyMatrixDef_19 S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  aux_sym_4111 : ringHomDef_67 f

namespace AuxNs4142
variable (hc : AuxNs4142 S lead p f)
include hc

theorem eq_zero_of_mvpoly_lem {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (mvpolyIdealDef_34 S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem aux_eq_zero_lem_1782 (i : S.ν) : f ((mvpolyAlgHomDef_24 S) i) = 0 :=
  hc.eq_zero_of_mvpoly_lem (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem aux_eq_lem_15235 (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.eq_zero_of_mvpoly_lem (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem det_ne_zero_lem_55 : f (mvpolyMatrixDef_19 S).det ≠ 0 := fun h => hc.det_fld ((hc.ker _).1 h)

def aux_decl_207 (t : S.aux_sym_311 lead) : Derivation ℚ K K :=
  (f (mvpolyMatrixDef_19 S).det)⁻¹ • derivationLinearMapRingHomDef_4 ((derivationMvpolySumDef S) t.1) hc.aux_sym_4111 fun r hr => (hc.ker _).2
    (mem_of_derivation_ideal_lem_20 _ ((aux_mem_lem_1611 S) lead hc.fld_511 t) hc.minimal ((hc.ker r).1 hr))

theorem aux_eq_lem_3912 (t : S.aux_sym_311 lead) (s : S.σ) : hc.aux_decl_207 t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [aux_decl_207, Derivation.smul_apply, aux_eq_lem_10096, aux_eq_lem_13646, mvpolyMatrixDetDef_22, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.det_ne_zero_lem_55]
  · simp [h, Ne.symm h]

theorem aux_eq_zero_lem_433 (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have aux_sym_6589 : Matrix.mulVec (f.mapMatrix (mvpolyMatrixDef_19 S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.aux_eq_zero_lem_1782 i)
    rw [map_zero, aeval_eq_of_mvpoly_ring_hom_lem_5 f ((mvpolyAlgHomDef_24 S) i), aeval_eq_of_derivation_lem_3, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpolyMatrixDef_19, Matrix.of_apply, aeval_eq_of_mvpoly_ring_hom_lem_5 f]
  have aux_sym_6395 : (f.mapMatrix (mvpolyMatrixDef_19 S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.det_ne_zero_lem_55
  have aux_sym_3246 : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589) j
  refine eq_zero_of_derivation_lem_91 hc.aux_sym_4111 E fun r => ?_
  rw [aeval_eq_of_mvpoly_ring_hom_lem_5 f r, aeval_eq_of_derivation_lem_3]
  simp [aux_sym_3246]

omit hc in
abbrev auxDef_11058 (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.aux_sym_311 lead)) ≃ S.aux_sym_311 lead :=
  (Fintype.equivFin _).symm

theorem lin_indep_lem_44 :
    LinearIndependent K fun j => hc.aux_decl_207 (auxDef_11058 S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (auxDef_11058 S lead i).1)))) hg
  simp only [sum_eq_of_derivation_lem_10, aux_eq_lem_3912, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((auxDef_11058 S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem submodule_le_lem_5 : ⊤ ≤ Submodule.span K (Set.range fun j => hc.aux_decl_207 (auxDef_11058 S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (auxDef_11058 S lead j).1))) • hc.aux_decl_207 (auxDef_11058 S lead j) := by
    rw [← sub_eq_zero]
    refine hc.aux_eq_zero_lem_433 _ fun s => ?_
    rw [Derivation.sub_apply, sum_eq_of_derivation_lem_10]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.aux_eq_lem_15235 s
      rw [hs] at h1
      simp [h1]
    · simp only [aux_eq_lem_3912]
      rw [Finset.sum_eq_single ((auxDef_11058 S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def aux_decl_851 : Module.Basis (Fin (Fintype.card (S.aux_sym_311 lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.lin_indep_lem_44 hc.submodule_le_lem_5

theorem eq_of_card_lem_15 (j : Fin (Fintype.card (S.aux_sym_311 lead))) :
    hc.aux_decl_851 j = hc.aux_decl_207 (auxDef_11058 S lead j) :=
  Module.Basis.mk_apply _ _ _

end AuxNs4142

abbrev mvpolyRingHomDef_14 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def aux_sym_313 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (mvpolyRingHomDef_14 f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (mvpolyRingHomDef_14 f)).symm i).1)

theorem aux_eq_lem_2049 (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    aux_sym_313 f ((Finite.equivFin (mvpolyRingHomDef_14 f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [aux_sym_313]

namespace AuxNs4142
variable (hc : AuxNs4142 S lead p f)
include hc

theorem intermediate_field_eq_lem_6 : IntermediateField.adjoin ℚ (Set.range (aux_sym_313 f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.aux_sym_4111 y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (aux_sym_313 f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, aux_eq_lem_2049 l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (aux_sym_313 f)) := by
    intro r
    rw [aeval_eq_of_mvpoly_ring_hom_lem_5 f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def aux_sym_352 : aux_sym_4157.Pair where
  K := K
  M := Nat.card (mvpolyRingHomDef_14 f)
  x := aux_sym_313 f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [aux_sym_313]
    · simpa [aux_sym_313] using ((Finite.equivFin (mvpolyRingHomDef_14 f)).symm i).2
  intermediate_field_fld_3 := hc.intermediate_field_eq_lem_6
  n := Fintype.card (S.aux_sym_311 lead)
  aux_sym_1508 := hc.aux_decl_851
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def aux_decl_200 : S.AuxNs400 lead where
  P := hc.aux_sym_352
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (aeval_eq_lem_19 S), ← aeval_eq_of_mvpoly_ring_hom_lem_5 f]
    exact hc.aux_eq_zero_lem_1782 i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (det_aeval_eq_lem_2 S), ← aeval_eq_of_mvpoly_ring_hom_lem_5 f]
    exact hc.det_ne_zero_lem_55
  aux_sym_9662 := hc.aux_eq_lem_15235
  aux_sym_8284 := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (mvpolyRingHomDef_14 f)).symm i).1, ?_⟩) b
    · exact hc.aux_sym_352.x_zero
    · show aux_sym_313 f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (mvpolyRingHomDef_14 f) ⟨l, hl⟩).succ, aux_eq_lem_2049 l hl⟩
  free := auxDef_11058 S lead
  dual := by
    intro j s
    have h := hc.eq_of_card_lem_15 j
    show hc.aux_decl_851 j (f (X (.inl s))) = _
    rw [h]
    exact hc.aux_eq_lem_3912 _ s

theorem alg_hom_eq_lem_17 {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (aeval_eq_of_mvpoly_ring_hom_lem_5 f r).symm
  have aux_sym_5181 : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) aux_sym_5181).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) aux_sym_5181 (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ aux_sym_5181).trans (by simp)

end AuxNs4142

end aux_sym_5167.V.AuxNs417.AuxNs4726.Field
