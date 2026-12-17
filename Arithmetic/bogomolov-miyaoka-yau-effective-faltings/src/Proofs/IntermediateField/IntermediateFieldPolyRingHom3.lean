import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module
open scoped NNReal

namespace IntermediateFieldPolyNs12

theorem of_alg_hom_lem_216 {R S Ω : Type} [Field R] [Field S] [Field Ω] [Algebra R Ω] [Algebra S Ω]
    (h : ∀ c, algebraMap R Ω c ∈ Set.range (algebraMap S Ω)) {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨p, p0, hp⟩ := ha
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S Ω)
    (p.map (algebraMap R Ω))).2 fun n => by rw [Polynomial.coeff_map]; exact h _)
  refine ⟨q, fun c => Polynomial.map_ne_zero (f := algebraMap R Ω) p0 (by rw [← hq, c, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, hp]

theorem aux_sym_8302 {Ω : Type} (p : Ω → Prop) [DecidablePred p] (u : Ω → ℝ≥0) {A : Finset Ω} (h : ∀ a ∈ A, p a) :
    size (fun a : Subtype p => u a.1) (A.subtype p) = size u A :=
  le_antisymm (aux_lem_23.2 ⟨aux_le_lem_10575 _ _, fun _ ha => aux_le_lem_131 u (Finset.mem_subtype.1 ha)⟩)
    (aux_lem_23.2 ⟨aux_le_lem_10575 _ _, fun a ha =>
      aux_le_lem_131 (fun a : Subtype p => u a.1) (i := ⟨a, h a ha⟩) (Finset.mem_subtype.2 ha)⟩)

theorem aux_sym_383 {M Ω Ω' : Type} [Field M] [Field Ω] [Field Ω'] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [IsAlgClosed Ω']
    (i : M →+* Ω') : ∃ j : Ω →+* Ω', ∀ a, j (algebraMap M Ω a) = i a :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : Ω →ₐ[M] Ω').toRingHom, (IsAlgClosed.lift : Ω →ₐ[M] Ω').commutes⟩

end IntermediateFieldPolyNs12

open IntermediateFieldPolyNs12 in
theorem aux_decl_1000 : auxDef_1311 := by
  classical
  intro hA hI k Ω _ _ _ _ _ P N H Z ε hε hH h
  let F := algebraicClosure k Ω
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let M := adjoin F ((P ∪ N ∪ H ∪ Z : Finset Ω) : Set Ω)
  have aux_sym_8069 : ∀ a ∈ P, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have aux_sym_1412 : ∀ a ∈ N, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have aux_sym_9827 : ∀ a ∈ H, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have mZ : ∀ a ∈ Z, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have alg : ∀ a : Ω, IsAlgebraic (adjoin F ((H.subtype (· ∈ M) : Finset M) : Set M)) a := fun a =>
    of_alg_hom_lem_216 (R := adjoin k (H : Set Ω)) (fun c => adjoin_le_subfield (K := RingHom.fieldRange _) k _
      (by rintro _ ⟨c, rfl⟩; exact ⟨algebraMap F _ (algebraMap k F c), rfl⟩)
      (fun a ha => ⟨⟨⟨a, aux_sym_9827 a ha⟩, subset_adjoin _ _ (Finset.mem_subtype.2 ha)⟩, rfl⟩) c.2) (hH.1 a)
  have : Algebra.IsAlgebraic M Ω := ⟨fun a => of_alg_hom_lem_216 (fun c => ⟨c.1, rfl⟩) (alg a)⟩
  have fg : (⊤ : IntermediateField F M).FG := by
    refine ⟨(P ∪ N ∪ H ∪ Z).subtype (· ∈ M), map_injective M.val ?_⟩
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine congrArg _ (Set.ext fun a => ⟨?_, fun ha => ⟨⟨a, subset_adjoin _ _ ha⟩, Finset.mem_subtype.2 ha, rfl⟩⟩)
    rintro ⟨b, hb, rfl⟩
    exact Finset.mem_subtype.1 hb
  obtain ⟨n, f, aux_sym_1305, hf⟩ := hI F M fg (P.subtype _) (N.subtype _) (H.subtype _) (Z.subtype _) ε hε
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap M Ω).injective).1 (alg a.1)⟩ (by
      rintro _ ⟨L, Ω', _, _, _, t, i, hb, hi, rfl⟩
      have := hb.closed
      obtain ⟨j, hj⟩ := aux_sym_383 (Ω := Ω) i
      have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) → ht L t i (A.subtype (· ∈ M)) = ht L t j A := fun A hA =>
        congrArg aux_sym_181 (funext fun b => by
          rw [← aux_sym_8302 (· ∈ M) _ hA]
          exact congrArg (fun u => Real.log (size u _)) (funext fun a => congrArg b.1 (hj a).symm))
      rw [e _ aux_sym_9827, e _ aux_sym_8069, e _ aux_sym_1412]
      exact h L Ω' t hb _ fun c => (hi (algebraMap k F c)).imp fun l e => (hj _).trans e)
  refine ⟨n, f.1, fun c => aux_sym_1305 (Subtype.ext c), fun v aux_sym_6589 => ?_⟩
  have := hf (v.comap (algebraMap M Ω)) fun c hc =>
    (hA k Ω v aux_sym_6589).2 c.1 (fun e => hc (Subtype.ext e)) (mem_algebraicClosure_iff.1 c.2)
  have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) →
      Real.exp (aux_decl_224 id (A.subtype (· ∈ M)) (v.comap (algebraMap M Ω))) = size v A := fun A hA =>
    (exp_eq_of_valuation_nnreal_lem _ _ _).trans (congrArg _ (aux_sym_8302 (· ∈ M) v hA))
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Real.exp_sub, Real.exp_nsmul, Real.exp_sub, e _ aux_sym_8069, e _ aux_sym_1412, e _ mZ,
    div_pow, le_div_iff₀ (aux_lt_lem_477 _ _), le_div_iff₀ (pow_pos (aux_lt_lem_477 _ _) _), mul_right_comm] at this
  exact_mod_cast this

end aux_sym_5167.AuxNs727.AuxNs266
