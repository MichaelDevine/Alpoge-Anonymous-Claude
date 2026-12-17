module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial

namespace aux_sym_280

theorem eq_of_ring_hom_lem_6 {S : Type*} [Semiring S] {g h : aux_sym_3199 →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev ringHomDef_141 : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def ringHomAlgHomEvalDef (α β : AdjoinRoot g) : aux_sym_3199 →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap aux_sym_3199 E).comp (algebraMap ℚ aux_sym_3199))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem aux_eq_lem_5791 (α β : AdjoinRoot g) (m : aux_sym_3199) :
    (ringHomAlgHomEvalDef g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (ringHomDef_141 g).comp (ringHomAlgHomEvalDef g α β) = (AdjoinRoot.of g).comp (algebraMap aux_sym_3199 E) :=
    eq_of_ring_hom_lem_6 (by simp [ringHomAlgHomEvalDef, ι]) (by simp [ringHomAlgHomEvalDef, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem aux_lem_22154 (α β : AdjoinRoot g) (m : nonZeroDivisors aux_sym_3199) :
    IsUnit (ringHomAlgHomEvalDef g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, aux_eq_lem_5791, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def localizationRingHomDef_3 (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors aux_sym_3199) (aux_lem_22154 g α β)

theorem aux_eq_lem_9151 (α β : AdjoinRoot g) (e : E) : (localizationRingHomDef_3 g α β e).fst = AdjoinRoot.of g e := by
  have : (ringHomDef_141 g).comp (localizationRingHomDef_3 g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors aux_sym_3199) (RingHom.ext fun m => by
      simp [localizationRingHomDef_3, IsLocalization.lift_eq, aux_eq_lem_5791, ι])
  exact RingHom.congr_fun this e

instance witt_lem_2 : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def auxDef_11424 (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((localizationRingHomDef_3 g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem eval_eq_zero_lem (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (localizationRingHomDef_3 g α β) (auxDef_11424 g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (localizationRingHomDef_3 g α β) (auxDef_11424 g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [auxDef_11424, aux_eq_lem_9151, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, auxDef_11424, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem ne_zero_of_poly_lem_25 (f : aux_sym_3199) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have aux_sym_8036 : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (aux_sym_8036 a) (aux_sym_8036 b)

theorem of_poly_lem_241 (f : aux_sym_3199) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := ne_zero_of_poly_lem_25 f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (localizationRingHomDef_3 g α β) (auxDef_11424 g u α β) (eval_eq_zero_lem g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change ringHomDef_141 g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => aux_eq_lem_9151 g α β e
      · simp [auxDef_11424]
  · simp [AdjoinRoot.lift_of, localizationRingHomDef_3, IsLocalization.lift_eq, ringHomAlgHomEvalDef, ι]
  · simp [AdjoinRoot.lift_of, localizationRingHomDef_3, IsLocalization.lift_eq, ringHomAlgHomEvalDef, ι]

end aux_sym_280

end aux_sym_5167.AuxNs288.AuxNs2543
