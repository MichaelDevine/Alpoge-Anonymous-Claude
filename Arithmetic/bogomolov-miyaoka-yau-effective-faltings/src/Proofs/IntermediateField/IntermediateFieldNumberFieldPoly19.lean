import Proofs.Integration.IntegralNumberFieldPlace
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace IntermediateFieldNumberFieldNs41

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K)

def aux_decl_305 : Subalgebra aux_sym_7787 K where
  carrier := {a | Q.aux_decl_218 0 a}
  mul_mem' ha hb := by simpa using Q.aux_sym_1014 hC.aux_sym_7194 ha hb
  add_mem' ha hb := hC.aux_sym_3120 aux_sym_7787 K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.aux_sym_1816 hC.fld_124 c

def hom : aux_decl_305 hC Q →ₐ[aux_sym_7787] aux_sym_7787 where
  toFun a := Q.val a
  map_one' := by simpa using Q.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 1
  map_mul' a b := Q.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 a.2 b.2
  map_zero' := by simpa using Q.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0
  map_add' a b := Q.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 a.2 b.2
  commutes' c := Q.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 c

end IntermediateFieldNumberFieldNs41

open IntermediateField in
theorem aux_lem_30354 : auxDef_2780 := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.aux_sym_3699 aux_sym_7787 K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.aux_sym_5212 Q hQ h)
  have h0 : Q.aux_decl_218 0 φ := by simpa [hK] using (hC.aux_sym_3971 aux_sym_7787 K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero aux_sym_7787⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN aux_sym_7787⟮X.x⟯ K (φ * aux_sym_310 X b ^ w)
  have t := fun i => (T.aux_sym_1537 aux_sym_7787 K X s b hb w φ hφ i).1
  simp only [traceAevalDef] at t
  have c : ∀ q : aux_sym_7787[X], algebraMap aux_sym_7787⟮X.x⟯ K (aeval (AdjoinSimple.gen aux_sym_7787 X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : aux_sym_7787[X], aeval (AdjoinSimple.gen aux_sym_7787 X.x) q = aeval (AdjoinSimple.gen aux_sym_7787 X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen aux_sym_7787 X.x) : aux_sym_7787[X] →ₐ[aux_sym_7787] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : aux_sym_7787)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul aux_sym_7787, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : IntermediateFieldNumberFieldNs41.aux_decl_305 hC Q := ⟨X.x, hQ⟩
    let y : IntermediateFieldNumberFieldNs41.aux_decl_305 hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (aux_sym_377 X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap aux_sym_7787 _ (b i))) ^ w) ^
        (aux_sym_377 X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (IntermediateFieldNumberFieldNs41.aux_decl_305 hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (IntermediateFieldNumberFieldNs41.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end aux_sym_5167.AuxNs6225.AuxNs9
