import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace ArtinGaloisNs2608

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] (hC : LinearRecurrenceNs64) (Q : Place ArtinGaloisStruct462 K)

def matrixDef_8 : Subalgebra ArtinGaloisStruct462 K where
  carrier := {a | Q.suppSumProdDef 0 a}
  mul_mem' ha hb := by simpa using Q.matrix_linear_le_lem_176 hC.val_eq_lem_308 ha hb
  add_mem' ha hb := hC.artinGaloisDef_482 ArtinGaloisStruct462 K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.artin_galois_eq_lem_1500 hC.val_fld_270 c

def hom : matrixDef_8 hC Q →ₐ[ArtinGaloisStruct462] ArtinGaloisStruct462 where
  toFun a := Q.val a
  map_one' := by simpa using Q.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 1
  map_mul' a b := Q.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 a.2 b.2
  map_zero' := by simpa using Q.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
  map_add' a b := Q.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 a.2 b.2
  commutes' c := Q.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 c

end ArtinGaloisNs2608

open IntermediateField in
theorem artin_galois_eq_lem_9634 : IsMatrixLinearEqPred338 := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.matrix_linear_ne_zero_lem_412 Q hQ h)
  have h0 : Q.suppSumProdDef 0 φ := by simpa [hK] using (hC.val_fld_2362 ArtinGaloisStruct462 K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero ArtinGaloisStruct462⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN ArtinGaloisStruct462⟮X.x⟯ K (φ * derivDef_8 X b ^ w)
  have t := fun i => (T.primeDef_30 ArtinGaloisStruct462 K X s b hb w φ hφ i).1
  simp only [IsArtinGaloisEqPred242] at t
  have c : ∀ q : ArtinGaloisStruct462[X], algebraMap ArtinGaloisStruct462⟮X.x⟯ K (aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : ArtinGaloisStruct462[X], aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) q = aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen ArtinGaloisStruct462 X.x) : ArtinGaloisStruct462[X] →ₐ[ArtinGaloisStruct462] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : ArtinGaloisStruct462)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ArtinGaloisStruct462, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : ArtinGaloisNs2608.matrixDef_8 hC Q := ⟨X.x, hQ⟩
    let y : ArtinGaloisNs2608.matrixDef_8 hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (deg_ne_lem X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap ArtinGaloisStruct462 _ (b i))) ^ w) ^
        (deg_ne_lem X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (ArtinGaloisNs2608.matrixDef_8 hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (ArtinGaloisNs2608.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end Arithmetic2.Parshin.WittSubspaceNs2
