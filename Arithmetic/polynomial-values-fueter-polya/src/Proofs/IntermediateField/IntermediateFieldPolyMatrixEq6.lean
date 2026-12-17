module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly52

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma alg_hom_aeval_eq_of_poly_lem_17 (𝓑 : AuxNs143 k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma trace_eq_zero_lem_12 (𝓑 : AuxNs143 k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.fld_2087, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.aux_sym_4869 a h

private lemma trace_aeval_lem_4 (𝓑 : AuxNs143 k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [alg_hom_aeval_eq_of_poly_lem_17, ← Algebra.smul_def, map_smul, trace_eq_zero_lem_12, smul_eq_mul]
  simp [mul_comm]

private lemma sum_eq_lem_400 (𝓑 : AuxNs143 k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def matrixAevalDef (𝓑 : AuxNs143 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def matrixDef_267 (𝓑 : AuxNs143 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma aux_eq_lem_12193 (𝓑 : AuxNs143 k K) :
    matrixAevalDef 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixDef_267 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.aux_sym_1202 l l'
  rw [sum_eq_lem_400 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, trace_aeval_lem_4,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [matrixAevalDef, matrixDef_267]
  ring

private lemma aux_ne_zero_lem_71 (𝓑 : AuxNs143 k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem aux_lem_23102 : matrixDetAevalDef := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := aux_eq_lem_12193 𝓑
  have h_step_51243 : (matrixAevalDef 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have aux_sym_6395 : (matrixAevalDef 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => aux_sym_6395 (by rw [h_step_51243, h, map_zero]), fun l' => ?_⟩
  have hadj : (matrixAevalDef 𝓑).adjugate =
      (matrixAevalDef 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixDef_267 𝓑) := by
    calc (matrixAevalDef 𝓑).adjugate
        = (matrixAevalDef 𝓑).adjugate * (matrixAevalDef 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixDef_267 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (matrixAevalDef 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • matrixDef_267 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (matrixAevalDef 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (matrixAevalDef 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [matrixAevalDef, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [matrixDef_267]
  have hm := aux_ne_zero_lem_71 𝓑
  rw [sum_eq_lem_400, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, alg_hom_aeval_eq_of_poly_lem_17, alg_hom_aeval_eq_of_poly_lem_17, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← h_step_51243]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end AuxNs3019.AuxNs6255
