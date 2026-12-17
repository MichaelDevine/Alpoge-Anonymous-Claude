module
public import Proofs.Galois.GaloisNumberFieldMatrix38
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem eq_of_matrix_lem_601 (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixDef_116 h.ω ι κ = matrixDef_116 h.ω ι κ' * (aux_decl_305 h.ω t).map (Int.castRingHom (aux_sym_7243 P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : aux_sym_7243 P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixDef_116, aux_decl_305, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem le_of_matrix_lem_145 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.ringHomDef_154 ι S).map (t.map ι) ≤ h.ringHomDef_154 ι (S.map (toF t)) := by
  unfold ringHomDef_154
  rw [AuxStruct26.Sub.aux_eq_lem_195, eq_of_matrix_lem_601, ← AuxStruct26.Sub.aux_eq_lem_195]
  refine AuxStruct26.Sub.aux_lem_91 _ (le_trans (h.A.aux_sym_8319 P (aux_decl_305 h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, eq_of_matrix_lem_641 h.ω h.b h.b_eq]

theorem aux_le_lem_2902 {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.ringHomDef_154 ι S ≤ h.ringHomDef_154 ι S' :=
  AuxStruct26.Sub.aux_lem_91 _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem aux_eq_lem_1479 : h.ringHomDef_154 ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold ringHomDef_154
  rw [map_top (h.e Unit), aux_sym_279.aux_sym_8649]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (aux_sym_7243 P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : aux_sym_7243 P)
  have hs : matrixDef_116 h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [matrixDef_116, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (matrixDef_116 h.ω ι Unit * s) := by
        rw [hs, AuxStruct26.Sub.aux_lem_78]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (matrixDef_116 h.ω ι Unit) := (AuxStruct26.Sub.aux_eq_lem_195 _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (matrixDef_116 h.ω ι Unit) := AuxStruct26.Sub.aux_lem_91 _ le_top

theorem le_of_matrix_lem_54 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.ringHomDef_154 ι (S ⊓ S'.aux_sym_254 (toF t)) ≤ h.ringHomDef_154 ι S ⊓ (h.ringHomDef_154 ι S').aux_sym_254 (t.map ι) := by
  refine le_inf (h.aux_le_lem_2902 ι inf_le_left) ?_
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_7]
  exact le_trans (h.le_of_matrix_lem_145 ι t _) (h.aux_le_lem_2902 ι (AuxStruct26.Sub.iff_of_matrix_lem_7.2 inf_le_right))

end Ext

end aux_sym_9833.Field
