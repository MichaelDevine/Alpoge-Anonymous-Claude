module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Prime242
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* PrimeZmodPrimeStruct P)

theorem artin_galois_eq_of_matrix_lem_70 (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixDef_320 h.ω ι κ = matrixDef_320 h.ω ι κ' * (matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : PrimeZmodPrimeStruct P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixDef_320, matrixDef_8, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem artin_galois_le_of_matrix_lem_8 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.primeDef_242 ι S).map (t.map ι) ≤ h.primeDef_242 ι (S.map (toF t)) := by
  unfold primeDef_242
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, artin_galois_eq_of_matrix_lem_70, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_trans (h.A.convex_measure_le_of_matrix_lem_34 P (matrixDef_8 h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq]

theorem artin_galois_le_lem_974 {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.primeDef_242 ι S ≤ h.primeDef_242 ι S' :=
  CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem matrix_eq_lem_302 : h.primeDef_242 ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold primeDef_242
  rw [map_top (h.e Unit), MatrixLinearNs110.witt_subspace_eq_lem_2762]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (PrimeZmodPrimeStruct P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : PrimeZmodPrimeStruct P)
  have hs : matrixDef_320 h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [matrixDef_320, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (matrixDef_320 h.ω ι Unit * s) := by
        rw [hs, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (matrixDef_320 h.ω ι Unit) := (CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (matrixDef_320 h.ω ι Unit) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_top

theorem artin_galois_le_of_matrix_lem_2 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.primeDef_242 ι (S ⊓ S'.tensorLiouvilleDef_10 (toF t)) ≤ h.primeDef_242 ι S ⊓ (h.primeDef_242 ι S').tensorLiouvilleDef_10 (t.map ι) := by
  refine le_inf (h.artin_galois_le_lem_974 ι inf_le_left) ?_
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  exact le_trans (h.artin_galois_le_of_matrix_lem_8 ι t _) (h.artin_galois_le_lem_974 ι (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right))

end Ext

end AnalyticZeroFree.Field
