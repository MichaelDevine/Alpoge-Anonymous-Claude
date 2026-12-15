module
public import Proofs.MatrixLinear.PolynomialRingsNs1744MatrixLinear838

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs1470
open MvPolynomial TrivSqZeroExt PolynomialRingsNs1744
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def IsPolynomialRingsLtPred22 (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  matrixLinearDef_838 (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def polynomialRingsDef_130 (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  matrixLinearDef_838 ((matrixLinearDef_1566 D').comp (fstHom k L L)) (fun u => matrixLinearDef_1566 D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem polynomial_rings_eq_lem_5736 (D : Derivation k L L) :
    (IsPolynomialRingsLtPred22 D).comp (inlAlgHom k L L) = (ncard_abs_lt_of_card_lem L).comp (matrixLinearDef_1566 D) :=
  AlgHom.ext fun t => by ext <;> simp [IsPolynomialRingsLtPred22, matrix_linear_prop_lem_712, matrix_linear_eq_lem_9130, matrix_linear_eq_lem_2950]

theorem polynomial_rings_eq_lem_1050 (D' : Derivation k L L) :
    (polynomialRingsDef_130 D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (matrixLinearDef_1566 D') :=
  AlgHom.ext fun t => by ext <;> simp [polynomialRingsDef_130, matrix_linear_eq_lem_9130, matrix_linear_eq_lem_2950]

theorem polynomial_rings_eq_lem_1390 :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (ncard_abs_lt_of_card_lem L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [matrix_linear_prop_lem_712]

end PolynomialRingsNs1470

open MvPolynomial TrivSqZeroExt PolynomialRingsNs1744 PolynomialRingsNs1470 in
theorem polynomial_rings_eq_lem_2242 : PolynomialRingsNs1470 := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb h_lt_hyp_2280 a D D'
  obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 hb hxb h_lt_hyp_2280
  have matrix_linear_mem_of_ideal_lem_42 : ∀ D : Derivation k L L, T.ArtinGaloisNs1958 (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.abelian_heights_iff_lem_144 _ hP) (T.abelian_heights_iff_lem_144 _ hP)
  have hQ' : T.ArtinGaloisNs1958 (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (matrixLinearDef_1566 D') P)) b
      fun l => inl (matrixLinearDef_1566 D' (x l)) := T.abelian_heights_iff_lem_144 _ (T.abelian_heights_iff_lem_144 _ hP)
  have hP1 : T.ArtinGaloisNs1958 (T.map (IsPolynomialRingsLtPred22 D) (T.map (matrixLinearDef_1566 D') P)) b
      fun l => inl (matrixLinearDef_1566 D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (T.abelian_heights_iff_lem_144 _ hP)) (by funext l; ext <;> simp [IsPolynomialRingsLtPred22, matrix_linear_eq_lem_9130, matrix_linear_eq_lem_2950])
  have hP2 : T.ArtinGaloisNs1958 (T.map (polynomialRingsDef_130 D') (T.map (matrixLinearDef_1566 D) P)) b
      fun l => inl (matrixLinearDef_1566 D' (x l)) + inr (matrixLinearDef_1566 D' (D (x l))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (T.abelian_heights_iff_lem_144 _ hP)) (by funext l; ext <;> simp [polynomialRingsDef_130, matrix_linear_eq_lem_9130, matrix_linear_eq_lem_2950])
  have h12 := matrix_linear_eq_lem_14024 T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.ArtinGaloisNs1958 (T.map (swap L) (T.map (IsPolynomialRingsLtPred22 D) (T.map (matrixLinearDef_1566 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (T.abelian_heights_iff_lem_144 _ (matrix_linear_mem_of_ideal_lem_42 D')))
      (by funext a; ext <;> simp [matrix_linear_prop_lem_20, IsPolynomialRingsLtPred22, matrix_linear_eq_lem_9130, algebraMap_eq_inl'])
  have hX2 : T.ArtinGaloisNs1958 (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (matrixLinearDef_1566 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (T.abelian_heights_iff_lem_144 _ (matrix_linear_mem_of_ideal_lem_42 D'))) (by funext a; ext <;> simp [matrix_linear_prop_lem_20, algebraMap_eq_inl'])
  have h_eq_hyp_6528 := tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 (swap L) (matrix_linear_eq_lem_14024 T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [matrix_linear_prop_lem_20, algebraMap_eq_inl'])
  rw [map_sub, matrix_linear_eq_lem_5392 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [matrix_linear_prop_lem_20]),
    matrix_linear_eq_lem_5392 T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [matrix_linear_prop_lem_20]), T.map_id,
    T.map_id] at h_eq_hyp_6528
  have h_le_hyp_8760 : T.ArtinGaloisNs1958 (T.map (polynomialRingsDef_130 D') (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (matrix_linear_mem_of_ideal_lem_42 D))
      (by funext a; ext <;> simp [polynomialRingsDef_130, matrix_linear_eq_lem_9130, matrix_linear_eq_lem_2950, algebraMap_eq_inl'])
  have h_eq_hyp_2772 : T.ArtinGaloisNs1958 (T.map (ncard_abs_lt_of_card_lem L) (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ (matrix_linear_mem_of_ideal_lem_42 D)) (by funext a; ext <;> simp [matrix_linear_prop_lem_712, algebraMap_eq_inl'])
  have hV := matrix_linear_eq_lem_14024 T h0 ht h_eq_hyp_6528 (matrix_linear_eq_lem_14024 T h0 ht h_le_hyp_8760 h_eq_hyp_2772)
  have e1 : T.map (IsPolynomialRingsLtPred22 D) (T.map (inlAlgHom k L L) P) = T.map (ncard_abs_lt_of_card_lem L) (T.map (matrixLinearDef_1566 D) P) := by
    rw [T.map_map, T.map_map, polynomial_rings_eq_lem_5736]
  have e2 : T.map (polynomialRingsDef_130 D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (matrixLinearDef_1566 D') P) := by
    rw [T.map_map, T.map_map, polynomial_rings_eq_lem_1050]
  have matrix_linear_eq_lem_9940 : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (ncard_abs_lt_of_card_lem L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, polynomial_rings_eq_lem_1390]
  have h_mem_hyp_2430 : T.map (IsPolynomialRingsLtPred22 D) (T.map (matrixLinearDef_1566 D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (matrixLinearDef_1566 D') P - T.map (inlAlgHom k L L) P) -
      (T.map (polynomialRingsDef_130 D') (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P) -
        T.map (ncard_abs_lt_of_card_lem L) (T.map (matrixLinearDef_1566 D) P - T.map (inlAlgHom k L L) P)) =
      T.map (IsPolynomialRingsLtPred22 D) (T.map (matrixLinearDef_1566 D') P) - T.map (polynomialRingsDef_130 D') (T.map (matrixLinearDef_1566 D) P) := by
    simp only [map_sub, e1, e2, matrix_linear_eq_lem_9940]; abel
  rw [h_mem_hyp_2430] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (matrix_linear_eq_lem_7070 T hV h12) a)
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_552] at key
  simp [matrix_linear_eq_lem_2950, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end Corollaries.LogCotangent
