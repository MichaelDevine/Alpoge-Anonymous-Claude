import Proofs.General.AuxDefs6
import Proofs.Valuation.ValuationMatrixDetEq
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing

namespace aux_sym_7646
open aux_sym_5021

theorem aux_lem_6909 : matrixDetLinIndepDef_11 → idealRingHomEvalDef := by
  intro vb N n a b e A F _ _ O f I γ x can ⟨l, ul⟩ aux_sym_10462
  have on : ∀ {K : Type} [Field K] (j : O →+* K), aux_sym_7508 I (j.comp f) fun i => j (x i) := fun j =>
    ⟨fun w => (ul.map j).ne_zero (congrFun w l), fun q m => by rw [← hom_eval₂, aux_sym_10462 q m, map_zero]⟩
  have aux_sym_10448 : ∀ {K : Type} [Field K] (j : O →+* K) (q : aux_sym_123 N A) (v : Fin N → O),
      ∑ i, eval₂ (j.comp f) (fun i => j (x i)) (pderiv i q) * j (v i) = j (∑ i, eval₂ f x (pderiv i q) * v i) := fun j q v => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]
  obtain ⟨u, _, aux_sym_6587, aux_sym_6786, -⟩ := can.2 F _ _ (on O.subtype).1 (on O.subtype).2
  obtain ⟨w, S, hS, aux_sym_4542⟩ := aux_lem_30067 O aux_sym_6587
  have aux_sym_8248 : ∀ i, ∀ q ∈ I, ∑ s, eval₂ f x (pderiv s q) * w i s = 0 := fun i q m =>
    O.subtype_injective ((aux_sym_10448 O.subtype q (w i)).symm.trans ((aux_sym_6786.subset (aux_sym_4542 i) q m).trans (map_zero O.subtype).symm))
  have fr : ∀ {K : Type} [Field K] (j : O →+* K), AuxNs564 I (j.comp f) (fun i => j (x i)) fun i s => j (w i s) := fun j => by
    obtain ⟨u', _, -, h_step_52094, -⟩ := can.2 _ _ _ (on j).1 (on j).2
    refine ⟨(matrix_lin_indep_eq_of_ring_hom_lem j hS).2, ?_⟩
    rw [aux_sym_4680 (matrix_lin_indep_eq_of_ring_hom_lem j hS).2 fun i => h_step_52094.superset fun q m => (aux_sym_10448 j q (w i)).trans (by rw [aux_sym_8248 i q m, map_zero]), h_step_52094]
  have aux_sym_2124 : ∀ {K : Type} [Field K] (j : O →+* K), ∃ c, c ≠ 0 ∧ j (eval₂ f x (γ l fun _ => S)) = c * j (x l) ^ e ∧ ∀ l' S',
      j (eval₂ f x (γ l' S')) = c * j (x l' ^ e * ∏ t, (Matrix.of fun i s => w i (S' t s)).det) := fun {K} _ j => by
    obtain ⟨c, c0, h⟩ := ((vb N n a e A K γ (j.comp f) _ _).2.2 b I can).2 (on j) (fr j)
    refine ⟨c, c0, ?_, fun l' S' => ?_⟩
    · rw [hom_eval₂, h l fun _ => S, (matrix_lin_indep_eq_of_ring_hom_lem j hS).1, Matrix.det_one, Finset.prod_const_one, mul_one]
    · rw [hom_eval₂, h l' S', map_mul, map_pow, map_prod, mul_assoc]
      exact congrArg (fun z => c * (j (x l') ^ e * z)) (Finset.prod_congr rfl fun t _ => (j.map_det _).symm)
  obtain ⟨c, -, h1, h2⟩ := aux_sym_2124 O.subtype
  obtain ⟨c', c0, h3, -⟩ := aux_sym_2124 (residue O)
  obtain ⟨y, hy⟩ := ul.pow e
  obtain ⟨z, hz⟩ : IsUnit (eval₂ f x (γ l fun _ => S)) :=
    (residue_ne_zero_iff_isUnit _).1 (h3.trans_ne (mul_ne_zero c0 (pow_ne_zero _ (ul.map _).ne_zero)))
  have aux_sym_4538 : O.subtype (z * y⁻¹).val = c := mul_right_cancel₀ ((ul.pow e).map O.subtype).ne_zero (by
    rw [← map_mul, ← hy, Units.val_mul, Units.inv_mul_cancel_right, hz, h1, hy, map_pow])
  refine ⟨w, z * y⁻¹, fun l' S' => O.subtype_injective (by rw [h2, mul_assoc, map_mul O.subtype (z * y⁻¹).val, aux_sym_4538]), fr O.subtype, fr (residue O), fun v m => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 ((fr O.subtype).2.superset m)
  refine ⟨fun i => v (S i), funext fun s => O.subtype_injective ((congrFun hr s).symm.trans ?_)⟩
  rw [Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← aux_sym_1184 (w := fun i s => O.subtype (w i s)) (matrix_lin_indep_eq_of_ring_hom_lem O.subtype hS).1 r i, hr]
    exact (map_mul O.subtype _ _).symm

end aux_sym_7646
