module
public import Proofs.MvPolynomial.MvpolyMatrixDetEq32

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
open MvPolynomial Matrix aux_sym_5167.AuxStruct51

public theorem aux_lem_32776 : matrix_det_aux := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.ring_hom_fld_2]; exact h
  let h_step_23984 : aux_sym_10545 g := (T.c : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_13853 g ^ (g + 2))
  let V : auxDef_3815 g M → Fin g → aux_sym_10545 g :=
    fun e j => algebraMap (aux_sym_765 g) (aux_sym_10545 g) (multisetDef_2 {j} M e.1)
  have hD : ∀ E : Fin g → (mvpolyOptionAevalDef_4 T R U).E, T.ρ ((mvpolyOptionAevalDef_4 T R U).D E) =
      h_step_23984 * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.alg_hom_fld_6, matrixDetDef_33, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (aux_sym_10545 g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (aux_sym_10545 g) := Matrix.of fun i j => V (E i) j
    have aux_sym_10077 : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (mvpolyOptionAevalDef_4 T R U).D (Function.update E₀ j (E i))) =
        h_step_23984 • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, aux_sym_10077, Matrix.smul_apply, of_apply, smul_eq_mul]
    have aux_sym_5406 : ∀ y : aux_sym_10545 g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, matrix_det_eq_lem_29,
      Fintype.card_fin, hD, hD]
    change (h_step_23984 * A₀.det) ^ g * (h_step_23984 * B.det) = h_step_23984 * A₀.det * (h_step_23984 ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, aux_sym_5406 A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (mvpolyOptionAevalDef_4 T R U).R a e e' c * X (.inl c)) = algebraMap (aux_sym_765 g) (aux_sym_10545 g)
        (∑ c, mvpolyAlgHomComplexDef_4 R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c) * aux_sym_3115 M (T.aux_sym_7857 c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, alg_hom_of_mvpoly_lem, T.alg_hom_fld_23]
    rw [hρ]
    convert map_zero (algebraMap (aux_sym_765 g) (aux_sym_10545 g))
    apply aux_eq_lem_6342
    intro p
    have hτ : AuxNs1421 (matrixDef_67 p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M)
        (matrixComplexDef_138 M (matrixDef_67 p.1))) (R (T.aux_sym_7857 a) e e' c') * matrixComplexDef_138 M (matrixDef_67 p.1) c' = 0 :=
      ((hR (T.aux_sym_7857 a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.aux_sym_7857 (fun c' => AuxNs6910.aux_sym_42 p (mvpolyAlgHomComplexDef_4 R (T.aux_sym_7857 a) e e' c') *
      AuxNs6910.aux_sym_42 p (aux_sym_3115 M c'))]
    simp only [aux_eq_lem_2550]
    have hsum : ∑ c', AuxNs6910.aux_sym_42 p (mvpolyAlgHomComplexDef_4 R (T.aux_sym_7857 a) e e' c') *
        (p.1 none * matrixComplexDef_138 M (matrixDef_67 p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (aux_sym_10374 g M) =>
          o.elim (auxDef_11426 M) (matrixComplexDef_138 M (matrixDef_67 p.1))) (R (T.aux_sym_7857 a) e e' c') *
            matrixComplexDef_138 M (matrixDef_67 p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [option_aeval_eq_lem_2 hR p (T.aux_sym_7857 a) e e' c']; ring
    rw [hsum, h, mul_zero]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
