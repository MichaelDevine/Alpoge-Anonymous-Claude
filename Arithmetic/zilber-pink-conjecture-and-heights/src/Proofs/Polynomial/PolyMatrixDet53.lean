module
public import Proofs.MvPolynomial.MvpolyPolyMatrix160

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs1156
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

abbrev matrixDef_119 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (AuxNs536 q) :=
  aux_sym_6678 q (AuxNs231.aux_sym_140 g fun j => z.step (R - j))

theorem finset_sum_eq_lem_105 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : aux_sym_6360 A = ∑ j ∈ Finset.range e, a j) :
    auxDef_3518 A = ∑ j ∈ Finset.range e, (M.aux_sym_127 - a j) := by
  rw [auxDef_3518, h, aux_eq_lem_930, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem eq_of_matrix_det_lem_47 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) {q : ℕ}
    (hq : 2 * R ≤ q) : auxDef_3518 (matrixDef_119 g z R q) = q * aux_decl_680 z R - aux_decl_620 z R := by
  refine (finset_sum_eq_lem_119 _ _).trans ((Finset.sum_congr rfl fun d _ => finset_sum_eq_lem_105 ?_).trans (aux_lem_23228 hz hq))
  rw [AuxNs231.aux_sym_140, AuxNs777.eq_of_matrix_lem_640 (AuxNs777.eq_of_matrix_det_lem_51 (det_ne_zero_of_matrix_lem_22 hg _)), sum_eq_lem_866,
    Fin.sum_univ_eq_sum_range (fun j => aux_sym_6360 (z.step (R - j)))]

variable [Infinite K]

theorem i_inf_sum_lem {k : ℕ} (D : AuxStruct29 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.aux_sym_5734 ≤ q) :
    ∑ v, auxDef_3518 (matrixDef_119 (D.g v) (D.z v) (D.R v) q) - auxDef_3518 (⨅ v, matrixDef_119 (D.g v) (D.z v) (D.R v) q) =
      aux_decl_620 (D.aux_sym_228.aux_sym_347 s) D.aux_sym_5734 - ∑ v, aux_decl_620 (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => eq_of_matrix_det_lem_47 (D.det v) (D.int v) (hR v), i_inf_eq_lem_9, finset_sum_eq_lem_119]
  simp only [show ∀ e, (⨅ v, AuxNs231.aux_sym_140 (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.aux_decl_973 e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => finset_sum_eq_lem_105 (D.finset_sum_eq_lem_157 hs (d + 1)), aux_lem_23228 (D.aux_lem_3719 hs) hq]
  rw [show aux_decl_680 (D.aux_sym_228.aux_sym_347 s) D.aux_sym_5734 = ∑ v, aux_decl_680 (D.z v) (D.R v) by simp only [aux_decl_680, D.sum_eq_lem_765 hs, AuxStruct29.aux_sym_5734,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem zmod_card_eq_lem_3 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem i_inf_sum_of_zmod_lem {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, auxDef_3518 (matrixDef_119 (aux_sym_439 (aux_sym_138 p t)) (y t) R q) - auxDef_3518 (⨅ t, matrixDef_119 (aux_sym_439 (aux_sym_138 p t)) (y t) R q) =
      aux_decl_620 (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, aux_decl_620 (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(zmodFinsetDef_31 p K) := Equiv.ofBijective
    (fun t => ⟨aux_sym_138 p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (aux_sym_138 p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (zmodFinsetDef_31 p K).card ≃ OnePoint (ZMod p) := (zmodFinsetDef_31 p K).equivFin.symm.trans σ.symm
  have he v : ((zmodFinsetDef_31 p K).equivFin.symm v).1 = aux_sym_138 p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R with hD
  have hg v : D.g v = aux_sym_439 (aux_sym_138 p (e v)) := by simp only [D, detFinsetCardDef, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, detFinsetCardDef, he, zmodDef_95, Function.leftInverse_invFun (aux_sym_138 p).injective (e v), (hy (e v)).aux_decl_664]
  have hR v : D.R v = R := rfl
  have h_step_10213 : D.aux_sym_5734 = (p + 1) * R := by
    change ∑ _ : Fin (zmodFinsetDef_31 p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zmodFinsetDef_31, Finset.card_map, Finset.card_univ,
      zmod_card_eq_lem_3]
  have key := i_inf_sum_lem D (aux_ne_zero_lem_515 (OnePoint.infty : OnePoint K)) (q := q) (by rw [h_step_10213]; exact hq)
  simp only [hg, hz, hR, h_step_10213] at key
  rw [aux_sym_7634, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg auxDef_3518 (e.iInf_comp (g := fun t => matrixDef_119 (aux_sym_439 (aux_sym_138 p t)) (y t) R q)).symm
  · push_cast; ring

end AuxNs1156
end aux_sym_4249.aux_sym_1256
