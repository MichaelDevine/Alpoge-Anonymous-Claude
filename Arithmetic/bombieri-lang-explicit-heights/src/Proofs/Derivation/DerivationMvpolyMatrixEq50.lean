import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq13

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956 Module

theorem sum_eq_of_list_lem_18 {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem list_prod_eq_lem {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : AuxNs5881} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (aux_sym_6589 : c.AuxNs91 N T η) (hT : ∀ i ∈ T, i < N)

include aux_sym_6589 in
theorem aux_sym_8964 : 0 < c.2.1.length := by
  by_contra h
  have h1 := aux_sym_6589.2.1
  rw [aux_eq_zero_lem_1409 c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (aux_sym_4696 c N T η) (Derivation ℚ (aux_sym_4696 c N T η) (aux_sym_4696 c N T η)))
  (hδ : ∀ l a, δ l (aux_sym_10772 aux_sym_6589 hT a) = if l = a then 1 else 0)

include hδ in
theorem aux_eq_lem_11656 (l : Fin T.length) (k : ℕ) : δ l (aux_sym_10779 aux_sym_6589 hT k) = if k = l then 1 else 0 := by
  unfold aux_sym_10779
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem aux_eq_lem_7736 (hL : mvpolyCoeffMultisetDef) (l : Fin T.length) (j : ℕ) :
    aux_sym_240 c N T η (δ l (aux_sym_1184 c N T η j)) = c.AuxNs336 N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := aux_sym_6589.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (aux_decl_83 (aux_sym_1184 c N T η j) (aux_sym_10779 aux_sym_6589 hT)) = 0 :=
      aux_injective_lem_249 c N T η ((aux_eq_lem_14234 aux_sym_6589 hT _ _).trans (hs0.trans (map_zero _).symm))
    have aux_sym_8036 : (Q.aux_decl_81 0).val (aux_decl_83 (aux_sym_1184 c N T η j) (aux_sym_10779 aux_sym_6589 hT)) ≠ 0 := fun e =>
      hs1 (by rw [← aux_eq_lem_10306, ← aux_eq_lem_14234 aux_sym_6589 hT, e, map_zero])
    have h := sum_eq_of_derivation_finset_lem_14 hL (δ l) (aux_decl_83 (aux_sym_1184 c N T η j) (aux_sym_10779 aux_sym_6589 hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [aux_eq_lem_70, aux_eq_lem_49, aux_eq_lem_11656 aux_sym_6589 hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (aux_sym_1184 c N T η j) = 0 - (Q.aux_decl_81 (l + 1)).val (aux_decl_83 (aux_sym_1184 c N T η j) (aux_sym_10779 aux_sym_6589 hT)) /
          (Q.aux_decl_81 0).val (aux_decl_83 (aux_sym_1184 c N T η j) (aux_sym_10779 aux_sym_6589 hT)) := by
        field_simp
        linear_combination (-1 : aux_sym_4696 c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, aux_eq_lem_14234, aux_eq_lem_14234]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [aux_sym_10779, not_lt.2 hk]
  · rw [aux_eq_zero_lem_1085 c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← aux_sym_6589.2.2.1] at h3
    simp [AuxNs5881.AuxNs336, List.getElem?_eq_none h3]

include hδ in
theorem aux_sym_4906 (hL : mvpolyCoeffMultisetDef) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.aux_sym_14 N T η b I = aux_sym_240 c N T η
      (Matrix.of fun a l : Fin T.length => δ l (aux_sym_1184 c N T η (I.getD a 0) / aux_sym_1184 c N T η b)).det := by
  rw [RingHom.map_det]
  unfold AuxNs5881.aux_sym_14
  congr 1
  ext a l
  have aux_sym_989 : c.aux_sym_271 N T η b ≠ 0 := (aux_sym_6589.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, aux_eq_lem_10306, aux_eq_lem_7736 aux_sym_6589 hT δ hδ hL]
  field_simp

include hδ in
theorem matrix_det_eq_lem_58 (hL : mvpolyCoeffMultisetDef) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    auxDef_11454 c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : aux_sym_4696 c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => aux_sym_1184 c N T η j / aux_sym_1184 c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (aux_sym_1184 c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / aux_sym_1184 c N T η b)).det := by
  apply aux_injective_lem_249 c N T η
  have h7 := aux_sym_6589.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have aux_sym_8036 : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ aux_sym_8036).2 h7
  have aux_sym_2075 : aux_sym_240 c N T η ∘ (fun j => aux_sym_1184 c N T η j / aux_sym_1184 c N T η b) =
      fun j => c.aux_sym_271 N T η j / c.aux_sym_271 N T η b := by
    funext j
    simp [map_div₀]
  rw [aux_eq_lem_4106, hf, map_sum, sum_eq_of_list_lem_18, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [list_prod_eq_lem, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, aux_eq_lem_13763, aux_sym_2075]
  simp only [aux_sym_4906 aux_sym_6589 hT δ hδ hL hb, mul_assoc]

include aux_sym_6589 hT in
theorem aux_lem_4279 (hL : mvpolyCoeffMultisetDef) (hg : AuxNs4317 T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => auxDef_11454 c N T η (i + 1) / auxDef_11454 c N T η 0 := by
  set ρ := fun i : Fin T.length => auxDef_11454 c N T η (i + 1) / auxDef_11454 c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := aux_lem_28458 aux_sym_6589 hT hL hg
  have ht : ∀ l, IsAlgebraic S (aux_sym_10772 aux_sym_6589 hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := aux_sym_6589.2.2.2.2.2.1 l l.2
    let y : ℕ → aux_sym_4696 c N T η := aux_sym_357 (List.range T.length) fun i => auxDef_11454 c N T η (i + 1) / auxDef_11454 c N T η 0
    have hy : aux_sym_240 c N T η ∘ y =
        aux_sym_357 (List.range T.length) fun i => c.aux_sym_198 N T η (i + 1) / c.aux_sym_198 N T η 0 := by
      rw [eq_of_list_lem_32 _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, aux_eq_lem_4106]
    have ha : aux_sym_240 c N T η (aux_sym_10772 aux_sym_6589 hT l) = aux_sym_357 T η l := by
      rw [eq_of_list_lem_132 _ _ l.2]
      rfl
    have aux_sym_1515 : ∀ p : AuxNs44, aux_sym_240 c N T η (p.val (aux_decl_83 (aux_sym_10772 aux_sym_6589 hT l) y)) = p.val (aux_decl_83 (aux_sym_357 T η l)
        (aux_sym_357 (List.range T.length) fun i => c.aux_sym_198 N T η (i + 1) / c.aux_sym_198 N T η 0)) := by
      intro p
      rw [aux_eq_lem_13763, aux_eq_lem_199, hy, ha]
    refine of_subalgebra_lem_43 hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, list_lem_14]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact aux_injective_lem_249 c N T η ((aux_sym_1515 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← aux_sym_1515, h, map_zero]
  have halg : Algebra.IsAlgebraic S (aux_sym_4696 c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end aux_sym_5167.AuxNs5782.AuxNs2384
