import Proofs.General.AuxLemmas912

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513

private theorem mvpoly_aeval_eq_lem_57 {R : Type} [CommRing R] (g : Fin 3 → AuxNs781 R) (H : AuxNs781 R)
    (i : Fin 3) : pderiv i (aeval g H) = ∑ k, aeval g (pderiv k H) * pderiv i (g k) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    simp [add_mul]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, Fin.sum_univ_three]
    fin_cases n <;> simp <;> ring

private theorem aeval_eval_eq_of_matrix_lem {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : AuxNs781 O) :
    eval₂ φ y (aeval (M.map C *ᵥ X) H) = eval₂ φ (M.map φ *ᵥ y) H := by
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext r
  simp [mulVec, dotProduct]

private theorem mvpoly_aeval_of_matrix_lem_2 {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : AuxNs781 O) (i : Fin 3) :
    eval₂ φ y (pderiv i (aeval (M.map C *ᵥ X) H)) =
      ∑ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k H) * φ (M k i) := by
  rw [mvpoly_aeval_eq_lem_57, ← coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, coe_eval₂Hom, aeval_eval_eq_of_matrix_lem]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]
  fin_cases i <;> simp

private theorem coeff_finsupp_eq_lem_7 {R : Type} [CommRing R] {δ : ℕ} {H : AuxNs781 R}
    (hH : H.IsHomogeneous δ) : H.coeff (Finsupp.single 2 δ) = eval (Pi.single 2 1) H := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 2 δ)]
  · simp [Fin.prod_univ_three]
  · intro d _ hd
    by_cases aux_sym_8921 : d.degree = δ
    · have aux_sym_3145 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hd
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, h.1, h.2] at aux_sym_8921
        ext j
        fin_cases j <;> simp [h.1, h.2, ← aux_sym_8921]
      rcases aux_sym_3145 with h | h <;> simp [Fin.prod_univ_three, zero_pow h]
    · simp [hH.coeff_eq_zero aux_sym_8921]
  · intro h
    simp [notMem_support_iff.mp h]

private theorem eval_ne_zero_lem_2 {k : Type} [Field k] {n : ℕ} (P : AuxNs781 k) (hP : P ≠ 0)
    (aux_sym_8921 : P.totalDegree ≤ n) (hn : (n.factorial : k) ≠ 0) : ∃ w, eval w P ≠ 0 := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → k) (Finset.range (n + 1)) := by
    have key : ∀ a b : ℕ, a < b → b ≤ n → (a : k) ≠ b := by
      intro a b hab hb h
      apply hn
      obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) ((Nat.sub_le b a).trans hb)
      rw [hc, Nat.cast_mul, Nat.cast_sub hab.le, h, sub_self, zero_mul]
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key a b hab (by omega))
    · exact hab
    · exact absurd h.symm (key b a hab (by omega))
  by_contra h
  push Not at h
  apply hP
  refine eq_zero_of_eval_zero_at_prod_finset P (fun _ => (Finset.range (n + 1)).image Nat.cast)
    (fun i => ?_) (fun w _ => h w)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans aux_sym_8921)

private theorem aux_lem_3207 {O : Type} [CommRing O] [IsLocalRing O] {δ : ℕ} {G : AuxNs781 O}
    {x : Fin 3 → O} (hG : G.IsHomogeneous δ) (aux_sym_4595 : mvpolyDef_82 G) (hx : eval x G = 0)
    (hunit : ∃ i, IsUnit (x i)) (hfac : IsUnit ((δ + 2).factorial : O)) :
    ∃ a v : Fin 3 → O, IsUnit (eval v G) ∧ IsUnit (∑ k, eval x (pderiv k G) * v k) ∧
      IsUnit (det ![a, x, v]) := by
  classical
  set ρ := IsLocalRing.residue O
  obtain ⟨j, l, hjl⟩ : ∃ j l : Fin 3, IsUnit ((Pi.single j (1 : O) ⨯₃ x) l) := by
    obtain ⟨i, hi⟩ := hunit
    fin_cases i
    · exact ⟨1, 2, by simpa [cross_apply] using hi.neg⟩
    · exact ⟨2, 0, by simpa [cross_apply] using hi.neg⟩
    · exact ⟨0, 1, by simpa [cross_apply] using hi.neg⟩
  set d := Pi.single j (1 : O) ⨯₃ x
  set t : Fin 3 → O := fun k => eval x (pderiv k G)
  have aux_sym_8385 : ∀ (c : Fin 3 → O) (w : Fin 3 → IsLocalRing.ResidueField O),
      eval w (∑ k, C (ρ (c k)) * X k) = ∑ k, ρ (c k) * w k := by
    intro c w
    simp
  have aux_sym_8036 : ∀ c : Fin 3 → O, (∃ m, IsUnit (c m)) → (∑ k, C (ρ (c k)) * X k) ≠ 0 := by
    rintro c ⟨m, hm⟩ h
    have := aux_sym_8385 c (Pi.single m 1)
    rw [h, map_zero] at this
    simp [Pi.single_apply] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hm this.symm
  have h_step_40436 : ∀ c : Fin 3 → O, (∑ k, C (ρ (c k)) * X k).totalDegree ≤ 1 := fun c =>
    (IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k).totalDegree_le
  have h_step_42222 : map ρ G ≠ 0 := by
    intro h
    have := aux_sym_4595 _ ρ (Pi.single 0 1) (by rw [eval₂_eq_eval_map, h, map_zero])
      (fun i => by rw [eval₂_eq_eval_map, ← pderiv_map, h, map_zero, map_zero])
    simpa using congrFun this 0
  have htne : ∃ m, IsUnit (t m) := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hunit
    have h0 := aux_sym_4595 _ ρ (ρ ∘ x) (by rw [← eval₂_comp, hx, map_zero]) (fun k => by
      rw [← eval₂_comp]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (h k))
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hi (congrFun h0 i)
  obtain ⟨w, hw⟩ := eval_ne_zero_lem_2 (n := δ + 2)
    (map ρ G * (∑ k, C (ρ (t k)) * X k) * ∑ k, C (ρ (d k)) * X k)
    (mul_ne_zero (mul_ne_zero h_step_42222 (aux_sym_8036 t htne)) (aux_sym_8036 d ⟨l, hjl⟩))
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (hG.map ρ).totalDegree_le (h_step_40436 t))) (h_step_40436 d))).trans (by omega))
    (by simpa using (hfac.map ρ).ne_zero)
  choose v aux_sym_6589 using fun m => IsLocalRing.residue_surjective (w m)
  have h_step_4450 : ρ ∘ v = w := funext aux_sym_6589
  rw [map_mul, map_mul, aux_sym_8385, aux_sym_8385, eval_map, ← h_step_4450, ← eval₂_comp] at hw
  refine ⟨Pi.single j 1, v, ?_, ?_, ?_⟩
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    simpa [map_sum, t] using right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
      dotProduct_comm]
    simpa [map_sum, dotProduct] using right_ne_zero_of_mul hw

theorem aux_lem_10494 : auxDef_12167 := by
  intro hB δ O _ _ G x hG aux_sym_4595 hx hunit hfac
  obtain ⟨a, v, aux_sym_6589, ht, hd⟩ := aux_lem_3207 hG aux_sym_4595 hx hunit hfac
  set M : Matrix (Fin 3) (Fin 3) O := (Matrix.of ![a, x, v])ᵀ with hM
  have hMdet : IsUnit M.det := by
    rw [hM, det_transpose]
    exact hd
  have h_step_54861 : ∀ y : Fin 3 → O, M *ᵥ y = y 0 • a + y 1 • x + y 2 • v := by
    intro y
    funext r
    simp [hM, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have heval : ∀ (y : Fin 3 → O) (H : AuxNs781 O), eval y (aeval (M.map C *ᵥ X) H) = eval (M *ᵥ y) H := by
    intro y H
    simpa using aeval_eval_eq_of_matrix_lem (RingHom.id O) M y H
  set c : Oˣ := aux_sym_6589.unit⁻¹
  set G' : AuxNs781 O := C (c : O) * aeval (M.map C *ᵥ X) G with hG'
  have hhom : G'.IsHomogeneous δ := by
    have aux_sym_8385 : ∀ r, ((M.map C *ᵥ X) r : AuxNs781 O).IsHomogeneous 1 := fun r =>
      IsHomogeneous.sum _ _ _ fun k _ => by simpa using isHomogeneous_C_mul_X (M r k) k
    have := (isHomogeneous_C _ (c : O)).mul (hG.aeval _ aux_sym_8385)
    rwa [zero_add, one_mul] at this
  have h_step_27032 : mvpolyDef_82 G' := by
    intro L _ φ y h0 h1
    have hc : φ c ≠ 0 := (c.isUnit.map φ).ne_zero
    have aux_sym_6395 : (M.map φ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (hMdet.map φ).ne_zero
    rw [hG', eval₂_mul, eval₂_C, aeval_eval_eq_of_matrix_lem] at h0
    have h_step_31858 : ∀ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k G) = 0 := by
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      obtain ⟨k, hk⟩ := aux_sym_8036
      apply aux_sym_6395
      rw [← exists_vecMul_eq_zero_iff]
      refine ⟨fun k => eval₂ φ (M.map φ *ᵥ y) (pderiv k G), fun h => hk (congrFun h k), ?_⟩
      funext i
      have := h1 i
      rw [hG', pderiv_C_mul, eval₂_mul, eval₂_C, mvpoly_aeval_of_matrix_lem_2] at this
      simpa [vecMul, dotProduct] using (mul_eq_zero.mp this).resolve_left hc
    have h_step_54427 := aux_sym_4595 L φ _ ((mul_eq_zero.mp h0).resolve_left hc) h_step_31858
    by_contra hy
    exact aux_sym_6395 (exists_mulVec_eq_zero_iff.mp ⟨y, hy, h_step_54427⟩)
  have aux_sym_6647 : eval ![0, 1, 0] G' = 0 := by
    rw [hG', eval_mul, heval, h_step_54861]
    simp [hx]
  have h_step_31858 : IsUnit (aux_sym_5438 G' (![0, 1, 0] : Fin 3 → O) 2) := by
    rw [aux_sym_5438, aeval_def, Algebra.algebraMap_self, hG', pderiv_C_mul, eval₂_mul, eval₂_C,
      mvpoly_aeval_of_matrix_lem_2]
    have h_step_7837 : M *ᵥ ![0, 1, 0] = x := by simp [h_step_54861]
    simp only [RingHom.coe_id, Matrix.map_id, h_step_7837, id]
    simpa [hM] using c.isUnit.mul ht
  obtain ⟨Y, ρ, h_step_33655, h_step_40752, h_step_42392⟩ := (hB δ O G' hhom).1 aux_sym_6647 h_step_31858
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hMdet, c, Y, ?_, hhom, h_step_27032, ?_, h_step_33655, h_step_40752, ρ, h_step_42392⟩
  · change M *ᵥ ![0, 1, 0] = x
    simp [h_step_54861]
  · change G'.coeff _ = 1
    rw [coeff_finsupp_eq_lem_7 hhom, hG', eval_mul, heval, h_step_54861]
    simp [c]
