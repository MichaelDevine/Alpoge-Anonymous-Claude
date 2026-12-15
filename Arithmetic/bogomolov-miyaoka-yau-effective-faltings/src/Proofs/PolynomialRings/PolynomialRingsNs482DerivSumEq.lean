import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

private theorem deriv_sum_eq_lem_36 {R : Type} [CommRing R] (g : Fin 3 → PolynomialRingsNs232 R) (H : PolynomialRingsNs232 R)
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

private theorem polynomial_rings_eq_of_matrix_lem_60 {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : PolynomialRingsNs232 O) :
    eval₂ φ y (aeval (M.map C *ᵥ X) H) = eval₂ φ (M.map φ *ᵥ y) H := by
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext r
  simp [mulVec, dotProduct]

private theorem deriv_sum_eq_of_matrix_lem {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (M : Matrix (Fin 3) (Fin 3) O) (y : Fin 3 → L) (H : PolynomialRingsNs232 O) (i : Fin 3) :
    eval₂ φ y (pderiv i (aeval (M.map C *ᵥ X) H)) =
      ∑ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k H) * φ (M k i) := by
  rw [deriv_sum_eq_lem_36, ← coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, coe_eval₂Hom, polynomial_rings_eq_of_matrix_lem_60]
  congr 1
  simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]
  fin_cases i <;> simp

private theorem coeff_eq_lem_446 {R : Type} [CommRing R] {δ : ℕ} {H : PolynomialRingsNs232 R}
    (hH : H.IsHomogeneous δ) : H.coeff (Finsupp.single 2 δ) = eval (Pi.single 2 1) H := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 2 δ)]
  · simp [Fin.prod_univ_three]
  · intro d _ hd
    by_cases IsPolyCoeffNatDegLePred6 : d.degree = δ
    · have matrix_linear_le_lem_662 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hd
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, h.1, h.2] at IsPolyCoeffNatDegLePred6
        ext j
        fin_cases j <;> simp [h.1, h.2, ← IsPolyCoeffNatDegLePred6]
      rcases matrix_linear_le_lem_662 with h | h <;> simp [Fin.prod_univ_three, zero_pow h]
    · simp [hH.coeff_eq_zero IsPolyCoeffNatDegLePred6]
  · intro h
    simp [notMem_support_iff.mp h]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 {k : Type} [Field k] {n : ℕ} (P : PolynomialRingsNs232 k) (hP : P ≠ 0)
    (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ n) (hn : (n.factorial : k) ≠ 0) : ∃ w, eval w P ≠ 0 := by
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
  exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans IsPolyCoeffNatDegLePred6)

private theorem lin_indep_prop_of_matrix_lem_2 {O : Type} [CommRing O] [IsLocalRing O] {δ : ℕ} {G : PolynomialRingsNs232 O}
    {x : Fin 3 → O} (hG : G.IsHomogeneous δ) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsSmoothForm G) (hx : eval x G = 0)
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
  have matrixLinearDef_1242 : ∀ (c : Fin 3 → O) (w : Fin 3 → IsLocalRing.ResidueField O),
      eval w (∑ k, C (ρ (c k)) * X k) = ∑ k, ρ (c k) * w k := by
    intro c w
    simp
  have coeff_ne_zero_of_val_lem : ∀ c : Fin 3 → O, (∃ m, IsUnit (c m)) → (∑ k, C (ρ (c k)) * X k) ≠ 0 := by
    rintro c ⟨m, hm⟩ h
    have := matrixLinearDef_1242 c (Pi.single m 1)
    rw [h, map_zero] at this
    simp [Pi.single_apply] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hm this.symm
  have h_nat_deg_hyp_56 : ∀ c : Fin 3 → O, (∑ k, C (ρ (c k)) * X k).totalDegree ≤ 1 := fun c =>
    (IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k).totalDegree_le
  have h_nonempty_hyp_28 : map ρ G ≠ 0 := by
    intro h
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560 _ ρ (Pi.single 0 1) (by rw [eval₂_eq_eval_map, h, map_zero])
      (fun i => by rw [eval₂_eq_eval_map, ← pderiv_map, h, map_zero, map_zero])
    simpa using congrFun this 0
  have htne : ∃ m, IsUnit (t m) := by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hunit
    have h0 := polynomial_rings_eq_of_mvpoly_poly_lem_560 _ ρ (ρ ∘ x) (by rw [← eval₂_comp, hx, map_zero]) (fun k => by
      rw [← eval₂_comp]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (h k))
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hi (congrFun h0 i)
  obtain ⟨w, hw⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 (n := δ + 2)
    (map ρ G * (∑ k, C (ρ (t k)) * X k) * ∑ k, C (ρ (d k)) * X k)
    (mul_ne_zero (mul_ne_zero h_nonempty_hyp_28 (coeff_ne_zero_of_val_lem t htne)) (coeff_ne_zero_of_val_lem d ⟨l, hjl⟩))
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (hG.map ρ).totalDegree_le (h_nat_deg_hyp_56 t))) (h_nat_deg_hyp_56 d))).trans (by omega))
    (by simpa using (hfac.map ρ).ne_zero)
  choose v core_arithmetic_eq_lem_15176 using fun m => IsLocalRing.residue_surjective (w m)
  have h_eq_hyp_736 : ρ ∘ v = w := funext core_arithmetic_eq_lem_15176
  rw [map_mul, map_mul, matrixLinearDef_1242, matrixLinearDef_1242, eval_map, ← h_eq_hyp_736, ← eval₂_comp] at hw
  refine ⟨Pi.single j 1, v, ?_, ?_, ?_⟩
  · exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    simpa [map_sum, t] using right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  · refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation,
      dotProduct_comm]
    simpa [map_sum, dotProduct] using right_ne_zero_of_mul hw

theorem polynomial_rings_eq_lem_2308 : IsCoreArithmeticEqPred2600 := by
  intro hB δ O _ _ G x hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hunit hfac
  obtain ⟨a, v, core_arithmetic_eq_lem_15176, ht, hd⟩ := lin_indep_prop_of_matrix_lem_2 hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hx hunit hfac
  set M : Matrix (Fin 3) (Fin 3) O := (Matrix.of ![a, x, v])ᵀ with hM
  have hMdet : IsUnit M.det := by
    rw [hM, det_transpose]
    exact hd
  have h_step_hyp_61964 : ∀ y : Fin 3 → O, M *ᵥ y = y 0 • a + y 1 • x + y 2 • v := by
    intro y
    funext r
    simp [hM, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have heval : ∀ (y : Fin 3 → O) (H : PolynomialRingsNs232 O), eval y (aeval (M.map C *ᵥ X) H) = eval (M *ᵥ y) H := by
    intro y H
    simpa using polynomial_rings_eq_of_matrix_lem_60 (RingHom.id O) M y H
  set c : Oˣ := core_arithmetic_eq_lem_15176.unit⁻¹
  set G' : PolynomialRingsNs232 O := C (c : O) * aeval (M.map C *ᵥ X) G with hG'
  have hhom : G'.IsHomogeneous δ := by
    have matrixLinearDef_1242 : ∀ r, ((M.map C *ᵥ X) r : PolynomialRingsNs232 O).IsHomogeneous 1 := fun r =>
      IsHomogeneous.sum _ _ _ fun k _ => by simpa using isHomogeneous_C_mul_X (M r k) k
    have := (isHomogeneous_C _ (c : O)).mul (hG.aeval _ matrixLinearDef_1242)
    rwa [zero_add, one_mul] at this
  have h_step_hyp_30618 : IsSmoothForm G' := by
    intro L _ φ y h0 h1
    have hc : φ c ≠ 0 := (c.isUnit.map φ).ne_zero
    have diff_det_eq_of_matrix_lem_6 : (M.map φ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (hMdet.map φ).ne_zero
    rw [hG', eval₂_mul, eval₂_C, polynomial_rings_eq_of_matrix_lem_60] at h0
    have h_log_height_hyp_54 : ∀ k, eval₂ φ (M.map φ *ᵥ y) (pderiv k G) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      obtain ⟨k, hk⟩ := coeff_ne_zero_of_val_lem
      apply diff_det_eq_of_matrix_lem_6
      rw [← exists_vecMul_eq_zero_iff]
      refine ⟨fun k => eval₂ φ (M.map φ *ᵥ y) (pderiv k G), fun h => hk (congrFun h k), ?_⟩
      funext i
      have := h1 i
      rw [hG', pderiv_C_mul, eval₂_mul, eval₂_C, deriv_sum_eq_of_matrix_lem] at this
      simpa [vecMul, dotProduct] using (mul_eq_zero.mp this).resolve_left hc
    have h_step_hyp_61512 := polynomial_rings_eq_of_mvpoly_poly_lem_560 L φ _ ((mul_eq_zero.mp h0).resolve_left hc) h_log_height_hyp_54
    by_contra hy
    exact diff_det_eq_of_matrix_lem_6 (exists_mulVec_eq_zero_iff.mp ⟨y, hy, h_step_hyp_61512⟩)
  have witt_subspace_eq_zero_lem_174 : eval ![0, 1, 0] G' = 0 := by
    rw [hG', eval_mul, heval, h_step_hyp_61964]
    simp [hx]
  have h_log_height_hyp_54 : IsUnit (deriv_sum_eq_lem_42 G' (![0, 1, 0] : Fin 3 → O) 2) := by
    rw [deriv_sum_eq_lem_42, aeval_def, Algebra.algebraMap_self, hG', pderiv_C_mul, eval₂_mul, eval₂_C,
      deriv_sum_eq_of_matrix_lem]
    have h_step_hyp_8908 : M *ᵥ ![0, 1, 0] = x := by simp [h_step_hyp_61964]
    simp only [RingHom.coe_id, Matrix.map_id, h_step_hyp_8908, id]
    simpa [hM] using c.isUnit.mul ht
  obtain ⟨Y, ρ, h_mem_hyp_2608, h_le_hyp_11368, h_step_hyp_47926⟩ := (hB δ O G' hhom).1 witt_subspace_eq_zero_lem_174 h_log_height_hyp_54
  refine ⟨Matrix.GeneralLinearGroup.mk'' M hMdet, c, Y, ?_, hhom, h_step_hyp_30618, ?_, h_mem_hyp_2608, h_le_hyp_11368, ρ, h_step_hyp_47926⟩
  · change M *ᵥ ![0, 1, 0] = x
    simp [h_step_hyp_61964]
  · change G'.coeff _ = 1
    rw [coeff_eq_lem_446 hhom, hG', eval_mul, heval, h_step_hyp_61964]
    simp [c]
