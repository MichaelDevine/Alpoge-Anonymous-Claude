import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.ArtinGalois.YMatrixLinearMvpoly
import Proofs.PolynomialRings.WMvpolyPolyTot
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs510.Y
open MvPolynomial Set UniformPoints2.W UniformPoints2.PolynomialRingsNs1966.W
theorem mvpoly_poly_le_lem_288 {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : MatrixLinearNs2212.PolynomialRingsNs8 g (X i - X j : MvPolynomial σ PolynomialRingsNs.ArtinGaloisStruct462) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using MatrixLinearNs2212.artin_galois_eq_zero_lem_864 (g := g) (by omega)
  · simpa using MatrixLinearNs2212.deg_le_lem_48 o
  · simpa using MatrixLinearNs2212.artin_galois_le_lem_1626 (q := -1) (g := g) (by simp; omega)
  · simpa using MatrixLinearNs2212.artin_galois_eq_zero_lem_864 (g := g) (by omega)
theorem matrix_linear_iff_of_submodule_lem_24 (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : UniformBounds.GeneralPosition.CutOutInWeight σ X) : UniformBounds.GeneralPosition.CutOutInWeight (MatrixLinearNs2212.U 9 (MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 σ))) (core_arithmetic_eq_lem_154 (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, artinGaloisDef_1138, hg⟩ := UniformPoints2.CombinatoricsGraphNs196.abs_sum_le_of_matrix_det_lem T d
  choose a ha using fun i => mvpoly_poly_tot_deg_exists_lem (d _ (artinGaloisDef_1138 i))
  have : Algebra.IsAlgebraic ℚ PolynomialRingsNs.ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra PolynomialRingsNs.ArtinGaloisStruct462 k := (IsAlgClosed.lift (R := ℚ) (S := PolynomialRingsNs.ArtinGaloisStruct462) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have core_arithmetic_ne_zero_lem_70 := Nat.le_mul_self ((σ + 1) ^ σ)
  have matrix_linear_le_lem_512 := Nat.mul_le_mul_right σ l
  have mvpolyPolyIdealDef_138 : ∀ i : Fin n, MatrixLinearNs2212.PolynomialRingsNs8 (matrix_linear_le_lem_4 σ) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((coeff_tot_deg_le_lem_4 i).trans (by unfold matrix_linear_le_lem_4; omega)), fun m => by
      rw [coeff_map]
      exact MatrixLinearNs2212.artin_galois_le_lem_1626 ((mvpoly_poly_ideal_eq_zero_lem_2 i m).trans_lt (by unfold matrix_linear_le_lem_4; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = eval x (g i) := fun i x => by
    rw [ha, card_eq_lem_386]
    simp
  have core_arithmetic_iff_lem_736 := Nat.le_mul_self σ
  have h_le_hyp_15110 := MatrixLinearNs2212.core_arithmetic_le_lem_1462 9 (matrix_linear_le_lem_4 σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ matrix_linear_le_lem_4 σ ∧ 2 ≤ matrix_linear_le_lem_4 σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold matrix_linear_le_lem_4
    omega
  have h := (h_step_hyp_17284 k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (matrixMatrixDef_114 k _ (Fin N) (matrix_linear_le_lem_4 σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (mvpoly_poly_le_lem_288 cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((mvpolyPolyIdealDef_138 i).core_arithmetic_eq_lem_22754 (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom PolynomialRingsNs.ArtinGaloisStruct462) (threeSiteGhzOrWittVar N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (artinGaloisDef_1138 i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem polynomial_rings_eq_lem_6904 (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (matrix_linear_mem_of_mvpoly_poly_lem_134 : MatrixLinearNs2212.IsFinrankExistsPred134) (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) : UniformPoints2.Y.IsNcardAbsExistsPred24 := by
  refine ⟨fun s => MatrixLinearNs2212.U 9 (MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 (s + s + 1))), fun s => (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 9 _) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (combinatorics_graph_le_lem_2542 _) (AbelianHeightsNs314.computable_eq_lem_30 (j := 1) (.add .coreArithmeticDef_56 .coreArithmeticDef_56)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k k; ⟨K, a, b, e, u⟩
  have := UniformBounds.submoduleDef_248 k K
  have m := MatrixLinearNs2212.core_arithmetic_le_lem_1462 9 (MatrixLinearNs2212.U 9 (matrix_linear_le_lem_4 (s + s + 1)))
  exact ⟨tot_deg_sum_prod_exists_lem (K := K) c fun Y y => (prime_exists_of_ideal_lem_2 h_step_hyp_17284 u (by omega) (mvpoly_poly_tot_deg_exists_lem_46 y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, mvpoly_poly_tot_deg_exists_lem_46 (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => matrix_linear_iff_of_submodule_lem_24 matrixMatrixDef_114 h_step_hyp_17284 u (by omega) (by omega) (by omega) _ (mvpoly_poly_tot_deg_exists_lem_46 y (by omega))⟩
end UniformPoints2.CoreArithmeticNs510.Y
