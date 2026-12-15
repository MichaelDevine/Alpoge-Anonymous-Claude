import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolySuppPart2
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private theorem artin_galois_eq_zero_lem_460 : IsMvpolyPolySuppLePred4 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [IsMvpolyPolySuppLePred4]

private theorem mvpoly_poly_le_lem_268 : IsMvpolyPolySuppLePred4 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using polynomial_rings_le_of_mvpoly_poly_lem_54 (1 : (𝓞 K)[X][X]) 0

private theorem mvpoly_poly_supp_le_lem_56 (P : (𝓞 K)[X][X]) : IsMvpolyPolySuppLePred4 (-P) = IsMvpolyPolySuppLePred4 P := by
  simp [IsMvpolyPolySuppLePred4, house]

private theorem supp_coeff_le_lem_2 (P : (𝓞 K)[X][X]) (i : ℕ) : IsMvpolyPolySuppLePred4 (C (P.coeff i)) ≤
    IsMvpolyPolySuppLePred4 P := by
  rw [supp_coeff_sum_mem_lem_2]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support,
        house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using mvpoly_poly_supp_le_lem_44 P

private theorem prod_le_lem_66 {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    IsMvpolyPolySuppLePred4 (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred4 (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_le_lem_268
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul_of_nonneg_left ih (mvpoly_poly_supp_le_lem_44 _))

private theorem det_nat_deg_le_of_matrix_lem {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (d : ℕ) (H : ℝ)
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hh : ∀ i j, IsMvpolyPolySuppLePred4 (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ IsMvpolyPolySuppLePred4 (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have h_step_hyp_63322 : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases h_step_hyp_63322 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred4 artin_galois_eq_zero_lem_460.le polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), IsMvpolyPolySuppLePred4 (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : IsMvpolyPolySuppLePred4 (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (prod_le_lem_66 _ _).trans ((Finset.prod_le_prod₀ (fun i _ => mvpoly_poly_supp_le_lem_44 _)
              fun i _ => hh (σ i) i).trans (by simp))
          rcases h_step_hyp_63322 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, mvpoly_poly_supp_le_lem_56]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem exp_le_lem_332 (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ) (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have prop_fld_1140 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have linear_recurrence_eq_lem_486 : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)),
        sq_nonneg ((δ : ℝ) - 1)]
  have linear_recurrence_eq_lem_500 : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have h_abs_hyp_96 : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have core_arithmetic_eq_lem_23628 : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) h_abs_hyp_96 6
      _ = Real.exp (3 * ((δ : ℝ) + 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) ≤ 2 * ((δ : ℝ) + 2) ^ 6 := by
    have a : (δ : ℝ) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have b : (δ : ℝ) ^ 2 + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have c : (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 2 + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (((δ : ℝ) + 2) ^ 2) ^ 2 := by
      gcongr
    nlinarith
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le prop_fld_1140 (one_le_pow₀ (by nlinarith))) he
  have h_step_hyp_25644 : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
    calc 2 * (δ : ℝ) * A = 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) * Real.exp Λ := by
          rw [hA]; ring
      _ ≤ 2 * ((δ : ℝ) + 2) ^ 6 * Real.exp Λ := by gcongr
      _ ≤ Real.exp 1 * Real.exp (3 * ((δ : ℝ) + 2)) * Real.exp Λ := by gcongr
      _ = Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by rw [← Real.exp_add, ← Real.exp_add]
  have hfac : (Nat.factorial n : ℝ) ≤ (2 * (δ : ℝ)) ^ n := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (2 * (δ : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) n
  calc (Nat.factorial n : ℝ) * A ^ n ≤ (2 * (δ : ℝ)) ^ n * A ^ n := by gcongr
    _ = (2 * (δ : ℝ) * A) ^ n := (mul_pow (2 * (δ : ℝ)) A n).symm
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ h_step_hyp_25644 hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) matrix_linear_eq_of_mvpoly_poly_lem_444 _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_500 hΛ]

private theorem artin_galois_prop_of_exp_coeff_lem_2 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (IsPolyCoeffNatDegLePred6 : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ IsMvpolyPolySuppLePred4 (C (P.coeff i)) ≤ Real.exp Λ) : Sized2 P n Λ := by
  refine ⟨IsPolyCoeffNatDegLePred6, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := coeff_le_of_mvpoly_poly_lem_24 (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

theorem mvpoly_poly_exists_lem_204 (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h_step_hyp_18768 : g.Monic)
    (hN : 1 ≤ g.natDegree) (h_le_hyp_2556 : g.natDegree ≤ δ)
    (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L), Function.Injective φ ∧
        (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]), g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      Sized2 B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧
          Sized2 (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with h_step_hyp_57466
  have hδ : 1 ≤ δ := hN.trans h_le_hyp_2556
  have prop_fld_1140 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have h_abs_le_hyp_62 : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have h_eq_hyp_8132 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans h_le_hyp_2556))
  have h_le_hyp_3746 : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) :
        (𝓞 K)[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le prop_fld_1140 (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have h_ne_zero_hyp_1368 : 0 ≤ A := zero_le_one.trans hA1
  have hgs : IsMvpolyPolySuppLePred4 g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := exp_le_lem_288 (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨h_le_hyp_2556.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : IsMvpolyPolySuppLePred4 g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right prop_fld_1140 hQ]
  have h_mem_hyp_3992 : IsMvpolyPolySuppLePred4 (derivative g) ≤ A := by
    refine (deriv_nat_deg_le_lem_4 g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast h_le_hyp_2556) hgs (mvpoly_poly_supp_le_lem_44 g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have witt_subspace_eq_zero_lem_174 : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧ IsMvpolyPolySuppLePred4 (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [artin_galois_eq_zero_lem_460, h_ne_zero_hyp_1368]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ IsMvpolyPolySuppLePred4 (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (supp_coeff_le_lem_2 _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧
      IsMvpolyPolySuppLePred4 (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨h_le_hyp_3746 k, (supp_coeff_le_lem_2 _ _).trans h_mem_hyp_3992⟩
  have h_step_hyp_40496 : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ IsMvpolyPolySuppLePred4 (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, witt_subspace_eq_zero_lem_174]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, witt_subspace_eq_zero_lem_174]
  have h_det_eq_hyp_6 : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        IsMvpolyPolySuppLePred4 (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact mvpoly_poly_le_lem_268.trans hA1⟩
      · exact witt_subspace_eq_zero_lem_174
    · exact h_step_hyp_40496 a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      IsMvpolyPolySuppLePred4 (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := det_nat_deg_le_of_matrix_lem (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (h_det_eq_hyp_6 i j a b).1) (fun a b => (h_det_eq_hyp_6 i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (exp_le_lem_332 δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have h_le_hyp_11266 : Δ = S.det := rfl
  obtain ⟨h_nat_deg_le_hyp_90, h_eq_hyp_5818⟩ := det_nat_deg_le_of_matrix_lem S (δ ^ 2) A (fun i j => (h_step_hyp_40496 i j).1) (fun i j => (h_step_hyp_40496 i j).2)
  rw [← h_le_hyp_11266] at h_nat_deg_le_hyp_90 h_eq_hyp_5818
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with core_arithmetic_eq_lem_15176
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have h_eq_hyp_322 : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have h_step_hyp_30744 : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, core_arithmetic_eq_lem_15176] using h_eq_hyp_322
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have h_coeff_le_hyp_10 : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have h_step_hyp_27416 : (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
      finSumFinEquiv).repr Y = S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have h_step_hyp_55490 : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
    intro k hk
    refine ⟨finSumFinEquiv (Sum.inl ⟨k, hk⟩), ?_⟩
    calc B.coeff k = (degreeLT.basis (𝓞 K)[X] N).repr Y.1 ⟨k, hk⟩ := by rw [degreeLT.basis_repr]
      _ = ((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).repr Y
          (Sum.inl ⟨k, hk⟩) :=
          (Basis.prod_repr_inl _ _ _ _).symm
      _ = ((((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
            finSumFinEquiv).repr Y) (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) := by
          rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      _ = ∑ j, S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) j * (1 : (𝓞 K)[X][X]).coeff j := by
          rw [h_step_hyp_27416]; simp [Matrix.mulVec, dotProduct, core_arithmetic_eq_lem_15176]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← h_step_hyp_30744]; ring⟩, ?_, ?_, ?_⟩
  ·
    intro h0
    have hfN : (g.map φ).natDegree = N := h_step_hyp_18768.natDegree_map φ
    have diff_deriv_eq_lem_12 : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by
      rw [diff_deriv_eq_lem_12]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (h_step_hyp_18768.map φ).coeff_natDegree
    have h_eq_hyp_8970 : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← diff_deriv_eq_lem_12, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← h_eq_hyp_8970, h0, map_zero])
  · refine artin_galois_prop_of_exp_coeff_lem_2 h_eq_hyp_8132 ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => h_coeff_le_hyp_10 k (by omega))
      fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := h_step_hyp_55490 k hk
      rw [hi]
      exact hadj _ _
    · rw [h_coeff_le_hyp_10 k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [artin_galois_eq_zero_lem_460] using (Real.exp_pos _).le⟩
  · refine artin_galois_prop_of_exp_coeff_lem_2 h_eq_hyp_8132 (by rw [natDegree_C]; exact Nat.zero_le _) fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨h_nat_deg_le_hyp_90.trans hnd, h_eq_hyp_5818.trans (exp_le_lem_332 δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [artin_galois_eq_zero_lem_460] using (Real.exp_pos _).le⟩

end ExplicitBounds.ArtinGaloisNs1930
