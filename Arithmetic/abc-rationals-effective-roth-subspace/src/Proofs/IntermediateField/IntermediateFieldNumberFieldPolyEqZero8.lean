import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly96
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_zero_lem_1064 : coeffSumDef_2 (0 : (𝓞 K)[X][X]) = 0 := by
  simp [coeffSumDef_2]

private theorem aux_le_lem_8068 : coeffSumDef_2 (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using aux_le_lem_3822 (1 : (𝓞 K)[X][X]) 0

private theorem aux_eq_lem_4217 (P : (𝓞 K)[X][X]) : coeffSumDef_2 (-P) = coeffSumDef_2 P := by
  simp [coeffSumDef_2, house]

private theorem coeff_le_lem_13 (P : (𝓞 K)[X][X]) (i : ℕ) : coeffSumDef_2 (C (P.coeff i)) ≤
    coeffSumDef_2 P := by
  rw [coeff_sum_eq_lem_5]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support,
        house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using aux_le_lem_2046 P

private theorem prod_le_of_finset_lem_11 {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    coeffSumDef_2 (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, coeffSumDef_2 (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_le_lem_8068
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (aux_le_lem_5221 _ _).trans (mul_le_mul_of_nonneg_left ih (aux_le_lem_2046 _))

private theorem aux_le_lem_4056 {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (d : ℕ) (H : ℝ)
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hh : ∀ i j, coeffSumDef_2 (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ coeffSumDef_2 (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have h_step_56076 : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases h_step_56076 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive coeffSumDef_2 aux_eq_zero_lem_1064.le aux_le_lem_2549 _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), coeffSumDef_2 (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : coeffSumDef_2 (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (prod_le_of_finset_lem_11 _ _).trans ((Finset.prod_le_prod₀ (fun i _ => aux_le_lem_2046 _)
              fun i _ => hh (σ i) i).trans (by simp))
          rcases h_step_56076 (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, aux_eq_lem_4217]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem aux_le_lem_5263 (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ) (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have aux_sym_5513 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have aux_sym_5336 : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)),
        sq_nonneg ((δ : ℝ) - 1)]
  have aux_sym_5555 : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have h_step_35120 : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have aux_sym_10106 : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) h_step_35120 6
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
    (one_le_mul_of_one_le_of_one_le aux_sym_5513 (one_le_pow₀ (by nlinarith))) he
  have h_step_22664 : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have aux_sym_8159 : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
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
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ h_step_22664 hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) aux_sym_8159 _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_5555 hΛ]

private theorem of_poly_exp_lem_2 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (aux_sym_8921 : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ coeffSumDef_2 (C (P.coeff i)) ≤ Real.exp Λ) : AuxNs302 P n Λ := by
  refine ⟨aux_sym_8921, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := coeff_le_lem_19 (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

theorem aux_ne_zero_lem_793 (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h_step_16576 : g.Monic)
    (hN : 1 ≤ g.natDegree) (h_step_9379 : g.natDegree ≤ δ)
    (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L), Function.Injective φ ∧
        (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]), g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      AuxNs302 B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧
          AuxNs302 (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with h_step_50861
  have hδ : 1 ≤ δ := hN.trans h_step_9379
  have aux_sym_5513 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have h_step_9775 : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have h_step_46660 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans h_step_9379))
  have h_step_13589 : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) :
        (𝓞 K)[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le aux_sym_5513 (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have h_step_37854 : 0 ≤ A := zero_le_one.trans hA1
  have hgs : coeffSumDef_2 g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := exp_le_lem_158 (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨h_step_9379.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : coeffSumDef_2 g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right aux_sym_5513 hQ]
  have h_step_51362 : coeffSumDef_2 (derivative g) ≤ A := by
    refine (poly_le_lem_151 g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast h_step_9379) hgs (aux_le_lem_2046 g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have aux_sym_6647 : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧ coeffSumDef_2 (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [aux_eq_zero_lem_1064, h_step_37854]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ coeffSumDef_2 (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (coeff_le_lem_13 _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧
      coeffSumDef_2 (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨h_step_13589 k, (coeff_le_lem_13 _ _).trans h_step_51362⟩
  have h_step_35757 : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ coeffSumDef_2 (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, aux_sym_6647]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, aux_sym_6647]
  have h_step_28212 : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        coeffSumDef_2 (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact aux_le_lem_8068.trans hA1⟩
      · exact aux_sym_6647
    · exact h_step_35757 a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      coeffSumDef_2 (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := aux_le_lem_4056 (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (h_step_28212 i j a b).1) (fun a b => (h_step_28212 i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (aux_le_lem_5263 δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have h_step_40335 : Δ = S.det := rfl
  obtain ⟨h_step_42885, h_step_33472⟩ := aux_le_lem_4056 S (δ ^ 2) A (fun i j => (h_step_35757 i j).1) (fun i j => (h_step_35757 i j).2)
  rw [← h_step_40335] at h_step_42885 h_step_33472
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with aux_sym_6589
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have h_step_2030 : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have h_step_27139 : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, aux_sym_6589] using h_step_2030
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have h_step_44624 : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have h_step_24246 : (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
      finSumFinEquiv).repr Y = S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have h_step_49134 : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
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
          rw [h_step_24246]; simp [Matrix.mulVec, dotProduct, aux_sym_6589]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← h_step_27139]; ring⟩, ?_, ?_, ?_⟩
  ·
    intro h0
    have hfN : (g.map φ).natDegree = N := h_step_16576.natDegree_map φ
    have aux_sym_2511 : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by
      rw [aux_sym_2511]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (h_step_16576.map φ).coeff_natDegree
    have h_step_51411 : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← aux_sym_2511, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← h_step_51411, h0, map_zero])
  · refine of_poly_exp_lem_2 h_step_46660 ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => h_step_44624 k (by omega))
      fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := h_step_49134 k hk
      rw [hi]
      exact hadj _ _
    · rw [h_step_44624 k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [aux_eq_zero_lem_1064] using (Real.exp_pos _).le⟩
  · refine of_poly_exp_lem_2 h_step_46660 (by rw [natDegree_C]; exact Nat.zero_le _) fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨h_step_42885.trans hnd, h_step_33472.trans (aux_le_lem_5263 δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [aux_eq_zero_lem_1064] using (Real.exp_pos _).le⟩

end aux_sym_4781.AuxNs4211
