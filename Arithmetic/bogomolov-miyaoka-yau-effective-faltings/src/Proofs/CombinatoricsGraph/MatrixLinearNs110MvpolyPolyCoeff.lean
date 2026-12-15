import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial


namespace CombinatoricsGraphNs856

variable {R : Type*} [CommRing R]

def mvpolyPolyCoeffDef_30 (p : R[X]) (d : ℕ) (t : R) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i * (1 + C t * X) ^ (d - i)

def IsMvpolyPolyCoeffLePred16 (p : R[X]) (d : ℕ) (t : R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i *
    (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) ^ (d - i)

lemma mvpoly_poly_nat_deg_le_lem_10 (t : R) : (1 + C t * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_le_iff, true_and]
  exact natDegree_C_mul_le _ _ |>.trans natDegree_X_le

lemma mvpoly_poly_eq_lem_1918 (t : R) : (1 + C t * X).homogenize 1 =
    MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0 := by
  rw [homogenize_add, homogenize_one, homogenize_C_mul, homogenize_X one_ne_zero]
  simp

lemma combinatorics_graph_eq_of_nat_deg_lem_12 {q : R[X]} (hq : q.natDegree ≤ 1) (k : ℕ) :
    (q ^ k).homogenize k = q.homogenize 1 ^ k := by
  induction k with
  | zero => simp [homogenize_one]
  | succ k ih =>
    have hk : (q ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hq)
    rw [pow_succ, homogenize_mul _ _ hk hq, ih, pow_succ]

lemma combinatorics_graph_eq_lem_3128 (p : R[X]) (d : ℕ) (t : R) :
    (mvpolyPolyCoeffDef_30 p d t).homogenize d = IsMvpolyPolyCoeffLePred16 p d t := by
  unfold mvpolyPolyCoeffDef_30 IsMvpolyPolyCoeffLePred16
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := homogenize_mul (X ^ i) ((1 + C t * X) ^ (d - i)) (m := i) (n := d - i)
    (natDegree_X_pow_le i)
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - i) (mvpoly_poly_nat_deg_le_lem_10 t)))
  rw [show i + (d - i) = d by omega] at hm
  rw [mul_assoc, homogenize_C_mul, hm, homogenize_X_pow le_rfl,
    combinatorics_graph_eq_of_nat_deg_lem_12 (mvpoly_poly_nat_deg_le_lem_10 t), mvpoly_poly_eq_lem_1918]
  simp [mul_assoc]

lemma nat_deg_le_lem_248 (p : R[X]) (d : ℕ) (t : R) : (mvpolyPolyCoeffDef_30 p d t).natDegree ≤ d := by
  unfold mvpolyPolyCoeffDef_30
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (C (p.coeff i) * X ^ i).natDegree + ((1 + C t * X) ^ (d - i)).natDegree :=
        natDegree_mul_le
    _ ≤ i + (d - i) * 1 := add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le i))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (mvpoly_poly_nat_deg_le_lem_10 t)))
    _ = d := by omega

lemma mvpoly_poly_coeff_eq_lem_204 (p : R[X]) (n : ℕ) :
    MvPolynomial.eval ![1, 0] (p.homogenize n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [homogenize_add, hp, hq]
  | monomial k r =>
    rcases lt_or_ge n k with h | h
    · rw [homogenize_monomial_of_lt h, coeff_monomial]
      simp [h.ne']
    · rw [homogenize_monomial h, MvPolynomial.eval_monomial, coeff_monomial]
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp [Finsupp.prod_fintype]
      · simp [Finsupp.prod_fintype, hlt.ne, Nat.sub_ne_zero_of_lt hlt]

lemma coeff_sum_mem_lem_8 (p : R[X]) (d : ℕ) (t : R) :
    (mvpolyPolyCoeffDef_30 p d t).coeff d = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
  rw [← mvpoly_poly_coeff_eq_lem_204, combinatorics_graph_eq_lem_3128]
  simp [IsMvpolyPolyCoeffLePred16]

lemma mvpoly_poly_mem_of_nat_deg_lem {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    p.homogenize d = ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogenize_C_mul, homogenize_X_pow hi, mul_assoc]

lemma mvpoly_poly_eq_of_nat_deg_lem_6 {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t : R) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]
      (IsMvpolyPolyCoeffLePred16 p d t) = p.homogenize d := by
  rw [mvpoly_poly_mem_of_nat_deg_lem hp]
  simp [IsMvpolyPolyCoeffLePred16, MvPolynomial.algebraMap_eq]

lemma mvpoly_poly_eq_of_nat_deg_lem_12 {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t x y : R) :
    MvPolynomial.eval ![x, y - t * x] (IsMvpolyPolyCoeffLePred16 p d t) =
      MvPolynomial.eval ![x, y] (p.homogenize d) := by
  rw [mvpoly_poly_mem_of_nat_deg_lem hp]
  simp [IsMvpolyPolyCoeffLePred16]

end CombinatoricsGraphNs856


namespace CombinatoricsGraphNs856

lemma mvpoly_poly_eq_lem_824 {K : Type*} [Field K] (t : K) :
    (MvPolynomial.aeval ![X, 1 + C t * X]).comp (MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]) =
      (MvPolynomial.aeval ![X, (1 : K[X])] : MvPolynomial (Fin 2) K →ₐ[K] K[X]) := by
  rw [MvPolynomial.comp_aeval]
  congr 1
  funext i
  fin_cases i <;> simp [Polynomial.algebraMap_eq]

lemma combinatorics_graph_prop_of_nat_deg_lem_4 {K : Type*} [Field K] {p : K[X]} {d : ℕ} {t : K} (hp : p.natDegree ≤ d)
    (hd : (mvpolyPolyCoeffDef_30 p d t).natDegree = d) (hG : Squarefree (p.homogenize d)) :
    Squarefree (mvpolyPolyCoeffDef_30 p d t) := by
  set S : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0] with hS
  have h_step_hyp_16948 : S ((mvpolyPolyCoeffDef_30 p d t).homogenize d) = p.homogenize d := by
    rw [combinatorics_graph_eq_lem_3128, hS, mvpoly_poly_eq_of_nat_deg_lem_6 hp]
  have core_arithmetic_eq_zero_lem_46 : mvpolyPolyCoeffDef_30 p d t ≠ 0 := by
    intro h
    rw [h, homogenize_zero, map_zero] at h_step_hyp_16948
    rw [← h_step_hyp_16948] at hG
    exact not_squarefree_zero hG
  intro a ⟨b, hb⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hb; exact core_arithmetic_eq_zero_lem_46 hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb; exact core_arithmetic_eq_zero_lem_46 hb
  have IsPolyCoeffNatDegLePred6 : a.natDegree + a.natDegree + b.natDegree = d := by
    rw [← hd, hb, natDegree_mul (mul_ne_zero ha ha) polynomial_rings_eq_lem_496, natDegree_mul ha ha]
  have key : (mvpolyPolyCoeffDef_30 p d t).homogenize d = a.homogenize a.natDegree *
      a.homogenize a.natDegree * b.homogenize b.natDegree := by
    rw [hb, ← IsPolyCoeffNatDegLePred6, homogenize_mul _ _ natDegree_mul_le le_rfl, homogenize_mul _ _ le_rfl le_rfl]
  rw [key, map_mul, map_mul] at h_step_hyp_16948
  have hu : IsUnit (S (a.homogenize a.natDegree)) :=
    hG _ ⟨S (b.homogenize b.natDegree), h_step_hyp_16948.symm⟩
  have hψ : MvPolynomial.aeval ![X, 1 + C t * X] (S (a.homogenize a.natDegree)) = a := by
    rw [← AlgHom.comp_apply, hS, mvpoly_poly_eq_lem_824, aeval_homogenize_X_one _ le_rfl]
  rw [← hψ]
  exact hu.map _

lemma discr_ne_zero_lem_2 {f : ℤ[X]} (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    f.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h, discr_C]
    exact one_ne_zero
  · have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
      PerfectField.separable_iff_squarefree.mpr hf
    have hres := resultant_ne_zero _ _ ((separable_def _).mp hsep)
    have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) _
    have h_finrank_le_hyp_42 : (derivative (f.map (Int.castRingHom ℚ))).natDegree = f.natDegree - 1 := by
      rw [natDegree_derivative, IsPolyCoeffNatDegLePred6]
    rw [h_finrank_le_hyp_42, IsPolyCoeffNatDegLePred6, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp h)] at hres
    intro hd
    apply hres
    simp [hd]

lemma coeff_sum_ne_zero_of_nat_deg_lem {p : ℤ[X]} {d : ℕ} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) :
    ∃ t : ℕ, t ≤ d ∧ ∑ i ∈ Finset.range (d + 1), p.coeff i * (t : ℤ) ^ (d - i) ≠ 0 := by
  set h : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i) with hh
  have heval : ∀ t : ℤ, h.eval t = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
    intro t
    simp [hh, eval_finsetSum]
  have IsPolyCoeffNatDegLePred6 : h.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have matrix_linear_eq_zero_lem_1390 : p.natDegree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpd)
  have hcoeff : h.coeff (d - p.natDegree) = p.leadingCoeff := by
    rw [hh, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      rfl
    · intro i hi coeff_ne_zero_of_val_lem
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hn
      exact absurd matrix_linear_eq_zero_lem_1390 hn
  have h0 : h ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hp hcoeff.symm
  by_contra H
  push_neg at H
  have hcard := Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ)) (s := Finset.range (d + 1))
    (t := h.roots.toFinset) (fun t ht => by
      have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, heval]
      exact H t ht) (fun a _ b _ hab => by simpa using hab)
  have := (Multiset.toFinset_card_le h.roots).trans ((card_roots' h).trans IsPolyCoeffNatDegLePred6)
  simp at hcard
  omega

def IsCoeffLePred (q : ℤ[X]) : Prop := ∀ k, 0 ≤ q.coeff k

lemma coeff_eq_lem_400 {p q : ℤ[X]} (hp : IsCoeffLePred p) (hq : IsCoeffLePred q) : IsCoeffLePred (p * q) :=
  fun k => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma coeff_abs_le_lem_16 {q : ℤ[X]} (hq : IsCoeffLePred q) (n : ℕ) : IsCoeffLePred (q ^ n) := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact coeff_eq_lem_400 ih hq

lemma coeff_nat_deg_le_lem_22 {q : ℤ[X]} (hq : IsCoeffLePred q) (k : ℕ) : q.coeff k ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ q.natDegree
  · exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact Finset.sum_nonneg fun i _ => hq i

lemma coeff_le_lem_182 (d t i k : ℕ) (ht : t ≤ d) :
    0 ≤ (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ∧
      (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ≤ ((d : ℤ) + 1) ^ d := by
  have matrixLinearDef_1242 : IsCoeffLePred (1 + C (t : ℤ) * X) := fun k => by
    rw [coeff_add, coeff_one, coeff_C_mul_X]
    split_ifs <;> positivity
  have hX : IsCoeffLePred (X ^ i : ℤ[X]) := fun k => by
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  have hN := coeff_eq_lem_400 hX (coeff_abs_le_lem_16 matrixLinearDef_1242 (d - i))
  refine ⟨hN k, (coeff_nat_deg_le_lem_22 hN k).trans ?_⟩
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_add, eval_one, eval_C, mul_one]
  calc (1 + (t : ℤ)) ^ (d - i) ≤ ((d : ℤ) + 1) ^ (d - i) :=
        pow_le_pow_left₀ (by positivity) (by omega) _
    _ ≤ ((d : ℤ) + 1) ^ d := pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)

lemma coeff_abs_le_lem_48 (p : ℤ[X]) (d t : ℕ) (ht : t ≤ d) (L : ℝ)
    (hL : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L) (k : ℕ) :
    |((mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff k : ℝ)| ≤ ((d : ℝ) + 1) ^ (d + 1) * L := by
  have h_le_hyp_4022 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (Nat.zero_le _))
  have hc : (mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff k = ∑ i ∈ Finset.range (d + 1),
      p.coeff i * (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k := by
    simp [mvpolyPolyCoeffDef_30, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hc]
  push_cast
  calc _ ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ) *
        ((X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), L * ((d : ℝ) + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨h0, h1⟩ := coeff_le_lem_182 d t i k ht
        rw [abs_mul]
        refine mul_le_mul (hL i hi) ?_ (abs_nonneg _) h_le_hyp_4022
        rw [abs_of_nonneg (by exact_mod_cast h0)]
        exact_mod_cast h1
    _ = ((d : ℝ) + 1) ^ (d + 1) * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma mvpoly_poly_nat_deg_le_lem_54 (q : ℤ[X]) (d : ℕ) :
    (MvPolynomial.aeval ![X, (1 : ℤ[X])] (q.homogenize d)).natDegree ≤ d := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' : m 0 + m 1 = d := by
    rw [MvPolynomial.mem_support_iff, coeff_homogenize] at hm
    by_contra coeff_ne_zero_of_val_lem
    exact hm (if_neg coeff_ne_zero_of_val_lem)
  rw [Polynomial.algebraMap_eq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma combinatorics_graph_eq_lem_3496 (p : ℤ[X]) (d : ℕ) (t : ℤ) :
    (mvpolyPolyCoeffDef_30 p d t).map (Int.castRingHom ℚ) =
      mvpolyPolyCoeffDef_30 (p.map (Int.castRingHom ℚ)) d (t : ℚ) := by
  simp [mvpolyPolyCoeffDef_30, Polynomial.map_sum, coeff_map]

end CombinatoricsGraphNs856

theorem CombinatoricsGraphNs856 : MatrixLinearNs1256 := by
  intro _ d
  refine ⟨((d : ℝ) + 1) ^ (d + 1),
    one_le_pow₀ (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]), ?_⟩
  intro G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_step_hyp_13888
  have h_dvd_hyp_36 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_step_hyp_13888.symm
  have hpd : p.natDegree ≤ d := by
    have := CombinatoricsGraphNs856.mvpoly_poly_nat_deg_le_lem_54 p d
    rwa [h_dvd_hyp_36, ← h_step_hyp_13888] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_dvd_hyp_36
    rw [← h_dvd_hyp_36, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := CombinatoricsGraphNs856.coeff_sum_ne_zero_of_nat_deg_lem hp0 hpd
  have hfc : (CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [CombinatoricsGraphNs856.coeff_sum_mem_lem_8]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (CombinatoricsGraphNs856.nat_deg_le_lem_248 p d t) hfc
  have core_arithmetic_eq_zero_lem_46 : CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_step_hyp_32776 : Squarefree ((CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3496]
    refine CombinatoricsGraphNs856.combinatorics_graph_prop_of_nat_deg_lem_4 (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3496,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_dvd_hyp_36]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_dvd_hyp_36, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  refine ⟨CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d t, t, htd, core_arithmetic_eq_zero_lem_46, hfd,
    CombinatoricsGraphNs856.discr_ne_zero_lem_2 h_step_hyp_32776, ?_, ?_⟩
  · unfold size
    rcases (CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).support.eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L :=
        mul_nonneg (by positivity) ((abs_nonneg _).trans (hLp 0 (Nat.zero_le _)))
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem
        (fun i => ((CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact CombinatoricsGraphNs856.coeff_abs_le_lem_48 p d t htd L hLp k
  · intro x y
    rw [CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3128, CombinatoricsGraphNs856.mvpoly_poly_eq_of_nat_deg_lem_12 hpd, h_dvd_hyp_36]

end Arithmetic2.MilnorWood.MatrixLinearNs110
