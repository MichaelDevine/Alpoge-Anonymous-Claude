import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open NumberField Height Module Polynomial


namespace aux_sym_8647

variable {R : Type*} [CommRing R]

def aux_sym_5098 (p : R[X]) (d : ℕ) (t : R) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i * (1 + C t * X) ^ (d - i)

def mvpolyPolyFinsetDef_19 (p : R[X]) (d : ℕ) (t : R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i *
    (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) ^ (d - i)

lemma poly_le_lem_65 (t : R) : (1 + C t * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_le_iff, true_and]
  exact natDegree_C_mul_le _ _ |>.trans natDegree_X_le

lemma mvpoly_lem_224 (t : R) : (1 + C t * X).homogenize 1 =
    MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0 := by
  rw [homogenize_add, homogenize_one, homogenize_C_mul, homogenize_X one_ne_zero]
  simp

lemma eq_of_poly_lem_257 {q : R[X]} (hq : q.natDegree ≤ 1) (k : ℕ) :
    (q ^ k).homogenize k = q.homogenize 1 ^ k := by
  induction k with
  | zero => simp [homogenize_one]
  | succ k ih =>
    have hk : (q ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hq)
    rw [pow_succ, homogenize_mul _ _ hk hq, ih, pow_succ]

lemma eq_of_poly_lem_150 (p : R[X]) (d : ℕ) (t : R) :
    (aux_sym_5098 p d t).homogenize d = mvpolyPolyFinsetDef_19 p d t := by
  unfold aux_sym_5098 mvpolyPolyFinsetDef_19
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := homogenize_mul (X ^ i) ((1 + C t * X) ^ (d - i)) (m := i) (n := d - i)
    (natDegree_X_pow_le i)
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - i) (poly_le_lem_65 t)))
  rw [show i + (d - i) = d by omega] at hm
  rw [mul_assoc, homogenize_C_mul, hm, homogenize_X_pow le_rfl,
    eq_of_poly_lem_257 (poly_le_lem_65 t), mvpoly_lem_224]
  simp [mul_assoc]

lemma poly_le_lem_167 (p : R[X]) (d : ℕ) (t : R) : (aux_sym_5098 p d t).natDegree ≤ d := by
  unfold aux_sym_5098
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (C (p.coeff i) * X ^ i).natDegree + ((1 + C t * X) ^ (d - i)).natDegree :=
        natDegree_mul_le
    _ ≤ i + (d - i) * 1 := add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le i))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (poly_le_lem_65 t)))
    _ = d := by omega

lemma mvpoly_coeff_eq_of_poly_lem_7 (p : R[X]) (n : ℕ) :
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

lemma finset_coeff_eq_of_poly_lem_2 (p : R[X]) (d : ℕ) (t : R) :
    (aux_sym_5098 p d t).coeff d = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
  rw [← mvpoly_coeff_eq_of_poly_lem_7, eq_of_poly_lem_150]
  simp [mvpolyPolyFinsetDef_19]

lemma mvpoly_finset_eq_of_poly_lem {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    p.homogenize d = ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogenize_C_mul, homogenize_X_pow hi, mul_assoc]

lemma mvpoly_aeval_eq_of_poly_lem_4 {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t : R) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]
      (mvpolyPolyFinsetDef_19 p d t) = p.homogenize d := by
  rw [mvpoly_finset_eq_of_poly_lem hp]
  simp [mvpolyPolyFinsetDef_19, MvPolynomial.algebraMap_eq]

lemma mvpoly_eval_of_poly_lem_7 {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t x y : R) :
    MvPolynomial.eval ![x, y - t * x] (mvpolyPolyFinsetDef_19 p d t) =
      MvPolynomial.eval ![x, y] (p.homogenize d) := by
  rw [mvpoly_finset_eq_of_poly_lem hp]
  simp [mvpolyPolyFinsetDef_19]

end aux_sym_8647


namespace aux_sym_8647

lemma poly_alg_hom_lem_12 {K : Type*} [Field K] (t : K) :
    (MvPolynomial.aeval ![X, 1 + C t * X]).comp (MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]) =
      (MvPolynomial.aeval ![X, (1 : K[X])] : MvPolynomial (Fin 2) K →ₐ[K] K[X]) := by
  rw [MvPolynomial.comp_aeval]
  congr 1
  funext i
  fin_cases i <;> simp [Polynomial.algebraMap_eq]

lemma of_poly_lem_188 {K : Type*} [Field K] {p : K[X]} {d : ℕ} {t : K} (hp : p.natDegree ≤ d)
    (hd : (aux_sym_5098 p d t).natDegree = d) (hG : Squarefree (p.homogenize d)) :
    Squarefree (aux_sym_5098 p d t) := by
  set S : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0] with hS
  have h_step_14939 : S ((aux_sym_5098 p d t).homogenize d) = p.homogenize d := by
    rw [eq_of_poly_lem_150, hS, mvpoly_aeval_eq_of_poly_lem_4 hp]
  have aux_sym_706 : aux_sym_5098 p d t ≠ 0 := by
    intro h
    rw [h, homogenize_zero, map_zero] at h_step_14939
    rw [← h_step_14939] at hG
    exact not_squarefree_zero hG
  intro a ⟨b, hb⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hb; exact aux_sym_706 hb
  have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hb; exact aux_sym_706 hb
  have aux_sym_8921 : a.natDegree + a.natDegree + b.natDegree = d := by
    rw [← hd, hb, natDegree_mul (mul_ne_zero ha ha) aux_sym_989, natDegree_mul ha ha]
  have key : (aux_sym_5098 p d t).homogenize d = a.homogenize a.natDegree *
      a.homogenize a.natDegree * b.homogenize b.natDegree := by
    rw [hb, ← aux_sym_8921, homogenize_mul _ _ natDegree_mul_le le_rfl, homogenize_mul _ _ le_rfl le_rfl]
  rw [key, map_mul, map_mul] at h_step_14939
  have hu : IsUnit (S (a.homogenize a.natDegree)) :=
    hG _ ⟨S (b.homogenize b.natDegree), h_step_14939.symm⟩
  have hψ : MvPolynomial.aeval ![X, 1 + C t * X] (S (a.homogenize a.natDegree)) = a := by
    rw [← AlgHom.comp_apply, hS, poly_alg_hom_lem_12, aeval_homogenize_X_one _ le_rfl]
  rw [← hψ]
  exact hu.map _

lemma ne_zero_of_poly_lem_6 {f : ℤ[X]} (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    f.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h, discr_C]
    exact one_ne_zero
  · have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
      PerfectField.separable_iff_squarefree.mpr hf
    have hres := resultant_ne_zero _ _ ((separable_def _).mp hsep)
    have aux_sym_8921 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) _
    have h_step_13311 : (derivative (f.map (Int.castRingHom ℚ))).natDegree = f.natDegree - 1 := by
      rw [natDegree_derivative, aux_sym_8921]
    rw [h_step_13311, aux_sym_8921, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp h)] at hres
    intro hd
    apply hres
    simp [hd]

lemma finset_coeff_ne_zero_of_poly_lem {p : ℤ[X]} {d : ℕ} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) :
    ∃ t : ℕ, t ≤ d ∧ ∑ i ∈ Finset.range (d + 1), p.coeff i * (t : ℤ) ^ (d - i) ≠ 0 := by
  set h : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i) with hh
  have heval : ∀ t : ℤ, h.eval t = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
    intro t
    simp [hh, eval_finsetSum]
  have aux_sym_8921 : h.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have aux_sym_8999 : p.natDegree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpd)
  have hcoeff : h.coeff (d - p.natDegree) = p.leadingCoeff := by
    rw [hh, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      rfl
    · intro i hi aux_sym_8036
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hn
      exact absurd aux_sym_8999 hn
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
  have := (Multiset.toFinset_card_le h.roots).trans ((card_roots' h).trans aux_sym_8921)
  simp at hcard
  omega

def polyCoeffDef_3 (q : ℤ[X]) : Prop := ∀ k, 0 ≤ q.coeff k

lemma of_poly_lem_114 {p q : ℤ[X]} (hp : polyCoeffDef_3 p) (hq : polyCoeffDef_3 q) : polyCoeffDef_3 (p * q) :=
  fun k => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma of_poly_lem_111 {q : ℤ[X]} (hq : polyCoeffDef_3 q) (n : ℕ) : polyCoeffDef_3 (q ^ n) := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact of_poly_lem_114 ih hq

lemma coeff_eval_le_of_poly_lem {q : ℤ[X]} (hq : polyCoeffDef_3 q) (k : ℕ) : q.coeff k ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ q.natDegree
  · exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact Finset.sum_nonneg fun i _ => hq i

lemma coeff_le_lem_54 (d t i k : ℕ) (ht : t ≤ d) :
    0 ≤ (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ∧
      (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ≤ ((d : ℤ) + 1) ^ d := by
  have aux_sym_8385 : polyCoeffDef_3 (1 + C (t : ℤ) * X) := fun k => by
    rw [coeff_add, coeff_one, coeff_C_mul_X]
    split_ifs <;> positivity
  have hX : polyCoeffDef_3 (X ^ i : ℤ[X]) := fun k => by
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  have hN := of_poly_lem_114 hX (of_poly_lem_111 aux_sym_8385 (d - i))
  refine ⟨hN k, (coeff_eval_le_of_poly_lem hN k).trans ?_⟩
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_add, eval_one, eval_C, mul_one]
  calc (1 + (t : ℤ)) ^ (d - i) ≤ ((d : ℤ) + 1) ^ (d - i) :=
        pow_le_pow_left₀ (by positivity) (by omega) _
    _ ≤ ((d : ℤ) + 1) ^ d := pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)

lemma coeff_le_of_poly_lem_28 (p : ℤ[X]) (d t : ℕ) (ht : t ≤ d) (L : ℝ)
    (hL : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L) (k : ℕ) :
    |((aux_sym_5098 p d (t : ℤ)).coeff k : ℝ)| ≤ ((d : ℝ) + 1) ^ (d + 1) * L := by
  have h_step_14704 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (Nat.zero_le _))
  have hc : (aux_sym_5098 p d (t : ℤ)).coeff k = ∑ i ∈ Finset.range (d + 1),
      p.coeff i * (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k := by
    simp [aux_sym_5098, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hc]
  push_cast
  calc _ ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ) *
        ((X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), L * ((d : ℝ) + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨h0, h1⟩ := coeff_le_lem_54 d t i k ht
        rw [abs_mul]
        refine mul_le_mul (hL i hi) ?_ (abs_nonneg _) h_step_14704
        rw [abs_of_nonneg (by exact_mod_cast h0)]
        exact_mod_cast h1
    _ = ((d : ℝ) + 1) ^ (d + 1) * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma mvpoly_poly_le_lem_65 (q : ℤ[X]) (d : ℕ) :
    (MvPolynomial.aeval ![X, (1 : ℤ[X])] (q.homogenize d)).natDegree ≤ d := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' : m 0 + m 1 = d := by
    rw [MvPolynomial.mem_support_iff, coeff_homogenize] at hm
    by_contra aux_sym_8036
    exact hm (if_neg aux_sym_8036)
  rw [Polynomial.algebraMap_eq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma of_poly_lem_172 (p : ℤ[X]) (d : ℕ) (t : ℤ) :
    (aux_sym_5098 p d t).map (Int.castRingHom ℚ) =
      aux_sym_5098 (p.map (Int.castRingHom ℚ)) d (t : ℚ) := by
  simp [aux_sym_5098, Polynomial.map_sum, coeff_map]

end aux_sym_8647

theorem aux_sym_8647 : AuxNs3212 := by
  intro _ d
  refine ⟨((d : ℝ) + 1) ^ (d + 1),
    one_le_pow₀ (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]), ?_⟩
  intro G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_step_12248
  have h_step_7780 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_step_12248.symm
  have hpd : p.natDegree ≤ d := by
    have := aux_sym_8647.mvpoly_poly_le_lem_65 p d
    rwa [h_step_7780, ← h_step_12248] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_step_7780
    rw [← h_step_7780, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := aux_sym_8647.finset_coeff_ne_zero_of_poly_lem hp0 hpd
  have hfc : (aux_sym_8647.aux_sym_5098 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [aux_sym_8647.finset_coeff_eq_of_poly_lem_2]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (aux_sym_8647.poly_le_lem_167 p d t) hfc
  have aux_sym_706 : aux_sym_8647.aux_sym_5098 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_step_28887 : Squarefree ((aux_sym_8647.aux_sym_5098 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [aux_sym_8647.of_poly_lem_172]
    refine aux_sym_8647.of_poly_lem_188 (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← aux_sym_8647.of_poly_lem_172,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_step_7780]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_step_7780, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  refine ⟨aux_sym_8647.aux_sym_5098 p d t, t, htd, aux_sym_706, hfd,
    aux_sym_8647.ne_zero_of_poly_lem_6 h_step_28887, ?_, ?_⟩
  · unfold size
    rcases (aux_sym_8647.aux_sym_5098 p d (t : ℤ)).support.eq_empty_or_nonempty with he | aux_sym_8036
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L :=
        mul_nonneg (by positivity) ((abs_nonneg _).trans (hLp 0 (Nat.zero_le _)))
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036
        (fun i => ((aux_sym_8647.aux_sym_5098 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact aux_sym_8647.coeff_le_of_poly_lem_28 p d t htd L hLp k
  · intro x y
    rw [aux_sym_8647.eq_of_poly_lem_150, aux_sym_8647.mvpoly_eval_of_poly_lem_7 hpd, h_step_7780]

end aux_sym_5167.aux_sym_7962.aux_sym_279
