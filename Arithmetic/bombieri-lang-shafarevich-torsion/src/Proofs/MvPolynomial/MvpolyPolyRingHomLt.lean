import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G.MvpolyPolyNs80

open Polynomial

theorem aux_lem_14974 (b : ℕ) : ∀ (k : ℕ) (a c : Fin k → ℕ), (∀ i, a i < b) → (∀ i, c i < b) →
    ∑ i, a i * b ^ (i : ℕ) = ∑ i, c i * b ^ (i : ℕ) → a = c := by
  intro k
  induction k with
  | zero => intro a c _ _ _; funext i; exact i.elim0
  | succ k ih =>
    intro a c ha hc h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have key : ∀ (d : Fin (k + 1) → ℕ),
        ∑ i, d i * b ^ (i : ℕ) = d 0 + b * ∑ i : Fin k, d i.succ * b ^ (i : ℕ) := by
      intro d
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [key a, key c] at h
    have h0 : a 0 = c 0 := by
      have h' := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hc 0)] at h'
      exact h'
    have h1 : ∑ i : Fin k, a i.succ * b ^ (i : ℕ) = ∑ i : Fin k, c i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have ht := ih (fun i => a i.succ) (fun i => c i.succ) (fun i => ha _) (fun i => hc _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

noncomputable def sumDef_131 (n : ℕ) (m : Fin 11 →₀ ℕ) : ℕ := ∑ i : Fin 11, m i * (n + 1) ^ (i : ℕ)

noncomputable def aux_sym_2441 (n : ℕ) : MvPolynomial (Fin 11) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((n + 1) ^ (i : ℕ)))

theorem poly_eq_lem_129 (n : ℕ) (m : Fin 11 →₀ ℕ) (a : ℤ) :
    aux_sym_2441 n (MvPolynomial.monomial m a) = Polynomial.monomial (sumDef_131 n m) a := by
  simp only [aux_sym_2441, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin 11, (n + 1) ^ (i : ℕ) * m i = sumDef_131 n m :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_sum_eq_of_mvpoly_lem_76 (n : ℕ) (f : MvPolynomial (Fin 11) ℤ) (k : ℕ) :
    (aux_sym_2441 n f).coeff k = ∑ m ∈ f.support, if sumDef_131 n m = k then f.coeff m else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [poly_eq_lem_129, Polynomial.coeff_monomial]

theorem sum_le_of_mvpoly_lem_4 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) : ∑ i, m i ≤ n := by
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  omega

theorem aux_le_lem_5949 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 11) : m i ≤ n := by
  have h1 := sum_le_of_mvpoly_lem_4 hf hm
  have h2 : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem lt_of_sum_lem_4 {n : ℕ} {m : Fin 11 →₀ ℕ} (hm : ∑ i, m i ≤ n) : sumDef_131 n m < (n + 1) ^ 11 := by
  have h : sumDef_131 n m ≤ (∑ i, m i) * (n + 1) ^ 10 := by
    unfold sumDef_131
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)))
  calc sumDef_131 n m ≤ (∑ i, m i) * (n + 1) ^ 10 := h
    _ ≤ n * (n + 1) ^ 10 := Nat.mul_le_mul_right _ hm
    _ < (n + 1) * (n + 1) ^ 10 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ 11 := by ring

theorem aux_eq_lem_8538 {n : ℕ} {m m' : Fin 11 →₀ ℕ} (hm : ∀ i, m i ≤ n) (hm' : ∀ i, m' i ≤ n)
    (h : sumDef_131 n m = sumDef_131 n m') : m = m' := by
  have ht := aux_lem_14974 (n + 1) 11 (fun i => m i) (fun i => m' i)
    (fun i => Nat.lt_succ_of_le (hm i)) (fun i => Nat.lt_succ_of_le (hm' i)) h
  ext i
  exact congrFun ht i

theorem coeff_eq_of_mvpoly_lem_48 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    (m : Fin 11 →₀ ℕ) (hm : m ∈ f.support) : (aux_sym_2441 n f).coeff (sumDef_131 n m) = f.coeff m := by
  rw [coeff_sum_eq_of_mvpoly_lem_76, Finset.sum_eq_single m]
  · simp
  · intro m' hm' aux_sym_8036
    rw [if_neg]
    intro h
    exact aux_sym_8036 (aux_eq_lem_8538 (aux_le_lem_5949 hf hm') (aux_le_lem_5949 hf hm) h)
  · intro h
    exact absurd hm h

theorem poly_lt_of_mvpoly_lem_2 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    (aux_sym_2441 n f).natDegree < (n + 1) ^ 11 := by
  have hD : 0 < (n + 1) ^ 11 := by positivity
  have h : (aux_sym_2441 n f).natDegree ≤ (n + 1) ^ 11 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sum_eq_of_mvpoly_lem_76]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hl := lt_of_sum_lem_4 (sum_le_of_mvpoly_lem_4 hf hm)
    rw [if_neg (by omega)]
  omega

theorem finset_coeff_le_of_mvpoly_lem_4 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    ∑ k ∈ Finset.range ((n + 1) ^ 11), ((aux_sym_2441 n f).coeff k).natAbs ≤ aux_sym_8266.G.aux_sym_1060 f := by
  unfold aux_sym_8266.G.aux_sym_1060
  calc ∑ k ∈ Finset.range ((n + 1) ^ 11), ((aux_sym_2441 n f).coeff k).natAbs
      ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11),
          ∑ m ∈ f.support, (if sumDef_131 n m = k then f.coeff m else 0).natAbs := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [coeff_sum_eq_of_mvpoly_lem_76]
        exact Int.natAbs_sum_le _ _
    _ = ∑ m ∈ f.support, ∑ k ∈ Finset.range ((n + 1) ^ 11),
          (if sumDef_131 n m = k then f.coeff m else 0).natAbs := Finset.sum_comm
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hlt := lt_of_sum_lem_4 (sum_le_of_mvpoly_lem_4 hf hm)
        rw [Finset.sum_eq_single (sumDef_131 n m)]
        · simp
        · intro k _ hk
          rw [if_neg (Ne.symm hk)]
          rfl
        · intro h
          exact absurd (Finset.mem_range.2 hlt) h

theorem finset_coeff_le_of_mvpoly_lem_3 {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    aux_sym_8266.G.aux_sym_1060 f ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11), ((aux_sym_2441 n f).coeff k).natAbs := by
  unfold aux_sym_8266.G.aux_sym_1060
  have hinj : Set.InjOn (sumDef_131 n) (f.support : Set (Fin 11 →₀ ℕ)) := by
    intro m hm m' hm' h
    exact aux_eq_lem_8538 (aux_le_lem_5949 hf (Finset.mem_coe.1 hm))
      (aux_le_lem_5949 hf (Finset.mem_coe.1 hm')) h
  have e1 : ∑ m ∈ f.support, (f.coeff m).natAbs =
      ∑ m ∈ f.support, ((aux_sym_2441 n f).coeff (sumDef_131 n m)).natAbs := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [coeff_eq_of_mvpoly_lem_48 hf m hm]
  have e2 : ∑ m ∈ f.support, ((aux_sym_2441 n f).coeff (sumDef_131 n m)).natAbs =
      ∑ k ∈ f.support.image (sumDef_131 n), ((aux_sym_2441 n f).coeff k).natAbs := by
    rw [Finset.sum_image hinj]
  have hsub : f.support.image (sumDef_131 n) ⊆ Finset.range ((n + 1) ^ 11) := by
    intro k hk
    obtain ⟨m, hm, aux_sym_1068⟩ := Finset.mem_image.1 hk
    rw [← aux_sym_1068]
    exact Finset.mem_range.2 (lt_of_sum_lem_4 (sum_le_of_mvpoly_lem_4 hf hm))
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset hsub

theorem poly_finset_le_lem_6 (D : ℕ) (g f : ℤ[X]) (hf : f ≠ 0) (hgf : g ∣ f) (hg : g.natDegree < D)
    (h_step_9062 : f.natDegree < D) :
    ∑ k ∈ Finset.range D, (g.coeff k).natAbs ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (f.coeff k).natAbs := by
  obtain ⟨h, rfl⟩ := hgf
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hf
  have hM : 1 ≤ (h.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hh
  have aux_sym_8921 : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have h_step_36023 : ∀ k, ((g.coeff k).natAbs : ℝ) ≤
      (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro k
    have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
      (g.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) hM
    rw [← Polynomial.map_mul, aux_sym_8921, Polynomial.coeff_map] at h1
    simpa [Nat.cast_natAbs] using h1
  have h_step_35219 : ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    have h1 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((g * h).map (Int.castRingHom ℂ))
    rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) D
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) h_step_9062)] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
    rw [Polynomial.coeff_map]
    simp [Nat.cast_natAbs]
  have h_step_38854 : ∑ k ∈ Finset.range D, (g.natDegree.choose k : ℝ) = 2 ^ g.natDegree := by
    have h1 : ∑ k ∈ Finset.range D, g.natDegree.choose k = 2 ^ g.natDegree := by
      rw [← Nat.sum_range_choose]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [Finset.mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
    exact_mod_cast h1
  have hR : (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ)) ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    calc (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ))
        ≤ ∑ k ∈ Finset.range D,
            (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure :=
          Finset.sum_le_sum (fun k _ => h_step_36023 k)
      _ = 2 ^ g.natDegree * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [← Finset.sum_mul, h_step_38854]
      _ ≤ _ := by gcongr
  exact_mod_cast hR

end aux_sym_8266.G.MvpolyPolyNs80

namespace aux_sym_8266.G

open aux_sym_8266.G.MvpolyPolyNs80 in
theorem aux_lem_4804 : aux_sym_8266.G.aux_sym_2197 := by
  intro n P χ hχ hP aux_sym_8921
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hχ hQ
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hχ hQ
  have hPdeg : P.totalDegree ≤ n := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain hP0 h_step_17208
    rw [← hQ] at h1
    omega
  have h_step_47904 : aux_sym_2441 n χ ≠ 0 := by
    intro h0
    have aux_sym_8036 : χ.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (fun h => hχ (MvPolynomial.support_eq_empty.1 h))
    obtain ⟨m, hm⟩ := aux_sym_8036
    have h1 := coeff_eq_of_mvpoly_lem_48 aux_sym_8921 m hm
    rw [h0, Polynomial.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.1 hm) h1.symm
  have hdvd : aux_sym_2441 n P ∣ aux_sym_2441 n χ := by
    rw [hQ]
    exact ⟨aux_sym_2441 n Q, map_mul _ _ _⟩
  have hu := poly_finset_le_lem_6 _ (aux_sym_2441 n P) (aux_sym_2441 n χ) h_step_47904 hdvd (poly_lt_of_mvpoly_lem_2 hPdeg)
    (poly_lt_of_mvpoly_lem_2 aux_sym_8921)
  calc aux_sym_1060 P ≤ _ := finset_coeff_le_of_mvpoly_lem_3 hPdeg
    _ ≤ _ := hu
    _ ≤ 2 ^ ((n + 1) ^ 11) * aux_sym_1060 χ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (poly_lt_of_mvpoly_lem_2 hPdeg).le)
          (finset_coeff_le_of_mvpoly_lem_4 aux_sym_8921)

end aux_sym_8266.G
