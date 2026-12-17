import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationPoly3
import Proofs.Derivation.DerivationMatrixDet17

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs2872

open Polynomial

noncomputable section

section Coeff

variable {aux_sym_10288 : Type} [Field aux_sym_10288]

theorem poly_coeff_eq_lem_31 (G : (aux_sym_10288[X])[X]) (i : ℕ) :
    ((X : (aux_sym_10288[X])[X]) ^ 2 * derivative G).coeff i = ((i : aux_sym_10288[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem poly_coeff_eq_lem_13 (G : (aux_sym_10288[X])[X]) (i : ℕ) :
    (polyDef_4 G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : aux_sym_10288[X]) + 1)) - ((i : aux_sym_10288[X]) - 1) * (X * G).coeff i := by
  rw [polyDef_4, coeff_sub, coeff_C_mul, coeff_eq_of_poly_lem_60, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    poly_coeff_eq_lem_31]
  ring

theorem coeff_eq_of_poly_lem_13 (G : (aux_sym_10288[X])[X]) (b c : aux_sym_10288[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section aux_sym_9184

variable {aux_sym_10288 K : Type} [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K]

theorem poly_eq_lem_151 (l r : K) (G : (aux_sym_10288[X])[X]) (hG : G ≠ 0) (aux_sym_398 : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (aux_sym_2099 : ∀ H : (aux_sym_10288[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : aux_sym_10288[X], C c ∣ G → IsUnit c) (hL : ev l r (polyDef_4 G) = 0) :
    ∃ b : aux_sym_10288[X], polyDef_4 G = (C b - C (G.natDegree : aux_sym_10288[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := polyDef_4 G + C (m : aux_sym_10288[X]) * X * G with hH
  have h_step_3871 : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, poly_coeff_eq_lem_13, show C (m : aux_sym_10288[X]) * X * G = C (m : aux_sym_10288[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have h_step_46829 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr h_step_3871
  have h_step_45256 : ev l r H = 0 := by
    rw [hH, aux_sym_3258, aux_sym_3137, aux_sym_3137, hL, aux_sym_398]; simp
  set H' := C g * H - C (H.coeff m) * G with h_step_47210
  have h_step_14601 : ev l r H' = 0 := by
    rw [h_step_47210, aux_lem_20678, aux_sym_3137, aux_sym_3137, h_step_45256, aux_sym_398]; simp
  have h_step_5511 : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [h_step_47210, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases aux_sym_6739 : i = m
    · subst aux_sym_6739
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [h_step_3871 i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have aux_sym_2871 : H' = 0 := aux_sym_2099 H' h_step_14601 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr h_step_5511
    omega)
  have aux_sym_2075 : C g ∣ C (H.coeff m) * G := ⟨H, by rw [h_step_47210, sub_eq_zero] at aux_sym_2871; rw [aux_sym_2871]⟩
  obtain ⟨b, hb⟩ := aux_sym_3533 G hprim g hg0 (H.coeff m) aux_sym_2075
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [h_step_47210, sub_eq_zero] at aux_sym_2871; rw [aux_sym_2871, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end aux_sym_9184

section Pure

variable {aux_sym_10288 : Type} [Field aux_sym_10288]

theorem aux_sym_173 (p : aux_sym_10288[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : aux_sym_10288) * p.coeff n - ((n : aux_sym_10288) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : aux_sym_10288[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem coeff_eq_zero_of_poly_lem (p : aux_sym_10288[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem aux_decl_363 (q : aux_sym_10288[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem coeff_eq_zero_of_poly_lem_2 (q : aux_sym_10288[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (aux_sym_10288[X])[X]) (b : aux_sym_10288[X])

theorem aux_sym_7816 (h_step_47151 : polyDef_4 G = (C b - C (G.natDegree : aux_sym_10288[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : aux_sym_10288) + 1) * G.coeff (i + 1))
      - C ((i : aux_sym_10288) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : aux_sym_10288) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) h_step_47151
  simp only [poly_coeff_eq_lem_13, coeff_eq_of_poly_lem_13] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem eval_eq_zero_of_poly_lem_3 (hprim : ∀ c : aux_sym_10288[X], C c ∣ G → IsUnit c)
    (h_step_47151 : polyDef_4 G = (C b - C (G.natDegree : aux_sym_10288[X]) * X) * G) (c : aux_sym_10288) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra aux_sym_3246
    simp only [not_exists, not_not] at aux_sym_3246
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (aux_sym_3246 i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, h_step_11753⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact h_step_11753 j' (by omega)
  have h := congrArg (eval c) (aux_sym_7816 G b h_step_47151 j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : aux_sym_10288) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : aux_sym_10288) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section h_step_45218

variable {aux_sym_10288 : Type} [Field aux_sym_10288] (G : (aux_sym_10288[X])[X])

theorem aux_lem_187 (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, aux_sym_6142⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, aux_sym_6142.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeff_eq_zero_of_poly_lem_6 (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem aux_sym_4556 (b : aux_sym_10288[X]) (h_step_47151 : polyDef_4 G = (C b - C (G.natDegree : aux_sym_10288[X]) * X) * G) (hG : G ≠ 0)
    (aux_sym_989 : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at aux_sym_989 hb1 hb
    simp at aux_sym_989 hb1
    rw [aux_sym_989, add_zero] at hb1
    apply hb; rw [aux_sym_989, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, aux_sym_6142⟩ := aux_lem_187 G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (aux_sym_7816 G b h_step_47151 i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases aux_sym_6653 : d = 0
    · rw [eq_C_of_natDegree_eq_zero aux_sym_6653]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : aux_sym_10288[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have aux_sym_7858 := natDegree_mul_le (p := (2 * X * (X - 1) : aux_sym_10288[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : aux_sym_10288) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : aux_sym_10288[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : aux_sym_10288) + 1) (G.coeff (i₀ + 1))
      have aux_sym_7858 := natDegree_mul_le (p := (X ^ 2 - X : aux_sym_10288[X])) (q := C ((i₀ : aux_sym_10288) + 1) * G.coeff (i₀ + 1))
      have aux_sym_755 := hk (i₀ + 1) hz
      omega
  have aux_sym_9222 := coeff_eq_zero_of_poly_lem_6 G k hk i₀ (b.natDegree + d) (by omega)
  have aux_sym_8421 : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, aux_sym_9222, aux_sym_8421] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end h_step_45218

section Top

variable {aux_sym_10288 : Type} [Field aux_sym_10288] [CharZero aux_sym_10288] (G : (aux_sym_10288[X])[X])

theorem of_poly_lem_187 (h_step_47151 : polyDef_4 G = (C 0 - C (G.natDegree : aux_sym_10288[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, aux_sym_6142⟩ := aux_lem_187 G hG
  set m := G.natDegree with hm
  have aux_sym_5369 : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have aux_sym_1068 : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have aux_sym_5432 : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : aux_sym_10288) + 1) * G.coeff (i + 1))
      - C ((i : aux_sym_10288) - 1) * (X * G).coeff i + C (m : aux_sym_10288) * (X * G).coeff i = 0 := by
    intro i; linear_combination aux_sym_7816 G 0 h_step_47151 i
  set a : ℕ → aux_sym_10288 := fun i => (G.coeff i).coeff (k - i) with ha
  have h_step_34892 : ∀ j, k < j → a j = 0 := fun j hj => aux_sym_5369 j (k - j) (by omega)
  have hXC : ∀ (c : aux_sym_10288) (p : aux_sym_10288[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have h_step_5195 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (h_step_34892 i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have aux_sym_7579 : 2 * (k : aux_sym_10288) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (aux_sym_5432 0)
    simp only [coeff_add, coeff_sub, coeff_zero, aux_sym_173, aux_decl_363, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := h_step_5195 1
    rw [aux_sym_5369 0 (k + 1) (by omega), aux_sym_5369 (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have aux_sym_5292 : ∀ j, 2 * ((k : aux_sym_10288) - j - 1) * a (j + 1) - ((j : aux_sym_10288) + 2) * a (j + 2)
      + ((m : aux_sym_10288) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [h_step_34892 j hjk, h_step_34892 (j + 1) (by omega), h_step_34892 (j + 2) (by omega)]; ring
    by_cases h_step_10954 : j = k
    · subst h_step_10954
      have h := congrArg (fun p => p.coeff 0) (aux_sym_5432 (j + 1))
      simp only [coeff_add, coeff_sub, coeff_eq_zero_of_poly_lem, coeff_eq_zero_of_poly_lem_2, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [h_step_34892 (j + 1) (by omega), h_step_34892 (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (aux_sym_5432 (j + 1))
    simp only [coeff_add, coeff_sub, aux_sym_173, aux_decl_363, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact h_step_5195 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have aux_sym_7858 : (G.coeff (j + 1)).coeff (n + 1) = 0 := aux_sym_5369 _ _ (by omega)
    have aux_sym_755 : (G.coeff (j + 1 + 1)).coeff n = 0 := aux_sym_5369 _ _ (by omega)
    have aux_sym_6595 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595] at h
    have hn' : (n : aux_sym_10288) = (k : aux_sym_10288) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : aux_sym_10288[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with h_step_53407
  have h_step_30459 : ∀ j, A.coeff j = a j := by
    intro j
    simp only [h_step_53407, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [h_step_34892 j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : aux_sym_10288)) + C (m : aux_sym_10288) * X) * A := by
    have e : (X + C (1 : aux_sym_10288)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, h_step_30459]
      linear_combination -aux_sym_7579
    · simp [coeff_X_pow_mul', coeff_derivative, h_step_30459, coeff_X_mul]
      linear_combination -(aux_sym_5292 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, h_step_30459, coeff_X_mul]
      have := aux_sym_5292 (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have h_step_37854 : A ≠ 0 := by
    intro h0
    have := h_step_30459 i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine of_poly_lem_27 A h_step_37854 (2 * (k : aux_sym_10288)) (m : aux_sym_10288) hA ?_
  have e : (2 * (k : aux_sym_10288) - m) = ((2 * k - m : ℕ) : aux_sym_10288) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem aux_lem_9483 : derivationDef_48 := by
  intro aux_sym_10288 K _ _ _ _ s aux_sym_4684 l hS r h_step_44236
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := of_derivation_lem_6 aux_sym_4684 l hdl
  have hinj : Function.Injective (aeval l : aux_sym_10288[X] →ₐ[aux_sym_10288] K) := transcendental_iff_injective.mp hl
  obtain ⟨aux_sym_4746, h_step_41509, h_step_12049⟩ := aux_ne_zero_lem_520 l r hl (of_intermediate_field_lem_17 s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (aux_sym_10288[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, aux_sym_4746, h_step_41509, h_step_12049, rfl⟩
  have h_step_3240 : ∃ d, ∃ G : (aux_sym_10288[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, aux_sym_398, hm⟩, hd⟩ := Nat.find_spec h_step_3240
  have aux_sym_2099 : ∀ H : (aux_sym_10288[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra h_step_8519
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, h_step_8519, hH, rfl⟩
  have hprim : ∀ c : aux_sym_10288[X], C c ∣ G → IsUnit c := by
    rintro c ⟨aux_sym_10825, aux_sym_4939⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at aux_sym_4939; exact hG aux_sym_4939
    have h_step_46964 : aux_sym_10825 ≠ 0 := by rintro rfl; simp at aux_sym_4939; exact hG aux_sym_4939
    have h_step_2205 : ev l r aux_sym_10825 = 0 := by
      rw [aux_sym_4939, aux_sym_3137, aux_lem_6943] at aux_sym_398
      exact (mul_eq_zero.mp aux_sym_398).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have h_step_40436 : aux_sym_10825.natDegree = Nat.find hex := by rw [← hm, aux_sym_4939, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + aux_sym_10825.leadingCoeff.natDegree := by
      rw [aux_sym_4939, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr h_step_46964)]
    have h1 := Nat.find_min' h_step_3240 ⟨aux_sym_10825, ⟨h_step_46964, h_step_2205, h_step_40436⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have h_step_44196 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h_step_44196, aux_lem_6943] at aux_sym_398
    have : G.coeff 0 = 0 := hinj (by rw [aux_sym_398, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero h_step_44196, this, map_zero])
  have hL := eq_zero_of_derivation_poly_lem aux_sym_4684 l r hdl h_step_44236 G aux_sym_398
  obtain ⟨b, hb⟩ := poly_eq_lem_151 l r G hG aux_sym_398 hm1 aux_sym_2099 hprim hL
  have aux_sym_989 := eval_eq_zero_of_poly_lem_3 G b hprim hb 0 (by ring)
  have hb1 := eval_eq_zero_of_poly_lem_3 G b hprim hb 1 (by ring)
  have hbz := aux_sym_4556 G b hb hG aux_sym_989 hb1
  rw [hbz] at hb
  exact of_poly_lem_187 G hb hG hm1

theorem aux_lem_29816 (hM2 : AuxNs358) : aux_sym_7414 := aux_lem_11002 hM2 aux_lem_9483

end Main

end

end aux_sym_8266.M.AuxNs2872
