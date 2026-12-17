import Proofs.WittVector.WittMvpolyMatrix74
import Proofs.WittVector.WittMvpolyAlgHom5
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem aux_mem_lem_1494 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    aux_sym_2528 p (fun _ : σ => m + 1) K (X l) ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω b := by
  have e : aux_sym_2528 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [aux_sym_2528, aeval_X, ← X_pow_eq_monomial]
    simp only [aux_sym_3790, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine aux_sym_6919.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (AuxNs2270.finsupp_eq_lem_38 (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem aux_mem_lem_1404 : (1 : AuxStruct4 K fun _ : σ => m + 1) ∈ submoduleDef_45 p (fun _ : σ => m +
    1) K ω 0 := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [aux_sym_377]

private theorem aux_mem_lem_2285 {Q : AuxStruct4 K fun _ : σ => m + 1} {a : ℝ} (hQ : Q ∈ submoduleDef_45 p (fun _ : σ =>
    m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact aux_mem_lem_1404
  | succ n ih =>
    rw [pow_succ]
    have h := aux_sym_3570 ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem sum_prod_mem_of_finset_lem_51 {ι : Type} (s : Finset ι) (f : ι → AuxStruct4 K fun _ : σ => m + 1) (a : ι
    → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ submoduleDef_45 p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact aux_mem_lem_1404
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_3570 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem
        hj))

end degrees

private theorem prod_mem_of_prime_sum_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      submoduleDef_45 p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := sum_prod_mem_of_finset_lem_51 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => aux_sym_2528 p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact aux_sym_3570 (aux_mem_lem_2285 (aux_mem_lem_1494 _ le_rfl) T) (aux_mem_lem_2285
          (aux_mem_lem_1494 _ le_rfl) κ)
  exact aux_sym_6919.2 fun x hx => (aux_sym_6919.1 h x hx).trans hb

section aux_sym_9480
variable (N q d t u : ℕ)

theorem aux_eq_lem_14406 : ∀ j, auxDef_7034 d (aux_decl_701 N q d t) (aux_decl_1010 N q d t u) j = aux_decl_731 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [auxDef_7034, aux_decl_731, aux_eq_lem_14406 (j + 1)]
    rfl

theorem aux_le_lem_2666 : 1 ≤ aux_decl_965 N q d t u := by
  unfold aux_decl_965
  exact Nat.one_le_pow _ _ (by omega)

private theorem aux_le_lem_4662 (hd : 1 ≤ d) :
    N * (aux_sym_9521 N q t + aux_decl_901 N q) ≤ aux_sym_5748 N q d t ∧ d * N ≤ aux_sym_5748 N q d t ∧ 1 ≤ aux_sym_9521 N q t + aux_decl_901 N q := by
  have hs : 1 ≤ aux_decl_901 N q := by unfold aux_decl_901; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (aux_sym_9521 N q t + aux_decl_901 N
        q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (aux_sym_9521 N q t + aux_decl_901 N q)) = 2 * d * N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N
        q) := by ring
    unfold aux_sym_5748
    omega
  unfold aux_sym_5748
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (aux_sym_9521 N q t + aux_decl_901 N q) h1
  omega

theorem aux_le_lem_4254 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : AuxNs4022 N q d (aux_decl_916 N t)) :
    0 ≤ sumDef_52 N q d t c h' x := by
  obtain ⟨hA, h_step_8017, hls⟩ := aux_le_lem_4662 N q d t hd
  have hA' : (N : ℝ) * (aux_sym_9521 N q t + aux_decl_901 N q) ≤ aux_sym_5748 N q d t := by exact_mod_cast hA
  have h_step_19871 : (d : ℝ) * N ≤ aux_sym_5748 N q d t := by exact_mod_cast h_step_8017
  have h_step_5071 : (1 : ℝ) ≤ aux_sym_9521 N q t + aux_decl_901 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_6804 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * aux_sym_9509 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ aux_sym_9521 N q t := by positivity
  have hs : (0 : ℝ) ≤ aux_decl_901 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [sumDef_52]; norm_num
  · simp only [sumDef_52]; positivity
  · simp only [sumDef_52]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * aux_sym_5748 N q d t := by nlinarith
    linarith
  · simp only [sumDef_52]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (aux_sym_9521 N q t : ℝ) * ∑ i, c ρ i ≤ aux_sym_9521 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [sumDef_52]; positivity
  · simp only [sumDef_52]; positivity
  · simp only [sumDef_52]; positivity
  · fin_cases k <;> simp [sumDef_52] <;> positivity

end aux_sym_9480

theorem mem_of_witt_matrix_lem_4 (hR : wittMatrixRingHomDef_16) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R :
    Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785
        : Fin d → Fin q)
    (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    aux_sym_2528 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
            (X (AuxNs4022.aux_decl_149, i) * X (AuxNs4022.a, i) + X (AuxNs4022.aux_decl_148, i) * X (AuxNs4022.aux_sym_135, i) - C (M₀ : aux_sym_1256.aux_sym_7932
                p)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1) (aux_decl_965 N q d t u)
        (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) := by
  have h := hR N q d t u p R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (aux_le_lem_2666 N q
      d t u)
  have hx : mvpolyMatrixDef_10 N q d t R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X AuxNs4022.aux_decl_149 * X AuxNs4022.a + X AuxNs4022.aux_decl_148 * X AuxNs4022.aux_sym_135 - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem aux_lem_3538 : auxDef_11204 := by
  intro hS hC h_step_46287 hR N q d t u hN hd p _ hp R _ σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ h_step_34372 hj hM h_step_7816 aux_sym_6395 c h' hc hh
  obtain ⟨h, δ, h_step_1951, hF⟩ := hS N q d t u hN hd p hp R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ h_step_34372 hj hM h_step_7816 aux_sym_6395 c h'
      hc hh
  obtain ⟨h_step_3248, hk⟩ := h_step_46287 N q d t u hN hd
  have hwa : sumDef_52 N q d t c h' AuxNs4022.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : sumDef_52 N q d t c h' AuxNs4022.aux_sym_135 = (1 + 1 / (4 * d)) * h' := rfl
  have h_step_14515 : sumDef_52 N q d t c h' AuxNs4022.aux_sym_18 =
      (2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d t := rfl
  have h_step_17737 : sumDef_52 N q d t c h' AuxNs4022.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (AuxNs4022 N q d (aux_decl_916 N t)) (auxDef_11688 N q d (aux_decl_916 N t)) d (aux_sym_10064 N q t) (aux_decl_965 N q
      d t u)
    (auxDef_2492 N q d t u) (aux_decl_701 N q d t) (d * (aux_decl_672 N q d t + aux_decl_701 N q d t))
    (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1)) auxDef_3843 (sumDef_52 N q d t c h') (aux_sym_3734 N q
        d t u h')
    (auxDef_11008 N q d t u) (aux_decl_1010 N q d t u) AuxNs4022.a AuxNs4022.aux_sym_135 AuxNs4022.aux_decl_149 AuxNs4022.aux_decl_148 M₀ (primeProdDef_2 p N q d t)
    (d * (aux_decl_672 N q d t * ((2 * aux_sym_5748 N q d t + 1 / (2 * aux_sym_9509 N q d t)) * aux_sym_9509 N q d t + 2 * aux_sym_5748 N q d
        t) +
      aux_decl_701 N q d t * N)) h δ hd (by simp [AuxNs4022.a, AuxNs4022.aux_sym_135, AuxNs4022.aux_sym_62]) h_step_7816
    (aux_le_lem_4254 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, aux_eq_lem_14406]
      exact le_rfl)
    (by rw [aux_eq_lem_14406]; exact h_step_3248) hk
    (fun i => mem_of_witt_matrix_lem_4 hR p N q d t u R σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i) h_step_1951
    (prod_mem_of_prime_sum_lem _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (prod_mem_of_prime_sum_lem _ _ _ _ _ (by
      simp only [h_step_14515, h_step_17737, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end aux_sym_4781.AuxNs4098
