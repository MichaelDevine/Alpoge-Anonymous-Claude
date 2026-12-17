import Mathlib

namespace AuxNs6572.AuxNs272

section Leibniz

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]

private theorem finset_sum_mem_of_derivation_lem_3 (D : Derivation A R R) (n : ℕ) (f g : R) :
    (⇑D)^[n] (f * g) =
      ∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∀ i : ℕ,
        ⇑D (n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i] g))
          = n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i + 1] g)
            + n.choose i • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g) := by
      intro i
      rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ← Function.iterate_succ_apply' (⇑D) (n - i) g,
        ← Function.iterate_succ_apply' (⇑D) i f,
        mul_comm ((⇑D)^[n - i] g) ((⇑D)^[i + 1] f), smul_add]
    have aux_sym_7858 : ∑ i ∈ Finset.range (n + 1), n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g)
        = ∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), zero_smul,
        add_zero]
    have e1 : ∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i + 1] g)
        = (∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g))
          + f * (⇑D)^[n + 1] g := by
      have inner : ∑ i ∈ Finset.range n,
            n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - (i + 1) + 1] g)
          = ∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have h := Finset.mem_range.mp hi
        have hi' : n - (i + 1) + 1 = n - i := by omega
        rw [hi']
      rw [Finset.sum_range_succ', inner]
      simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero]
    have e2 : ∑ i ∈ Finset.range (n + 1 + 1),
          (n + 1).choose i • ((⇑D)^[i] f * (⇑D)^[n + 1 - i] g)
        = ((∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g))
            + ∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g))
          + f * (⇑D)^[n + 1] g := by
      have h_step_29126 : ∑ i ∈ Finset.range (n + 1),
            (n + 1).choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n + 1 - (i + 1)] g)
          = (∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g))
            + ∑ i ∈ Finset.range n, n.choose (i + 1) • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g) := by
        rw [← aux_sym_7858, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
          Nat.choose_succ_succ n i
        have hs : n + 1 - (i + 1) = n - i := by omega
        rw [hc, hs, add_smul]
      rw [Finset.sum_range_succ', h_step_29126]
      simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero]
    calc (⇑D)^[n + 1] (f * g)
        = ⇑D ((⇑D)^[n] (f * g)) := Function.iterate_succ_apply' _ _ _
      _ = ⇑D (∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i] g)) := by
            rw [ih]
      _ = ∑ i ∈ Finset.range (n + 1), ⇑D (n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i] g)) := by
            rw [map_sum]
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i + 1] g)
            + n.choose i • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g)) :=
            Finset.sum_congr rfl fun i _ => key i
      _ = (∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i] f * (⇑D)^[n - i + 1] g))
            + ∑ i ∈ Finset.range (n + 1), n.choose i • ((⇑D)^[i + 1] f * (⇑D)^[n - i] g) :=
            Finset.sum_add_distrib
      _ = ∑ i ∈ Finset.range (n + 1 + 1),
            (n + 1).choose i • ((⇑D)^[i] f * (⇑D)^[n + 1 - i] g) := by
            rw [e1, e2]; ring

theorem finset_sum_mem_of_derivation_lem_4 (D : Derivation A R R) (n : ℕ) (f g : R) :
    (⇑D)^[n] (f * g) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * ((⇑D)^[i] f * (⇑D)^[n - i] g) := by
  rw [finset_sum_mem_of_derivation_lem_3 D n f g]
  exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul]

end Leibniz

section Truncated

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra ℚ S]

def auxDef_8631 (σ : R →+* S) (D : Derivation A R R) (i : ℕ) (f : R) : S :=
  algebraMap ℚ S ((i.factorial : ℚ)⁻¹) * σ ((⇑D)^[i] f)

def derivationRingHomAlgHomDef_16 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (f : R) : S :=
  ∑ j ∈ Finset.range N, algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j

@[simp]
theorem alg_hom_finset_mem_of_derivation_lem (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (f : R) :
    derivationRingHomAlgHomDef_16 σ D β N f =
      ∑ j ∈ Finset.range N, algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j :=
  rfl

theorem eq_of_derivation_ring_hom_lem_22 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (hN : 1 ≤ N) (f : R) (hf : D f = 0) : derivationRingHomAlgHomDef_16 σ D β N f = σ f := by
  have hz : (⇑D) (0 : R) = 0 := by simp
  have key : ∀ k : ℕ, (⇑D)^[k + 1] f = 0 := by
    intro k
    rw [Function.iterate_succ_apply, hf]
    exact Function.iterate_fixed hz k
  rw [alg_hom_finset_mem_of_derivation_lem, Finset.sum_eq_single 0]
  · simp
  · intro b _ aux_sym_989
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_989
    rw [key k]
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega : 0 < N)) h

theorem ideal_mem_of_derivation_ring_hom_lem_2 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (hN : 1 ≤ N) (f : R) :
    derivationRingHomAlgHomDef_16 σ D β N f - σ f ∈ Ideal.span ({β} : Set S) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos hN).symm⟩
  have key : derivationRingHomAlgHomDef_16 σ D β (M + 1) f - σ f =
      ∑ j ∈ Finset.range M,
        algebraMap ℚ S (((j + 1).factorial : ℚ)⁻¹) * σ ((⇑D)^[j + 1] f) * β ^ (j + 1) := by
    rw [alg_hom_finset_mem_of_derivation_lem, Finset.sum_range_succ']
    simp
  rw [key]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_right (dvd_pow_self β j.succ_ne_zero) _

private theorem aux_eq_lem_4457 {S' : Type*} [CommRing S'] [Algebra ℚ S'] (j i : ℕ)
    (h : i ≤ j) :
    algebraMap ℚ S' ((j.factorial : ℚ)⁻¹) * (j.choose i : S')
      = algebraMap ℚ S' ((i.factorial : ℚ)⁻¹) * algebraMap ℚ S' (((j - i).factorial : ℚ)⁻¹) := by
  have hj : ((j.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
  have hi : ((i.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne'
  have hji : (((j - i).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne'
  have h1 : (j.choose i : ℚ) * (i.factorial : ℚ) * ((j - i).factorial : ℚ)
      = (j.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have key : ((j.factorial : ℚ))⁻¹ * (j.choose i : ℚ)
      = ((i.factorial : ℚ))⁻¹ * (((j - i).factorial : ℚ))⁻¹ := by
    field_simp
    linear_combination h1
  have h2 := congrArg (algebraMap ℚ S') key
  simpa only [map_mul, map_natCast] using h2

private theorem alg_hom_eq_of_derivation_ring_hom_lem {A' R' S' : Type*} [CommRing A'] [CommRing R'] [CommRing S']
    [Algebra A' R'] [Algebra ℚ S'] (σ : R' →+* S') (D : Derivation A' R' R') (i : ℕ) (f : R') :
    auxDef_8631 σ D i f = algebraMap ℚ S' ((i.factorial : ℚ)⁻¹) * σ ((⇑D)^[i] f) := rfl

theorem finset_sum_mem_of_derivation_lem (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (f g : R) :
    derivationRingHomAlgHomDef_16 σ D β N (f * g) =
      ∑ j ∈ Finset.range N,
        β ^ j * ∑ i ∈ Finset.range (j + 1),
          auxDef_8631 σ D i f * auxDef_8631 σ D (j - i) g := by
  rw [alg_hom_finset_mem_of_derivation_lem]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finset_sum_mem_of_derivation_lem_4 D j f g, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have key := aux_eq_lem_4457 (S' := S) j i hij
  simp only [alg_hom_eq_of_derivation_ring_hom_lem, map_mul, map_natCast]
  linear_combination (σ ((⇑D)^[i] f) * σ ((⇑D)^[j - i] g) * β ^ j) * key

theorem eq_zero_of_derivation_ring_hom_lem_5 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) :
    derivationRingHomAlgHomDef_16 σ D β N 0 = 0 := by
  have hz : (⇑D) (0 : R) = 0 := by simp
  rw [alg_hom_finset_mem_of_derivation_lem]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Function.iterate_fixed hz j]
  simp

theorem eq_of_derivation_ring_hom_lem_17 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (f g : R) :
    derivationRingHomAlgHomDef_16 σ D β N (f + g) = derivationRingHomAlgHomDef_16 σ D β N f + derivationRingHomAlgHomDef_16 σ D β N g := by
  have key : ∀ j : ℕ, (⇑D)^[j] (f + g) = (⇑D)^[j] f + (⇑D)^[j] g := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, map_add]
  simp only [alg_hom_finset_mem_of_derivation_lem]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key j, map_add]
  ring

theorem eq_of_derivation_ring_hom_lem_10 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (hN : 1 ≤ N) :
    derivationRingHomAlgHomDef_16 σ D β N 1 = 1 := by
  have h1 : D (1 : R) = 0 := by simp
  rw [eq_of_derivation_ring_hom_lem_22 σ D β N hN 1 h1, map_one]

private theorem finset_sum_eq_lem_19 {T : Type*} [AddCommMonoid T] (N : ℕ) (h : ℕ → ℕ → T) :
    ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (j + 1), h i j
      = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i N, h i j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hL : ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), h i j
        = (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (j + 1), h i j)
          + ∑ i ∈ Finset.range (N + 1), h i N :=
      Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range (j + 1), h i j) N
    have hR1 : ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ico i (N + 1), h i j
        = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i (N + 1), h i j)
          + ∑ j ∈ Finset.Ico N (N + 1), h N j :=
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.Ico i (N + 1), h i j) N
    have h_step_2433 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i (N + 1), h i j
        = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i N, h i j)
          + ∑ i ∈ Finset.range N, h i N := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have aux_sym_11024 : i ≤ N := le_of_lt (Finset.mem_range.mp hi)
      exact Finset.sum_Ico_succ_top aux_sym_11024 (fun j => h i j)
    have h_step_49090 : ∑ j ∈ Finset.Ico N (N + 1), h N j = h N N := by
      rw [Finset.sum_Ico_succ_top (le_refl N) (fun j => h N j), Finset.Ico_self,
        Finset.sum_empty, zero_add]
    have hlast : ∑ i ∈ Finset.range (N + 1), h i N
        = (∑ i ∈ Finset.range N, h i N) + h N N :=
      Finset.sum_range_succ (fun i => h i N) N
    rw [hL, hR1, h_step_2433, h_step_49090, ih, hlast, add_assoc]

private theorem finset_sum_eq_lem_43 {T : Type*} [CommRing T] (a b : ℕ → T) (β : T) (N i : ℕ) :
    ∑ j ∈ Finset.Ico i N, a i * b (j - i) * β ^ j
      = ∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k) := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : i + k - i = k := by omega
  simp only [hk]

private theorem finset_sum_mem_of_ideal_lem {T : Type*} [CommRing T] (β : T) (N : ℕ) (J : Ideal T)
    (hβ : β ^ N ∈ J) (a b : ℕ → T) :
    (∑ j ∈ Finset.range N, β ^ j * ∑ i ∈ Finset.range (j + 1), a i * b (j - i))
      - (∑ j ∈ Finset.range N, a j * β ^ j) * (∑ j ∈ Finset.range N, b j * β ^ j) ∈ J := by
  have aux_sym_8200 : (∑ j ∈ Finset.range N, a j * β ^ j) * (∑ j ∈ Finset.range N, b j * β ^ j)
      = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, a i * b k * β ^ (i + k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h_step_35581 : (∑ j ∈ Finset.range N, β ^ j * ∑ i ∈ Finset.range (j + 1), a i * b (j - i))
      = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k) := by
    have e1 : (∑ j ∈ Finset.range N, β ^ j * ∑ i ∈ Finset.range (j + 1), a i * b (j - i))
        = ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range (j + 1), a i * b (j - i) * β ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine e1.trans ((finset_sum_eq_lem_19 N (fun i j => a i * b (j - i) * β ^ j)).trans ?_)
    exact Finset.sum_congr rfl fun i _ => finset_sum_eq_lem_43 a b β N i
  have hdist : (∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k))
      - (∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, a i * b k * β ^ (i + k))
      = ∑ i ∈ Finset.range N, ((∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k))
          - ∑ k ∈ Finset.range N, a i * b k * β ^ (i + k)) := by
    refine (eq_sub_of_add_eq ?_).symm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [aux_sym_8200, h_step_35581, hdist]
  refine Ideal.sum_mem _ fun i hi => ?_
  have aux_sym_11024 : i < N := Finset.mem_range.mp hi
  have hsplit : ∑ k ∈ Finset.range N, a i * b k * β ^ (i + k)
      = (∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k))
        + ∑ k ∈ Finset.Ico (N - i) N, a i * b k * β ^ (i + k) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le (N - i)) (Nat.sub_le N i)).symm
  rw [hsplit]
  have aux_sym_8919 : (∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k))
      - ((∑ k ∈ Finset.range (N - i), a i * b k * β ^ (i + k))
        + ∑ k ∈ Finset.Ico (N - i) N, a i * b k * β ^ (i + k))
      = -(∑ k ∈ Finset.Ico (N - i) N, a i * b k * β ^ (i + k)) := by ring
  rw [aux_sym_8919]
  refine neg_mem (Ideal.sum_mem _ fun k hk => ?_)
  have aux_sym_6640 : N - i ≤ k := (Finset.mem_Ico.mp hk).1
  have aux_sym_5406 : β ^ (i + k) ∈ J := by
    have he : i + k = N + (i + k - N) := by omega
    rw [he, pow_add]
    exact Ideal.mul_mem_right _ _ hβ
  exact Ideal.mul_mem_left _ _ aux_sym_5406

theorem mem_of_derivation_ideal_lem_12 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (J : Ideal S) (hβ : β ^ N ∈ J) (f g : R) :
    derivationRingHomAlgHomDef_16 σ D β N (f * g) - derivationRingHomAlgHomDef_16 σ D β N f * derivationRingHomAlgHomDef_16 σ D β N g ∈ J := by
  have hf : derivationRingHomAlgHomDef_16 σ D β N f
      = ∑ j ∈ Finset.range N, auxDef_8631 σ D j f * β ^ j := rfl
  have hg : derivationRingHomAlgHomDef_16 σ D β N g
      = ∑ j ∈ Finset.range N, auxDef_8631 σ D j g * β ^ j := rfl
  rw [finset_sum_mem_of_derivation_lem σ D β N f g, hf, hg]
  exact finset_sum_mem_of_ideal_lem β N J hβ (fun i => auxDef_8631 σ D i f)
    (fun i => auxDef_8631 σ D i g)

private theorem ideal_eq_of_derivation_ring_hom_lem (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (J : Ideal S) (hN : 1 ≤ N) :
    Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N 1) = 1 := by
  have h1 : D 1 = 0 := by simp
  rw [eq_of_derivation_ring_hom_lem_22 σ D β N hN 1 h1]
  simp

private theorem ideal_of_derivation_ring_hom_lem_2 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (J : Ideal S) (hβ : β ^ N ∈ J) (f g : R) :
    Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N (f * g)) =
      Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N f) *
        Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N g) := by
  have h : derivationRingHomAlgHomDef_16 σ D β N (f * g)
      - derivationRingHomAlgHomDef_16 σ D β N f * derivationRingHomAlgHomDef_16 σ D β N g ∈ J :=
    mem_of_derivation_ideal_lem_12 σ D β N J hβ f g
  have h2 : Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N (f * g))
      = Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N f * derivationRingHomAlgHomDef_16 σ D β N g) :=
    Ideal.Quotient.eq.mpr h
  rw [h2, map_mul]

private theorem ideal_eq_zero_of_derivation_ring_hom_lem (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (J : Ideal S) :
    Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N 0) = 0 := by
  rw [eq_zero_of_derivation_ring_hom_lem_5, map_zero]

private theorem ideal_of_derivation_ring_hom_lem (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (J : Ideal S) (f g : R) :
    Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N (f + g)) =
      Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N f) +
        Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N g) := by
  rw [eq_of_derivation_ring_hom_lem_17, map_add]

def derivationIdealRingHomDef_2 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (J : Ideal S)
    (hN : 1 ≤ N) (hβ : β ^ N ∈ J) : R →+* S ⧸ J :=
  { toFun := fun f => Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N f)
    map_one' := ideal_eq_of_derivation_ring_hom_lem σ D β N J hN
    map_mul' := ideal_of_derivation_ring_hom_lem_2 σ D β N J hβ
    map_zero' := ideal_eq_zero_of_derivation_ring_hom_lem σ D β N J
    map_add' := ideal_of_derivation_ring_hom_lem σ D β N J }

@[simp]
theorem ideal_eq_of_derivation_ring_hom_lem_2 (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (J : Ideal S)
    (hN : 1 ≤ N) (hβ : β ^ N ∈ J) (f : R) :
    derivationIdealRingHomDef_2 σ D β N J hN hβ f = Ideal.Quotient.mk J (derivationRingHomAlgHomDef_16 σ D β N f) :=
  rfl

end Truncated

end AuxNs6572.AuxNs272
