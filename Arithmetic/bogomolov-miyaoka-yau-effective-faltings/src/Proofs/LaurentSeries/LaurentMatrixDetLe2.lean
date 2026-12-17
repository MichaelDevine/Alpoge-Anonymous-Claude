import Proofs.General.AuxLemmas707

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

open AuxNs204
open HahnSeries (single)

section Exponential

private theorem aux_le_lem_8331 (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_2933 (y : ℕ) : 8 * y ≤ ex y := by
  have := aux_le_lem_8331 y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem aux_mono_lem_73 : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem aux_le_lem_3660 (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := aux_le_lem_2933 (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section AuxNs1001

private def AuxNs673 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem AuxNs673.aux_eq_zero_lem_20 {N : ℕ} {y : R⸨X⸩} (h : AuxNs673 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem of_laurent_alg_hom_lem_6 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : AuxNs673 N y) : AuxNs673 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.aux_eq_zero_lem_20 m (by omega)).1 _ (by omega)

private theorem eq_of_finset_lem_48 {G : Finset ℕ} (hG : auxDef_2399 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem of_finset_lem_347 (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem lt_of_finset_lem_27 {G : Finset ℕ} (hG : auxDef_2399 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [eq_of_finset_lem_48 hG]; exact a.2)

private theorem iff_of_finset_lem_41 (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem eq_of_finset_lem_198 {G : Finset ℕ} (hG : auxDef_2399 g G) {k : ℕ} (hk : k ∉ G)
    (aux_sym_969 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, eq_of_finset_lem_48 hG ▸ Nat.count_strict_mono hk aux_sym_969⟩, Nat.nth_count hk⟩

private theorem aux_lem_33096 {C : AuxStruct209 R g} (hC : C.AuxNs91) : auxDef_2399 g C.aux_sym_7455 :=
  ⟨hC.card, hC.range⟩

private theorem aux_mem_lem_286 (C : AuxStruct209 R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem aux_lem_20142 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j N : ℕ} (hj : j ∉ C.aux_sym_7455)
    (h_step_29609 : j < N) (hN : 2 * g ≤ N) : AuxNs673 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.aux_sym_7455 := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.aux_sym_8234 j hj k hk', hjk]

private theorem eq_zero_of_coeff_lem {C : AuxStruct209 R g} (hB : AuxNs4260) (hC : C.AuxNs91) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.aux_sym_7455, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.aux_sym_7455
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem coeff_eq_lem_77 {C : AuxStruct209 R g} (hC : C.AuxNs91) (l : ℕ) {k : ℕ} (hk : k ∉ C.aux_sym_7455) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.aux_sym_7455
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.aux_sym_8234 l hl k hk

end AuxNs1001

section AuxNs6470

private theorem coeff_eq_zero_lem_61 {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : aux_sym_9412.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem coeff_eq_zero_lem_59 {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end AuxNs6470

section Identities

variable {C C' : AuxStruct209 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def laurentMatrixAlgHomDef (C : AuxStruct209 R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem aux_mem_lem_238 {μ : Rˣ} (hiso : C.AuxNs199 C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, aux_mem_lem_286 C l, rfl⟩

private theorem matrix_sum_eq_lem_21 (hB : AuxNs4260) (hC : C.AuxNs91) (hC' : C'.AuxNs91) (hiso : C.AuxNs199 C' 1 Φ)
    {t : R} (ht : C.laurentMatrixDetDef Φ C'.aux_sym_7455 * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.aux_sym_7455) b) = ∑ a : Fin g,
      (t * (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff_lem hB hC' (sub_mem (aux_mem_lem_286 C' _) (sum_mem fun a _ =>
    AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (aux_mem_lem_238 hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases aux_sym_969 : k < 2 * g
  · obtain ⟨b', rfl⟩ := eq_of_finset_lem_198 (aux_lem_33096 hC') hk aux_sym_969
    have hM : ∑ a : Fin g, t * (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))).coeff (-(Nat.nth (· ∉ C'.aux_sym_7455) b' : ℤ)) =
        t * ((laurentMatrixAlgHomDef C Φ C'.aux_sym_7455).adjugate * laurentMatrixAlgHomDef C Φ C'.aux_sym_7455) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [laurentMatrixAlgHomDef, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455).det = C.laurentMatrixDetDef Φ C'.aux_sym_7455 from rfl, ht, one_mul,
      coeff_eq_lem_77 hC' _ (of_finset_lem_347 _ _), sub_eq_zero]
    exact if_congr ((iff_of_finset_lem_41 _).trans eq_comm) rfl rfl
  · rw [not_lt] at aux_sym_969
    rw [aux_lem_20142 hC' (of_finset_lem_347 _ _) (lt_of_finset_lem_27 (aux_lem_33096 hC') b) le_rfl k aux_sym_969,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [of_laurent_alg_hom_lem_6 hiso.1 (aux_lem_20142 hC (of_finset_lem_347 _ _)
      (lt_of_finset_lem_27 (aux_lem_33096 hC) a) le_rfl) k aux_sym_969, mul_zero]

private theorem finset_coeff_eq_lem_3 (hB : AuxNs4260) (hC : C.AuxNs91) (hC' : C'.AuxNs91) (hiso : C.AuxNs199 C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have h_step_19445 : j ∉ C.aux_sym_7455 := fun h => by have := (hC.range j h).2; omega
  have h_step_44033 : j ∉ C'.aux_sym_7455 := fun h => by have := (hC'.range j h).2; omega
  have h_step_17731 := aux_lem_20142 hC h_step_19445 (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => h_step_17731.aux_eq_zero_lem_20 m (by push_cast; omega)).2,
      coeff_eq_lem_77 hC j h_step_19445]
    simp
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff_lem hB hC' (sub_mem (aux_mem_lem_286 C' _) (sub_mem (aux_mem_lem_238 hiso _)
    (sum_mem fun l _ => AuxNs3968.mem_of_laurent_subalgebra_lem_7 _ _ (aux_mem_lem_286 C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeff_eq_lem_77 hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, of_laurent_alg_hom_lem_6 hiso.1 h_step_17731 k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : AuxStruct209 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem aux_lem_27315 (ν : RingSeminorm R) (s : ℕ) : aux_sym_5701 ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem aux_le_lem_566 {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem aux_lem_2561 (hB : AuxNs4260) (hL : auxDef_12900) (h_step_31800 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.AuxNs91) (hC' : C'.AuxNs91) (hiso : C.AuxNs199 C' 1 Φ) (ht : C.laurentMatrixDetDef Φ C'.aux_sym_7455 * t = 1)
    (h_step_3842 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν s (Φ (C.f j))) (b : Fin g) :
    aux_sym_5701 ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.aux_sym_7455) b)) := by
  obtain ⟨-, hy, hsum, -, aux_sym_6395⟩ := hL R ν h_step_31800
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := aux_le_lem_2933 s; omega
  have aux_sym_4074 : ex s ≤ ex (ex s) := by have := aux_le_lem_2933 (ex s); omega
  have h_step_547 : ∀ a : Fin g, aux_sym_5701 ν s (Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))) := fun a =>
    hΦ _ (by have := lt_of_finset_lem_27 (aux_lem_33096 hC) a; omega)
  have hM : ∀ a b', ν (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455 a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (h_step_547 a)).2.2.2.2.2 _ (by omega)
  have hadj := (aux_sym_6395 (Fin g) (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455) (ex s) (by simp; omega) hM).2
  have h_step_36023 : ∀ a, ν (t * (laurentMatrixAlgHomDef C Φ C'.aux_sym_7455).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul h_step_3842 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [matrix_sum_eq_lem_21 hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact aux_le_lem_566 (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (h_step_547 a)).1 σ (by omega))).2.2.2.1 _ (h_step_36023 a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := aux_le_lem_2933 (ex (ex s))
  omega

private theorem aux_le_lem_10013 (hB : AuxNs4260) (hL : auxDef_12900) (h_step_31800 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.AuxNs91) (hC' : C'.AuxNs91) (hiso : C.AuxNs199 C' 1 Φ) (ht : C.laurentMatrixDetDef Φ C'.aux_sym_7455 * t = 1)
    (h_step_3842 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν h_step_31800
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases h_step_47315 : j ∈ C'.aux_sym_7455
  · rw [hC'.zero j h_step_47315]
    exact aux_lem_27315 ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := eq_of_finset_lem_198 (aux_lem_33096 hC') h_step_47315 hj2
    exact (hy _ _ (aux_lem_2561 hB hL h_step_31800 hs hC hC' hiso ht h_step_3842 hΦ b)).1 _
      (aux_le_lem_3660 s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have h_step_31842 : s ≤ σ := aux_le_lem_3660 s (m := 0) (by omega)
  have h_step_32099 : ex s ≤ σ := aux_le_lem_3660 s (m := 1) (by omega)
  have aux_sym_8976 : ∀ l ∈ Finset.range j, aux_sym_5701 ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (aux_le_lem_3660 s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two h_step_32099))
  have h_step_45524 := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact aux_le_lem_566 (by omega)) aux_sym_8976
  have h_step_35130 : aux_sym_5701 ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact aux_le_lem_566 (by omega)) fun i _ => by
      fin_cases i
      · simpa using h_step_35130
      · simpa using (hy _ _ h_step_45524).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [finset_coeff_eq_lem_3 hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := aux_le_lem_2933 σ
  omega

private theorem aux_le_lem_7514 (hL : auxDef_12900) (h_step_31800 : ν 1 ≤ 1) (hC' : C'.AuxNs91) {L : ℕ} (h_step_48459 : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν L (C'.f j)) : ν C'.aux_sym_211 ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨h_step_13455, hy, -, -, aux_sym_6395⟩ := hL R ν h_step_31800
  set E := ex (4 * L + 3) with hE
  have h_step_14446 : L ≤ ex L := by have := aux_le_lem_2933 L; omega
  have hLE : ex L ≤ E := aux_mono_lem_73 (by omega)
  unfold AuxStruct209.aux_sym_211
  refine (aux_sym_6395 _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have h_step_12318 : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with h_step_11123
  have h_step_17361 : aux_sym_5701 ν (4 * L + 3) y := by
    have h1 := h_step_13455 L (2 * g + 1) 1 (by omega) (h_step_31800.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have h_step_17180 : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (aux_lem_20142 hC' h'.2 h'.1.2 le_rfl).aux_eq_zero_lem_20 n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases h_step_19773 : m ∈ C'.aux_sym_7455
      · intro n _
        rw [hC'.zero m h_step_19773, HahnSeries.coeff_zero]
      · exact fun n hn => (aux_lem_20142 hC' h_step_19773 h_step_12318 (by omega)).aux_eq_zero_lem_20 n (by push_cast; omega)
    exact coeff_eq_zero_lem_61 (coeff_eq_zero_lem_61 hA hB) (coeff_eq_zero_lem_59 hD) _ (by omega)
  have h_step_16059 : C'.aux_sym_71 C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold AuxStruct209.aux_sym_71
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [h_step_17180 l (by omega), zero_mul])
  rw [h_step_16059]
  have h_step_52055 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ h_step_17361).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have h_step_5022 : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast aux_le_lem_566 (by omega)
  push_cast at h_step_5022
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (h_step_52055 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (h_step_52055 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h_step_5022 (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem aux_lem_9551 : auxDef_4230 := by
  intro hS hL R _ ν g s t C C' Φ h_step_31800 hs hC hC' hiso ht h_step_3842 hΦ
  have hf := aux_le_lem_10013 hS.aux_sym_9134 hL h_step_31800 hs hC hC' hiso ht h_step_3842 hΦ
  have hmono := (hL R ν h_step_31800).2.1
  have h_step_29554 : ∀ j ≤ 4 * g + 1, aux_sym_5701 ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (aux_le_lem_3660 s (by omega))
  refine ⟨fun j hj => (hmono _ _ (h_step_29554 j hj)).1 _ (aux_le_lem_3660 s (by omega)), ?_⟩
  refine (aux_le_lem_7514 hL h_step_31800 hC' ((aux_le_lem_3660 s (m := 0) (by omega)).trans' hs) h_step_29554).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with h_step_47527
  have h1 : 4 * L + 3 ≤ ex L := by
    have := aux_le_lem_8331 L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := aux_le_lem_2933 (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    aux_mono_lem_73 ((Nat.mul_le_mul_left 3 (aux_mono_lem_73 h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, h_step_47527]; rfl
    _ ≤ ex^[9 * (g + 2)] s := aux_le_lem_3660 s (by omega)

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
