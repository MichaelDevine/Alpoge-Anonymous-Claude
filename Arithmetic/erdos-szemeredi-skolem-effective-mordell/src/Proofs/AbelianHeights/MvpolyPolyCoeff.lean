module
public import Proofs.AbelianHeights.LogHeightFinrankPart4
public import Proofs.AbelianHeights.LogHeightFinrankPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height MvPolynomial IsDedekindDomain Module

private lemma mvpoly_poly_coeff_ne_zero_lem_28 {ι : Type} (M : ℕ) (hM : 1 ≤ M) (T : Finset ι) :
    (∀ m, |(((∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1) ∧
      ∀ m j, j ∉ T → m j ≠ 0 → (∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m j _ hm => ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    · simp only [Finset.prod_empty, coeff_one]
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hm
  | insert a T h_step_hyp_25766 ih =>
    obtain ⟨hb, hs⟩ := ih
    rw [Finset.prod_insert h_step_hyp_25766]
    set p := ∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)
    have key : ∀ m, ((1 - X a ^ M) * p).coeff m =
        p.coeff m - if Finsupp.single a M ≤ m then p.coeff (m - Finsupp.single a M) else 0 := by
      intro m
      rw [sub_mul, one_mul, coeff_sub, mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
      simp
    refine ⟨fun m => ?_, fun m j hj hm => ?_⟩
    · rw [key]
      split_ifs with h
      · have matrix_linear_mem_lem_2736 : m a ≠ 0 := by
          have := h a
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [hs m a h_step_hyp_25766 matrix_linear_mem_lem_2736, zero_sub]
        push_cast
        rw [abs_neg]
        exact hb _
      · simpa using hb m
    · rw [key]
      have h_ne_hyp_46 : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have h_step_hyp_26426 : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hs m j h_step_hyp_26426 hm]
      split_ifs with h
      · rw [hs _ j h_step_hyp_26426]
        · simp
        · simpa [Finsupp.single_apply, Ne.symm h_ne_hyp_46] using hm
      · simp

private lemma prime_spectrum_prop_of_mvpoly_poly_lem (d g : ℕ) (ι : Type) [Fintype ι] (L : Type)
    [Field L] [NumberField L] (hL : finrank ℚ L ≤ d) (ω : ι → 𝓞 L) (q : ℕ) (hq : q.Prime)
    (h_step_hyp_9328 : q ≤ d)
    (hω : ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) :
    ∃ Φ : ι → MvPolynomial ι ℤ,
      (∀ f, (Φ f).totalDegree ≤ (Fintype.card ι + 1) * ((g + 1) * (d ^ d).factorial)) ∧
        (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ 1) ∧
        ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
          ∑ f, aeval ω (Φ f) * ω f ^ g ∉ w.asIdeal := by
  classical
  set M := (g + 1) * (d ^ d).factorial with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_hyp_15442 : g ≤ M := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  set σ := Fintype.equivFin ι
  let Φ : ι → MvPolynomial ι ℤ := fun f =>
    X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M)
  refine ⟨Φ, fun f => ?_, fun f m => ?_, fun w hw => ?_⟩
  ·
    have h1 : ∀ j, (1 - X j ^ M : MvPolynomial ι ℤ).totalDegree ≤ M := fun j =>
      (totalDegree_sub _ _).trans (by simp)
    calc (Φ f).totalDegree
        ≤ (X f ^ (M - g) : MvPolynomial ι ℤ).totalDegree +
            (∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M :
              MvPolynomial ι ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ M + Fintype.card ι * M := by
          gcongr
          · rw [totalDegree_X_pow]
            omega
          · refine (totalDegree_finsetProd _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ M fun j _ => h1 j).trans ?_
            rw [smul_eq_mul]
            gcongr
            exact Finset.card_filter_le _ _
      _ = (Fintype.card ι + 1) * M := by ring
  ·
    obtain ⟨hb, -⟩ :=
      mvpoly_poly_coeff_ne_zero_lem_28 M hM1 (Finset.univ.filter (fun j => σ j < σ f))
    change |(((X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f),
      (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs
    · simpa using hb _
    · simp
  ·
    intro hmem
    set F := 𝓞 L ⧸ w.asIdeal
    let _ : Field F := Ideal.Quotient.field w.asIdeal
    let _ : Fintype F := Fintype.ofFinite F
    set π := Ideal.Quotient.mk w.asIdeal
    have hcard : Fintype.card F ≤ d ^ d := by
      have hdvd : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∣ Algebra.norm ℤ (q : 𝓞 L) :=
        Ideal.absNorm_dvd_norm_of_mem hw
      rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank] at hdvd
      have h_prod_dvd_hyp_2 : Ideal.absNorm w.asIdeal ∣ q ^ finrank ℚ L := by exact_mod_cast hdvd
      have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
      have habs : Ideal.absNorm w.asIdeal = Fintype.card F := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [← habs]
      calc Ideal.absNorm w.asIdeal ≤ q ^ finrank ℚ L := Nat.le_of_dvd hpos h_prod_dvd_hyp_2
        _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hL
        _ ≤ d ^ d := Nat.pow_le_pow_left h_step_hyp_9328 d
    have h_step_hyp_29454 : ∀ a : F, a ≠ 0 → a ^ M = 1 := by
      intro a ha
      have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      have h_step_hyp_42908 : Fintype.card F - 1 ∣ M :=
        (Nat.dvd_factorial (by omega) (by omega)).trans (Dvd.intro_left _ rfl)
      obtain ⟨k, hk⟩ := h_step_hyp_42908
      rw [hk, pow_mul, h1, one_pow]
    obtain ⟨f₀, hf₀, artin_galois_exists_of_submodule_matrix_lem⟩ :=
      (Finset.univ.filter (fun f => ω f ∉ w.asIdeal)).exists_min_image σ
        (by obtain ⟨f, hf⟩ := hω w hw; exact ⟨f, by simp [hf]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀ artin_galois_exists_of_submodule_matrix_lem
    have hbelow : ∀ j, σ j < σ f₀ → π (ω j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra h_step_hyp_29518
      exact absurd (artin_galois_exists_of_submodule_matrix_lem j h_step_hyp_29518) (not_le.mpr hj)
    have h_step_hyp_19036 : π (ω f₀) ^ M = 1 := h_step_hyp_29454 _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have hsum : π (∑ f, aeval ω (Φ f) * ω f ^ g) = 1 := by
      have h_abs_hyp_36 : ∀ f, π (aeval ω (Φ f) * ω f ^ g) = π (ω f) ^ M *
          ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - π (ω j) ^ M) := by
        intro f
        simp only [Φ, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h_le_hyp_15442]
      rw [map_sum, Finset.sum_eq_single f₀]
      · rw [h_abs_hyp_36, h_step_hyp_19036, one_mul]
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbelow j hj, zero_pow (by omega), sub_zero]
      · intro f _ hf
        rw [h_abs_hyp_36]
        rcases lt_or_gt_of_ne (σ.injective.ne hf) with h | h
        · rw [hbelow f h, zero_pow (by omega), zero_mul]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := f₀) (by simp [h]) ?_)
          rw [h_step_hyp_19036, sub_self]
      · simp
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at hsum
    exact zero_ne_one hsum

def abelianHeightsDef_754 (N : ℕ) : ℕ := (N + 1) * ((N + 1) * (N ^ N).factorial)

def IsAbelianHeightsLePred48 (N : ℕ) : ℕ :=
  (N + 1) * (abelianHeightsDef_754 N + 1) ^ N *
    (N * (abelianHeightsDef_754 N + 1) + N + 3 + abelianHeightsDef_754 N) + N

private lemma abelian_heights_le_lem_464 {N d g k : ℕ} (hd : d ≤ N) (hg : g ≤ N)
    (hk : k ≤ N) : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ abelianHeightsDef_754 N := by
  have h1 : d ^ d ≤ N ^ N := by
    rcases Nat.eq_zero_or_pos d with rfl | core_arithmetic_exists_lem_828
    · rcases Nat.eq_zero_or_pos N with rfl | val_fld_4070
      · simp
      · simpa using Nat.one_le_pow N N val_fld_4070
    · calc d ^ d ≤ N ^ d := Nat.pow_le_pow_left hd d
        _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) hd
  have h2 := Nat.factorial_le h1
  unfold abelianHeightsDef_754
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h2)

private lemma abelian_heights_eq_lem_2534 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private lemma abelian_heights_eq_lem_1496 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private lemma abelian_heights_eq_lem_1644 : Primrec abelianHeightsDef_754 := by
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have h : Primrec fun N : ℕ => (N + 1) * ((N + 1) * (N ^ N).factorial) :=
    Primrec.nat_mul.comp hsucc (Primrec.nat_mul.comp hsucc
      (abelian_heights_eq_lem_1496.comp (abelian_heights_eq_lem_2534.comp Primrec.id Primrec.id)))
  exact h.of_eq fun N => rfl

theorem computable_eq_lem_544 : Computable IsAbelianHeightsLePred48 := by
  have hE := abelian_heights_eq_lem_1644
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have val_fld_2826 : Primrec fun N : ℕ => abelianHeightsDef_754 N + 1 := Primrec.succ.comp hE
  have hP : Primrec fun N : ℕ => (abelianHeightsDef_754 N + 1) ^ N :=
    abelian_heights_eq_lem_2534.comp val_fld_2826 Primrec.id
  have hX : Primrec fun N : ℕ =>
      N * (abelianHeightsDef_754 N + 1) + N + 3 + abelianHeightsDef_754 N :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id val_fld_2826) Primrec.id) (Primrec.const 3)) hE
  have h : Primrec fun N : ℕ => (N + 1) * (abelianHeightsDef_754 N + 1) ^ N *
      (N * (abelianHeightsDef_754 N + 1) + N + 3 + abelianHeightsDef_754 N) + N :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hsucc hP) hX) Primrec.id
  exact (h.of_eq fun N => rfl).to_comp

private lemma log_le_lem_558 {N k g D₀ : ℕ}
    (h_eq_hyp_3386 : abelianHeightsDef_754 N = D₀)
    (hk : k ≤ N) (hg : g ≤ N) :
    (g : ℝ) ≤ IsAbelianHeightsLePred48 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * (k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1)) +
        Real.log k ≤ IsAbelianHeightsLePred48 N ∧
      2 * (k + 1) * ((D₀ : ℝ) + 1) ^ k ≤ IsAbelianHeightsLePred48 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * D₀ + g ≤ IsAbelianHeightsLePred48 N := by
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have h_le_hyp_4468 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h_le_hyp_2156 : (g : ℝ) ≤ N := by exact_mod_cast hg
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1) with hβ
  set P : ℝ := ((D₀ : ℝ) + 1) ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have polynomial_rings_lt_lem_106 : 1 ≤ a := one_le_pow₀ (by linarith)
  have h_supp_mem_hyp_66 : a ≤ P := pow_le_pow_right₀ (by linarith) hk
  have h_eq_zero_hyp_4 : 0 ≤ ((N : ℝ) + 1) * P := by positivity
  have h_ne_zero_hyp_1696 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  have hF : (IsAbelianHeightsLePred48 N : ℝ) =
      (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N := by
    rw [hP, ← h_eq_hyp_3386]
    unfold IsAbelianHeightsLePred48
    push_cast
    ring
  have h_le_hyp_9822 : β ≤ N * ((D₀ : ℝ) + 1) + (N + 1) := by
    have h1 : Real.log ((D₀ : ℝ) + 1) ≤ (D₀ : ℝ) + 1 := Real.log_le_self (by linarith)
    have h2 : Real.log ((N : ℝ) + 1) ≤ N + 1 := Real.log_le_self (by linarith)
    have h3 : (k : ℝ) * Real.log ((D₀ : ℝ) + 1) ≤ N * ((D₀ : ℝ) + 1) :=
      mul_le_mul h_le_hyp_4468 h1 (Real.log_nonneg (by linarith)) val_fld_4070
    rw [hβ]
    linarith
  have hka : (k + 1) * a ≤ (N + 1) * P := mul_le_mul (by linarith) h_supp_mem_hyp_66 (by linarith) (by linarith)
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) := by positivity
    linarith
  · have h1 : (k + 1) * a * β ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) :=
      mul_le_mul hka h_le_hyp_9822 h_ne_zero_hyp_1696 h_eq_zero_hyp_4
    have h2 : Real.log k ≤ N := (Real.log_le_self (Nat.cast_nonneg k)).trans h_le_hyp_4468
    have h3 : 0 ≤ (N + 1) * P * (2 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) + (N + 1) * P * (2 + D₀) + N := by ring
    linarith
  · have h1 : 2 * (k + 1) * a ≤ (N + 1) * P * 2 := by nlinarith
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * 2 + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) + N := by ring
    linarith
  · have h1 : (k + 1) * a * D₀ ≤ (N + 1) * P * D₀ := mul_le_mul_of_nonneg_right hka hD0
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * D₀ + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) + N := by ring
    linarith

theorem abelian_heights_eq_lem_2746 : IsPrimeSpectrumIdealFinrankExistsPred2 IsAbelianHeightsLePred48 := by
  classical
  intro N d g ι _ h_le_hyp_7720 h_le_hyp_7400 h_le_hyp_13218 L _ _ hL ω S h_step_hyp_2520 hint hprim
  set D₀ : ℕ := abelianHeightsDef_754 N with h_eq_hyp_3386
  set k : ℕ := Fintype.card ι with hk
  have h_le_hyp_922 : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ D₀ :=
    abelian_heights_le_lem_464 h_le_hyp_7720 h_le_hyp_7400 h_le_hyp_13218
  set c : ℝ := N + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have polynomial_rings_lt_lem_106 : 1 ≤ a := one_le_pow₀ (by linarith)
  have h_ne_zero_hyp_1696 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have h_log_le_hyp_1096 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have h_step_hyp_52744 := log_le_lem_558 (D₀ := D₀) h_eq_hyp_3386.symm h_le_hyp_13218 h_le_hyp_7400
  set PolynomialRingsPointsNs : ℝ := (IsAbelianHeightsLePred48 N : ℝ) with h_step_hyp_42160
  have h_poly_hyp_80 : (g : ℝ) ≤ PolynomialRingsPointsNs := h_step_hyp_52744.1
  have hA1 : (k + 1) * a * β + Real.log k ≤ PolynomialRingsPointsNs := h_step_hyp_52744.2.1
  have hA2 : 2 * (k + 1) * a ≤ PolynomialRingsPointsNs := h_step_hyp_52744.2.2.1
  have val_fld_2980 : (k + 1) * a * D₀ + g ≤ PolynomialRingsPointsNs := h_step_hyp_52744.2.2.2
  have val_fld_5594 : 0 ≤ PolynomialRingsPointsNs := Nat.cast_nonneg _
  clear h_step_hyp_52744
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have val_fld_2864 : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have h_step_hyp_42948 : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp h_step_hyp_2520
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ PolynomialRingsPointsNs * T := mul_le_mul_of_nonneg_right h_poly_hyp_80 val_fld_2864
      have h2 : 0 ≤ PolynomialRingsPointsNs * Real.log |(discr L : ℝ)| := mul_nonneg val_fld_5594 hδ
      have h3 : 0 ≤ PolynomialRingsPointsNs * n := mul_nonneg val_fld_5594 core_arithmetic_le_lem_1142
      have h4 : PolynomialRingsPointsNs * (T + Real.log |(discr L : ℝ)| + n) =
          PolynomialRingsPointsNs * T + PolynomialRingsPointsNs * Real.log |(discr L : ℝ)| + PolynomialRingsPointsNs * n := by ring
      linarith
  have h_mem_hyp_1162 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), h_step_hyp_42948]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases h_step_hyp_9328 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ :=
        prime_spectrum_prop_of_mvpoly_poly_lem d g ι L hL ω' q q.prop h_step_hyp_9328 (h_mem_hyp_1162 q hq)
      exact ⟨Φ, fun f => (h1 f).trans h_le_hyp_922, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        prime_spectrum_ideal_sum_mem_lem d g ι L hL ω' q q.prop (not_le.mp h_step_hyp_9328) (h_mem_hyp_1162 q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ N := by exact_mod_cast (hl f).trans h_le_hyp_7720
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! h_step_hyp_11124 h_step_hyp_54754 h_cont_hyp_42 h_cont_hyp_218 using key
  obtain ⟨e, he1, he0, h_step_hyp_48988⟩ := prime_prod_ne_lem S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * h_step_hyp_11124 q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (h_step_hyp_11124 q f) * ω' f ^ g with hX
  have h_step_hyp_58126 : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw h_step_hyp_59856
    apply h_cont_hyp_218 q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q +
        ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [h_step_hyp_58126, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have h_step_hyp_20056 : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (h_step_hyp_20056 _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (h_step_hyp_20056 _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    change X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem h_step_hyp_59856 h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := prime_spectrum_ideal_mem_of_prime_lem L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set abelianHeightsDef_238 : L := algebraMap (𝓞 L) L x with hxL
  have h_ne_zero_hyp_1910 : abelianHeightsDef_238 ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / abelianHeightsDef_238, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / abelianHeightsDef_238 * ω f ^ g = abelianHeightsDef_238 / abelianHeightsDef_238 := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_step_hyp_42948]
      ring
    rw [hsum, div_self h_ne_zero_hyp_1910]
  · intro f q hq w hw
    have core_arithmetic_eq_lem_15176 : w.valuation L abelianHeightsDef_238 = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, core_arithmetic_eq_lem_15176, div_one]
    exact w.valuation_le_one _
  set CoreArithmeticInjNs2 : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with h_prod_le_hyp_18
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have h_step_hyp_57352 : CoreArithmeticInjNs2 = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [h_prod_le_hyp_18]
    push_cast
    rfl
  have h_step_hyp_18246 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have h_le_hyp_11118 : 1 ≤ CoreArithmeticInjNs2 := by
    rw [h_step_hyp_57352]
    exact_mod_cast (Nat.one_le_two_pow).trans h_step_hyp_18246
  have h_log_hyp_570 : Real.log CoreArithmeticInjNs2 = sq := by
    rw [h_prod_le_hyp_18, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have h_le_hyp_7788 : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have IsPolyCoeffNatDegLePred6 : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h_step_hyp_54754 q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ CoreArithmeticInjNs2 * CoreArithmeticInjNs2 * c := fun f m => by
    have abs_eq_lem_1044 : (Φ f).coeff m = ∑ q ∈ S, e q * (h_step_hyp_11124 q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [abs_eq_lem_1044]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_abs_hyp_36 : ∀ q ∈ S, |(e q : ℝ) * ((h_step_hyp_11124 q f).coeff m : ℝ)| ≤ CoreArithmeticInjNs2 * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ CoreArithmeticInjNs2 := by
        rw [abs_of_nonneg (by exact_mod_cast (h_step_hyp_48988 q hq).1), h_prod_le_hyp_18]
        exact_mod_cast (h_step_hyp_48988 q hq).2
      exact mul_le_mul he (h_cont_hyp_42 q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ CoreArithmeticInjNs2 := by
      rw [h_step_hyp_57352]
      exact_mod_cast (Nat.lt_two_pow_self).le.trans h_step_hyp_18246
    have : 0 ≤ CoreArithmeticInjNs2 * c := by positivity
    nlinarith
  have norm_le_lem_26 : 1 ≤ CoreArithmeticInjNs2 * CoreArithmeticInjNs2 * c := by
    have : 1 ≤ CoreArithmeticInjNs2 * CoreArithmeticInjNs2 := one_le_mul_of_one_le_of_one_le h_le_hyp_11118 h_le_hyp_11118
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (CoreArithmeticInjNs2 * CoreArithmeticInjNs2 * c)) + D₀ * T) with hR
  have h_mvpoly_poly_ne_zero_hyp : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact mvpoly_poly_log_height_le_lem_4 ω (Φ f) D₀ (CoreArithmeticInjNs2 * CoreArithmeticInjNs2 * c) (IsPolyCoeffNatDegLePred6 f) (hcoeff f) norm_le_lem_26
  have hxh : logHeight₁ abelianHeightsDef_238 ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : abelianHeightsDef_238 = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_step_hyp_42948]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (h_mvpoly_poly_ne_zero_hyp f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h_step_hyp_20170 : logHeight₁ (algebraMap (𝓞 L) L (B f) / abelianHeightsDef_238) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (h_mvpoly_poly_ne_zero_hyp f) hxh
  refine h_step_hyp_20170.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), h_log_hyp_570]
  have h_step_hyp_41780 : 0 ≤ n * sq := mul_nonneg core_arithmetic_le_lem_1142 h_le_hyp_7788
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ PolynomialRingsPointsNs * n + PolynomialRingsPointsNs * (n * sq) + PolynomialRingsPointsNs * T := by
        gcongr
    _ ≤ PolynomialRingsPointsNs * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg val_fld_5594 hδ
        have : PolynomialRingsPointsNs * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            PolynomialRingsPointsNs * n + PolynomialRingsPointsNs * (n * sq) + PolynomialRingsPointsNs * T + PolynomialRingsPointsNs * Real.log |(discr L : ℝ)| := by ring
        linarith

theorem abelian_heights_eq_lem_2492 : IsComputableExistsPred56 :=
  ⟨IsAbelianHeightsLePred48, computable_eq_lem_544, abelian_heights_eq_lem_2746⟩

end Arithmetic2.AbelianHeights
