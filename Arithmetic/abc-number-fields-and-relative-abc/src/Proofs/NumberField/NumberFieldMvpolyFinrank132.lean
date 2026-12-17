import Proofs.NumberField.NumberFieldPlaceMvpoly146

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

section AuxNs1114
variable {R : Type} [CommRing R] {r : ℕ}

private def AuxNs3962 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma of_mvpoly_lem_104 (p : MvPolynomial (Fin r) R) : AuxNs3962 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma AuxNs3962.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : AuxNs3962 a p)
    (hb : b ≤ a) : AuxNs3962 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma AuxNs3962.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : AuxNs3962 a p)
    (hq : AuxNs3962 b q) : AuxNs3962 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have aux_sym_8921 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma of_mvpoly_lem_368 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    AuxNs3962 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma AuxNs3962.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : AuxNs3962 a p) (k : ℕ) :
    AuxNs3962 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact of_mvpoly_lem_104 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma sum_prod_mem_of_mvpoly_lem_8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, AuxNs3962 (a i) (f i)) :
    AuxNs3962 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_mvpoly_lem_104 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sum_mem_of_mvpoly_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, AuxNs3962 n (f i)) : AuxNs3962 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma aeval_of_mvpoly_lem_74 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : AuxNs3962 n p) : AuxNs3962 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sum_mem_of_mvpoly_finset_lem_3 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have aux_sym_8200 : AuxNs3962 d.degree (∏ i, Φ i ^ d i) := by
    have := sum_prod_mem_of_mvpoly_lem_8 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (of_mvpoly_lem_368 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (of_mvpoly_lem_104 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (aux_sym_8200.mono hn)

private lemma aeval_of_mvpoly_lem_100 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : AuxNs6423 m η η') : AuxNs6423 m (aeval Φ η) (aeval Φ η') := by
  have hd : AuxNs3962 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := aeval_of_mvpoly_lem_74 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end AuxNs1114

section AuxNs6858
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma aux_eq_lem_14359 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (aux_sym_6628 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_6628]
  | add p q hp hq => simp only [aux_sym_6628, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [aux_sym_6628, map_mul] at hp ⊢; rw [hp]; simp

private lemma mem_of_mvpoly_lem_15 {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ aux_decl_31 s)
    (h : AuxNs6423 m (aux_sym_6628 s P') (aux_sym_6628 s P)) : P' ∈ aux_decl_31 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (aux_sym_6628 s P') = constantCoeff (aux_sym_6628 s P) at h0
  rw [aux_eq_lem_14359, aux_eq_lem_14359] at h0
  simp only [aux_decl_31, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma aux_lt_lem_798 {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ aux_decl_961 r m) :
    μ.degree < m := by
  simp only [aux_decl_961, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma aux_le_lem_438 (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma aux_le_lem_9731 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma aux_le_lem_6995 : 2 ≤ finrankExpDef F := by
  unfold finrankExpDef
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp (aux_le_lem_9731 F)
  have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_le_lem_72 : Real.log (finrankExpDef F) ≤ logDef_110 F := by
  unfold logDef_110
  have hc := aux_le_lem_6995 F
  have := Real.log_le_log (by linarith) (by linarith : finrankExpDef F ≤ 3 * finrankExpDef F)
  linarith [aux_le_lem_9731 F]

variable (F) in
private lemma aux_le_lem_2334 : 0 ≤ logDef_110 F := by
  have := Real.log_nonneg (by linarith [aux_le_lem_6995 F] : (1 : ℝ) ≤ finrankExpDef F)
  linarith [log_le_lem_72 F]

variable (F) in
private lemma log_le_lem_424 : 0 ≤ Real.log (finrankExpLogDef F) := by
  unfold finrankExpLogDef
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma aux_le_lem_1784 : (2 : ℝ) ≤ aux_decl_193 F := by
  unfold aux_decl_193
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma exp_le_lem_226 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_le_lem_150 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end AuxNs6858

theorem aux_lem_17817 : auxDef_2039 := by
  intro h_step_28198 hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ h_step_353 h_step_44644 h_step_26624
  obtain ⟨h_step_6812, h_step_16932, h_step_13402⟩ := hs.size
  have h_step_11495 := aux_le_lem_2334 F
  have hbl := log_le_lem_424 F
  have aux_sym_4448 := aux_le_lem_1784 F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have h_step_22153 : (r : ℝ) ≤ Λ := by linarith
  have h_step_24721 : logDef_110 F ≤ Λ := by linarith
  have h_step_40942 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 h_step_6812
    linarith
  have h_step_24673 : 0 ≤ Λ := by linarith
  have h_step_14704 : 0 ≤ Λ + aux_decl_193 F := by linarith
  have h_step_8519 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + aux_decl_193 F) := mul_nonneg (by positivity) h_step_14704
  have h_step_4308 : (0 : ℝ) ≤ m ^ 5 * logDef_110 F + 40 * m ^ 4 * (r + aux_decl_193 F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) h_step_11495) (by positivity)
  have aux_sym_3753 : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have h_step_34485 : aux_decl_961 r m = ∅ := by
      unfold aux_decl_961
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [h_step_34485]
      simp
    · rw [aux_sym_3753]
      exact Real.one_le_exp h_step_8519
    · simp [h_step_34485]
    · simp [h_step_34485]
    · rw [h_step_34485, Finset.sum_empty]
      exact h_step_4308
  have aux_sym_3668 : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast aux_sym_3668
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (aux_sym_42 s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.aux_sym_2690.lift x
    exact ⟨c, hc⟩
  have h_step_29846 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have h_step_22582 := h_step_28198 F r m s δ hsurj h_step_44644
  have h_step_48130 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logDef_110 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logDef_110 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) h_step_353 _
      _ = Real.exp (m ^ 3 * logDef_110 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h_step_16776 := aux_le_lem_6995 F
  have h_step_18229 := log_le_lem_72 F
  have h_step_52874 : 0 ≤ Real.log (finrankExpDef F) := Real.log_nonneg (by linarith)
  obtain ⟨β, h_step_28129⟩ : ∃ β : ℝ, β = Real.log (finrankExpDef F) + m ^ 3 * logDef_110 F := ⟨_, rfl⟩
  obtain ⟨A, h_step_53407⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have h_step_55067 : 0 ≤ (m : ℝ) ^ 3 * logDef_110 F := mul_nonneg (by positivity) h_step_11495
  have h_step_45916 : 0 ≤ β := by rw [h_step_28129]; linarith
  have h_step_22145 : β ≤ A := by
    rw [h_step_53407]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have h_step_37854 : 0 ≤ A := by linarith
  have h_step_2848 : finrankExpDef F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [h_step_28129, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left h_step_48130 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A aux_sym_3668 h12 h_step_29846 h_step_22582 h_step_26624 h_step_2848 h_step_22145
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.aux_sym_5991 i).1
  have h_step_45126 := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 h_step_6812 h_step_45916 h_step_53407.ge hΦ h_step_29846 h_step_22582 h_step_2848
  obtain ⟨⟨rank, h_step_54495, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have h_step_6692 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + aux_decl_193 F) ≤ (m : ℝ) ^ 5 * (Λ + aux_decl_193 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) h_step_14704
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + aux_decl_193 F) := by
    have p1 : (m : ℝ) ^ 3 * logDef_110 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left h_step_24721 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left h_step_22153 (by positivity)
    have aux_sym_2364 : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 h_step_24673
    have aux_sym_7726 : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left h_step_24673 (one_le_pow₀ hM1)
    have aux_sym_9678 : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + aux_decl_193 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_9482 : 0 ≤ (m : ℝ) ^ 3 * aux_decl_193 F := by positivity
    rw [h_step_53407, h_step_28129]
    linarith
  have h_step_14371 : 500 * (m : ℝ) ^ 5 * (Λ + aux_decl_193 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + aux_decl_193 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) h_step_14704
  have h_step_19096 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + aux_decl_193 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have h_step_54832 : (m : ℝ) ^ 3 * (r + aux_decl_193 F) ≤ (m : ℝ) ^ 3 * (Λ + aux_decl_193 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, h_step_54495, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨h_step_29846, h_step_48130.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logDef_110 F ≤ (m : ℝ) ^ 3 * (Λ + aux_decl_193 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [aux_sym_3753]; exact Real.one_le_exp h_step_8519⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (aux_lt_lem_798 hμ).le
    have aux_sym_4153 : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast aux_le_lem_438 μ i₁
    have aux_sym_2090 : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast aux_le_lem_438 μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) ≤
          (m : ℝ) ^ 3 * logDef_110 F := by
      split_ifs
      · exact ⟨h_step_55067, le_rfl⟩
      · exact ⟨le_rfl, h_step_55067⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul h_step_40942 hD (Nat.cast_nonneg _) h_step_24673
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg h_step_6812 (Nat.cast_nonneg _)
    have aux_sym_7858 : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (aux_sym_2090.trans hD) h_step_37854
    have aux_sym_755 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_step_37854
    have aux_sym_6595 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (aux_sym_4153.trans hD) h_step_37854
    have aux_sym_8197 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) h_step_37854
    have h_step_33036 : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + aux_decl_193 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have aux_sym_8291 : (m : ℝ) ^ 3 * logDef_110 F ≤ (m : ℝ) ^ 3 * (Λ + aux_decl_193 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_1340 : (m : ℝ) * 2 ≤ m * (Λ + aux_decl_193 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_10327 : Λ * m ≤ m * (Λ + aux_decl_193 F) := by
      have : 0 ≤ (m : ℝ) * aux_decl_193 F := by positivity
      linarith
    have h_step_19138 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have aux_sym_8921 := aux_lt_lem_798 hμ
    obtain ⟨P, h_step_34635, h_step_19174, h_step_26150, h_step_39703⟩ := h_step_45126 μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) := by
      split_ifs
      · exact h_step_48130
      · simp
    obtain ⟨P', h_step_54909, h_step_12138⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P h_step_39703
    refine ⟨P', mem_of_mvpoly_lem_15 (by omega) h_step_34635 h_step_54909, ?_, ?_, ?_⟩
    · rw [aeval_of_mvpoly_lem_100 h_step_6692 h_step_54909 μ aux_sym_8921]
      exact h_step_19174
    · intro ν hν hlt
      rw [aeval_of_mvpoly_lem_100 h_step_6692 h_step_54909 ν (aux_lt_lem_798 hν)]
      refine h_step_26150 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨h_step_12138.1, fun ν => (h_step_12138.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (exp_le_lem_226 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have h_step_35130 : 30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + aux_decl_193 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + aux_decl_193 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have h_step_29447 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + aux_decl_193 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + aux_decl_193 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + aux_decl_193 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + aux_decl_193 F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_le_lem_150 h_step_35130 h_step_29447)
  · have h_step_12338 : ∀ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl h_step_12338, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 3 * m) ≤
        ∑ μ ∈ aux_decl_961 r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ aux_decl_961 r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logDef_110 F else 0) ≤
        ∑ μ ∈ (aux_decl_961 r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logDef_110 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) h_step_55067
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h_step_31557 : ((aux_decl_961 r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have h_step_10414 : (((aux_decl_961 r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + aux_decl_193 F := by linarith
    have aux_sym_5336 := mul_le_mul_of_nonneg_right h_step_31557
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 3 * m))
    have aux_sym_5555 : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + aux_decl_193 F) + 3 * m) ≤
        40 * m ^ 4 * (r + aux_decl_193 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + aux_decl_193 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have aux_sym_2616 : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have aux_sym_3657 := mul_le_mul_of_nonneg_left aux_sym_5555 (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have aux_sym_9236 := mul_le_mul_of_nonneg_right h_step_10414
      (mul_nonneg (by positivity) h_step_55067 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logDef_110 F))
    linarith

end aux_sym_5167.aux_sym_10058
