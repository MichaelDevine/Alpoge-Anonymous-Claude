import Proofs.NumberField.NumberFieldPlaceMvpoly88

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField MvPolynomial

section h_step_11488
variable {R : Type} [CommRing R] {r : ℕ}

private def idealDef_104 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem aux_iff_lem_158 {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ idealDef_104 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem mem_of_mvpoly_lem_94 (η : MvPolynomial (Fin r) R) : η ∈ idealDef_104 R r 0 :=
  aux_iff_lem_158.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem aux_le_lem_5292 {a b : ℕ} (h : a ≤ b) : idealDef_104 R r b ≤ idealDef_104 R r a :=
  fun _ hη => aux_iff_lem_158.2 fun μ hμ => aux_iff_lem_158.1 hη μ (lt_of_lt_of_le hμ h)

private theorem aux_mem_lem_1249 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealDef_104 R r a) (hy : y ∈ idealDef_104 R r b) : x * y ∈ idealDef_104 R r (a + b) := by
  classical
  refine aux_iff_lem_158.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [aux_iff_lem_158.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [aux_iff_lem_158.1 hy _ h2]

private theorem mvpoly_mem_lem_20 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ idealDef_104 R r 1 := by
  refine aux_iff_lem_158.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem aux_mem_lem_2438 (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ idealDef_104 R r ν.degree := by
  classical
  refine aux_iff_lem_158.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem mem_of_mvpoly_coeff_lem_4 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ idealDef_104 R r 1 := by
  refine aux_iff_lem_158.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem iff_of_mvpoly_lem_38 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    AuxNs6423 m η η' ↔ η - η' ∈ idealDef_104 R r m := by
  simp only [AuxNs6423, aux_iff_lem_158, coeff_sub, sub_eq_zero]

private theorem prod_mem_lem_6 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ idealDef_104 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ idealDef_104 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ idealDef_104 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ idealDef_104 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨mem_of_mvpoly_lem_94 _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have aux_sym_6640 := hx k (Finset.mem_insert_self k S)
    have aux_sym_969 := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨aux_mem_lem_1249 aux_sym_6640 h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := aux_mem_lem_1249 aux_sym_969 h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ idealDef_104 R r (a k) := by
        have h4 := Ideal.sub_mem _ aux_sym_6640 (aux_le_lem_5292 (Nat.le_succ _) aux_sym_969)
        simpa using h4
      have h5 := aux_mem_lem_1249 hyk h2
      rwa [← add_assoc] at h5

private theorem aux_mem_lem_1730 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ idealDef_104 R r a) (hxy : x - y ∈ idealDef_104 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ idealDef_104 R r (n * a) ∧ x ^ n - y ^ n ∈ idealDef_104 R r (n * a + 1) := by
  have h := prod_mem_lem_6 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end h_step_11488

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem eq_of_mvpoly_lem_80 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    aux_sym_6628 s (P + Q) = aux_sym_6628 s P + aux_sym_6628 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem of_mvpoly_lem_197 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    aux_sym_6628 s (P * Q) = aux_sym_6628 s P * aux_sym_6628 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem eq_of_mvpoly_lem_20 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    aux_sym_6628 s (P ^ n) = aux_sym_6628 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem prod_eq_of_mvpoly_finset_lem_3 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : aux_sym_6628 s (∏ k ∈ S, P k) = ∏ k ∈ S, aux_sym_6628 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem aux_eq_zero_lem_1545 (s : Fin r → 𝓞 F) : aux_sym_6628 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem coeff_aeval_eq_of_mvpoly_lem_12 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (aux_sym_6628 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem aeval_lem_21 (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def AuxNs5468 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - aux_sym_6628 s P ∈ idealDef_104 (𝓞 F) r m

private theorem of_mvpoly_lem_339 (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ idealDef_104 (𝓞 F) r m) : AuxNs5468 s m η :=
  ⟨0, by rwa [aux_eq_zero_lem_1545, sub_zero]⟩

private theorem AuxNs5468.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : AuxNs5468 s m η) (h' : AuxNs5468 s m η') : AuxNs5468 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [eq_of_mvpoly_lem_80, show η + η' - (aux_sym_6628 s P + aux_sym_6628 s P') =
    (η - aux_sym_6628 s P) + (η' - aux_sym_6628 s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem sum_mem_of_mvpoly_finset_lem_15 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, AuxNs5468 s m (η k)) :
    AuxNs5468 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (AuxNs5468 s m) (fun _ _ => AuxNs5468.add)
    (of_mvpoly_lem_339 s (Submodule.zero_mem _)) h

private theorem AuxNs5468.of_mvpoly_lem_197 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : AuxNs5468 s m η) (Q : MvPolynomial (Fin r) ℤ) : AuxNs5468 s m (aux_sym_6628 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [aux_sym_5167.aux_sym_10058.of_mvpoly_lem_197, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem of_mvpoly_lem_176 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - aux_sym_6628 s (Q i) ∈ idealDef_104 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    AuxNs5468 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨aux_sym_6463, hPa⟩ := aeval_lem_21 s hs a
  have h_step_37235 : ∀ i, d * X i ∈ idealDef_104 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (mvpoly_mem_lem_20 i)
  have aux_sym_5406 : ∀ i, (d * X i) ^ μ i ∈ idealDef_104 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - aux_sym_6628 s (Q i) ^ μ i ∈ idealDef_104 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using aux_mem_lem_1730 (h_step_37235 i) (hQ i) (μ i)
  have aux_sym_8200 := prod_mem_lem_6 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => aux_sym_6628 s (Q i) ^ μ i) (fun i _ => (aux_sym_5406 i).1) (fun i _ => (aux_sym_5406 i).2)
  rw [← Finsupp.degree_apply] at aux_sym_8200
  have h_step_43722 : C a - aux_sym_6628 s aux_sym_6463 ∈ idealDef_104 (𝓞 F) r 1 := by
    have h := mem_of_mvpoly_coeff_lem_4 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := mem_of_mvpoly_coeff_lem_4 (R := 𝓞 F) (η := aux_sym_6628 s aux_sym_6463)
      ((coeff_aeval_eq_of_mvpoly_lem_12 s aux_sym_6463).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨aux_sym_6463 * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, aux_sym_5167.aux_sym_10058.of_mvpoly_lem_197, prod_eq_of_mvpoly_finset_lem_3]
  simp only [eq_of_mvpoly_lem_20]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      aux_sym_6628 s aux_sym_6463 * ∏ i ∈ μ.support, aux_sym_6628 s (Q i) ^ μ i =
      (C a - aux_sym_6628 s aux_sym_6463) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        aux_sym_6628 s aux_sym_6463 * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, aux_sym_6628 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ aux_sym_8200.2)
  have h := aux_mem_lem_1249 h_step_43722 aux_sym_8200.1
  rwa [add_comm 1] at h

private theorem of_mvpoly_lem_385 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - aux_sym_6628 s (Q i) ∈ idealDef_104 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ idealDef_104 (𝓞 F) r j) :
    AuxNs5468 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sum_mem_of_mvpoly_finset_lem_15 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [aux_iff_lem_158.1 hη ν h, monomial_zero, mul_zero]
    exact of_mvpoly_lem_339 s (Submodule.zero_mem _)
  · subst h
    exact of_mvpoly_lem_176 hs hQ ν _
  · exact of_mvpoly_lem_339 s (Ideal.mul_mem_left _ _
      (aux_le_lem_5292 (by omega) (aux_mem_lem_2438 ν _)))

private theorem of_mvpoly_lem_44 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {h_step_6850 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, aux_sym_6628 s h_step_6850 * X i - aux_sym_6628 s (Q i) ∈ idealDef_104 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : AuxNs5468 s k (aux_sym_6628 s h_step_6850 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact of_mvpoly_lem_339 s (mem_of_mvpoly_lem_94 _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := of_mvpoly_lem_385 hs hQ k hP
    refine ⟨h_step_6850 ^ (2 * k + 1) * P + h_step_6850 ^ (k + 1) * Q', ?_⟩
    rw [eq_of_mvpoly_lem_80, aux_sym_5167.aux_sym_10058.of_mvpoly_lem_197, aux_sym_5167.aux_sym_10058.of_mvpoly_lem_197, eq_of_mvpoly_lem_20,
      eq_of_mvpoly_lem_20]
    rw [show aux_sym_6628 s h_step_6850 ^ ((k + 1) ^ 2) * η -
        (aux_sym_6628 s h_step_6850 ^ (2 * k + 1) * aux_sym_6628 s P + aux_sym_6628 s h_step_6850 ^ (k + 1) * aux_sym_6628 s Q') =
        aux_sym_6628 s h_step_6850 ^ (k + 1) * (aux_sym_6628 s h_step_6850 ^ k * (aux_sym_6628 s h_step_6850 ^ (k ^ 2) * η -
          aux_sym_6628 s P) - aux_sym_6628 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem aux_le_lem_10480 {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem aux_lem_20699 : numberFieldMvpolyDef_9 := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨h_step_6850, h_step_47915⟩ := aeval_lem_21 s hs δ
  set d := aux_sym_6628 s h_step_6850 with hd
  have hε : C δ - d ∈ idealDef_104 (𝓞 F) r 1 := by
    have h := mem_of_mvpoly_coeff_lem_4 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := mem_of_mvpoly_coeff_lem_4 (R := 𝓞 F) (η := d) ((coeff_aeval_eq_of_mvpoly_lem_12 s h_step_6850).trans h_step_47915)
    simpa using Ideal.sub_mem _ h h'
  have h_step_17414 : ∀ i, d * X i - aux_sym_6628 s (Q i) ∈ idealDef_104 (𝓞 F) r 2 := fun i => by
    have h1 := aux_mem_lem_1249 hε (mvpoly_mem_lem_20 (R := 𝓞 F) i)
    have h2 := (iff_of_mvpoly_lem_38 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - aux_sym_6628 s (Q i) =
      -((C δ - d) * X i) - (aux_sym_6628 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have h_step_7688 : AuxNs5468 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine sum_mem_of_mvpoly_finset_lem_15 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases aux_sym_9143 : m ≤ m ^ 3 - k
    · refine of_mvpoly_lem_339 s ?_
      have h := (aux_mem_lem_1730 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (aux_le_lem_5292 aux_sym_9143 h)
    · have aux_sym_969 : m ^ 2 ≤ k := aux_le_lem_10480 hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (of_mvpoly_lem_44 hs h_step_17414 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).of_mvpoly_lem_197
        (h_step_6850 ^ (k - m ^ 2))
      rw [eq_of_mvpoly_lem_20, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel aux_sym_969, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := h_step_7688
  exact ⟨P, (iff_of_mvpoly_lem_38 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end aux_sym_5167.aux_sym_10058
