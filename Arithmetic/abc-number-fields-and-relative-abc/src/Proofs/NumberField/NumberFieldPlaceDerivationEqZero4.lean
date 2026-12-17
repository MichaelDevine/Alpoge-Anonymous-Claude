import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceFinrankLe91

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

section AuxNs1114
variable {R : Type} [CommRing R] {r : ℕ}

private lemma aux_sym_7839 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
    μ = 0 ∨ ∃ j, μ = Finsupp.single j 1 := by
  rcases eq_or_ne μ 0 with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  rw [Finsupp.degree_eq_sum] at h
  refine ⟨j, Finsupp.ext fun i => ?_⟩
  have hj1 : μ j ≤ ∑ k, μ k :=
    Finset.single_le_sum (f := fun k => μ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.single_eq_same]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  · have := Finset.add_le_sum (f := fun k => μ k) (s := Finset.univ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    rw [Finsupp.single_eq_of_ne hij]
    omega

private lemma of_mvpoly_coeff_lem_12 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : AuxNs6423 2 A B := by
  intro μ hμ
  rcases aux_sym_7839 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma AuxNs6423.aux_lem_572 {A B : MvPolynomial (Fin r) R} (h : AuxNs6423 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma AuxNs6423.coeff_finsupp_eq_of_mvpoly_lem_2 {A B : MvPolynomial (Fin r) R} (h : AuxNs6423 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma mvpoly_coeff_eq_lem (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end AuxNs1114

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma coeff_aeval_eq_of_mvpoly_lem_12 (P : MvPolynomial (Fin r) ℤ) :
    (aux_sym_6628 s P).coeff 0 = aeval s P := by
  change constantCoeff (aux_sym_6628 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_6628]
  | add p q hp hq => simp only [aux_sym_6628, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [aux_sym_6628, map_mul, aeval_X] at *; rw [hp]; simp

private lemma mvpoly_eq_lem_112 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (aux_sym_6628 s P) = aux_sym_6628 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_6628]
  | add p q hp hq => simp only [aux_sym_6628, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [aux_sym_6628, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma mvpoly_coeff_eq_lem_41 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (aux_sym_6628 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (aux_sym_6628 s P) 0
  rw [mvpoly_eq_lem_112, coeff_aeval_eq_of_mvpoly_lem_12] at h
  simpa using h.symm

private lemma mvpoly_aeval_surjective_lem (hs : Function.Surjective (aux_sym_42 s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [aux_sym_42, auxDef_10582]

private def aux_sym_5438 (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma mvpoly_aeval_eq_lem_33 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    aux_sym_5438 s P j = aeval s (pderiv j P) := rfl

private lemma eq_of_mvpoly_lem_30 (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_5438 s (P + Q) = aux_sym_5438 s P + aux_sym_5438 s Q := by
  ext j; simp [aux_sym_5438]

private lemma eq_of_mvpoly_lem_149 (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_5438 s (P - Q) = aux_sym_5438 s P - aux_sym_5438 s Q := by
  ext j; simp [aux_sym_5438]

private lemma aeval_eq_of_mvpoly_lem_210 (P Q : MvPolynomial (Fin r) ℤ) :
    aux_sym_5438 s (P * Q) = aeval s P • aux_sym_5438 s Q + aeval s Q • aux_sym_5438 s P := by
  ext j; simp [aux_sym_5438, Derivation.leibniz]

private lemma aeval_eq_of_mvpoly_lem_163 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    aux_sym_5438 s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • aux_sym_5438 s P := by
  ext j; simp [aux_sym_5438]; ring

private lemma aux_eq_lem_11728 (i : Fin r) : aux_sym_5438 s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [aux_sym_5438, pderiv_X]
  · simp [aux_sym_5438, pderiv_X, h, Ne.symm h]

private lemma aux_eq_lem_11436 (i : Fin r) (v : ℤ) : aux_sym_5438 s (X i - C v) = Pi.single i 1 := by
  rw [eq_of_mvpoly_lem_149, ← aux_eq_lem_11728 s i]
  ext j; simp [aux_sym_5438]

private def aux_sym_7300 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ aux_sym_5438 s P = g}

private lemma aeval_eq_zero_of_mvpoly_lem_19
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ aux_sym_7300 s) : ∃ P, aeval s P = 0 ∧ aux_sym_5438 s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [aux_sym_5438]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], eq_of_mvpoly_lem_30 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [aeval_eq_of_mvpoly_lem_210, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma sum_eq_lem_846 {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma le_of_submodule_lem_34 {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [sum_eq_lem_846 x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma le_of_submodule_ideal_lem {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (aux_sym_5952 : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl aux_sym_5952) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma ideal_le_lem_14 {P : Ideal (𝓞 F)} [h_step_1237 : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (h_step_53384 : θ ∈ P) (h_step_14488 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP h_step_1237.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_step_45794⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at h_step_45794
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 h_step_53384) (Ideal.pow_le_self two_ne_zero)
    rw [h_step_45794, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact h_step_1237.ne_top hle
  · rw [h_step_45794, pow_one]
  · rw [h_step_45794] at hmem
    exact absurd hmem h_step_14488

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma le_of_mvpoly_ideal_lem_10
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [h_step_1237 : P.IsMaximal] (hP : P ≠ ⊥) (h_step_53384 : θ ∈ P)
    (h_step_14488 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ aux_sym_7300 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ aux_sym_7300 s) ⊔ P • ⊤ with hK'
  have aux_sym_2955 : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → aux_sym_5438 s Q' ∈ K' → aux_sym_5438 s Q ∈ K' := by
    intro Q Q' h h'
    have hd : aux_sym_5438 s Q - aux_sym_5438 s Q' ∈ K' := by
      rw [← eq_of_mvpoly_lem_149]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → aux_sym_5438 s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → aux_sym_5438 s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [aeval_eq_of_mvpoly_lem_210]
      exact K'.add_mem (aux_sym_2955 _ ha _) (aux_sym_2955 _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [eq_of_mvpoly_lem_30]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have h_step_11845 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → aux_sym_5438 s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (ideal_le_lem_14 hP h_step_53384 h_step_14488 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, h_step_11845]) ?_
    rw [eq_of_mvpoly_lem_30, aeval_eq_of_mvpoly_lem_210, aux_eq_lem_11436, h_step_11845]
    refine K'.add_mem (K'.add_mem ?_ (aux_sym_2955 _ h_step_53384 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have aux_sym_5406 : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have aux_sym_3246 : ∀ Q, aux_sym_5438 s Q ∈ K' := by
    intro Q
    have hsplit : aux_sym_5438 s Q =
        aux_sym_5438 s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + aux_sym_5438 s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [eq_of_mvpoly_lem_149, sub_add_cancel]
    rw [hsplit, aeval_eq_of_mvpoly_lem_163]
    exact K'.add_mem (hP1 _ (aux_sym_5406 (aeval s Q)) _ (by simp)) (aux_sym_2955 _ (P.mul_mem_right _ hq) _)
  exact le_of_submodule_lem_34 fun i => aux_eq_lem_11728 s i ▸ aux_sym_3246 (X i)

private lemma le_of_mvpoly_ideal_lem
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (aux_sym_6035 : δ ≠ 0)
    (h_step_45155 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ aux_sym_7300 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ aux_sym_7300 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ aux_sym_7300 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact aux_sym_6035 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have h_step_39298 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := h_step_45155 p inferInstance h_step_39298
      exact le_of_submodule_ideal_lem (le_of_mvpoly_ideal_lem_10 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have h_step_44582 : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [sum_eq_lem_846 x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl h_step_44582)

private lemma le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma le_of_place_lem_22 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma ideal_le_lem_26 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExpDef F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have h_step_26873 : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h_step_26873]
  have aux_sym_8036 : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => h_step_26873 (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (aux_sym_8036 P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (aux_sym_8036 P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := aux_lem_1296 F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P h_step_1237 h_step_27092 => ?_⟩
  · have hμ : 0 ≤ finrankExpDef F := by unfold finrankExpDef; positivity
    have h := le_of_place_lem_22 ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (le_of_place_lem_115 w _) hμ)
    simpa [house_pow] using h
  · have h_step_32314 : P ∈ S := (hmem P).2 ⟨h_step_1237.isPrime, (Ideal.span_singleton_le_iff_mem _).2 h_step_27092⟩
    have h1 : y - x ⟨P, h_step_32314⟩ ∈ P ^ 2 := hy P h_step_32314
    have aux_sym_5488 : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h_step_27092 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, h_step_32314⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 aux_sym_5488
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, h_step_32314⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, h_step_32314⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem aux_lem_19942 : numberFieldMvpolyDef_7 := by
  intro F _ _ δ hδ
  obtain ⟨θ, h_step_10994, hθ⟩ := ideal_le_lem_26 δ hδ
  refine ⟨θ, h_step_10994, fun r s i₁ v hs hsurj h_step_31635 i => ?_⟩
  have h_step_43175 := mvpoly_aeval_surjective_lem s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ aux_sym_7300 s := by
    intro i
    obtain ⟨P, hP⟩ := h_step_31635 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.aux_lem_572
      rw [coeff_aeval_eq_of_mvpoly_lem_12] at h
      simpa using h
    · ext j
      have h := hP.coeff_finsupp_eq_of_mvpoly_lem_2 j
      rw [mvpoly_coeff_eq_lem_41] at h
      rw [mvpoly_aeval_eq_lem_33, h, coeff_C_mul, mvpoly_coeff_eq_lem]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ aux_sym_7300 s :=
    le_of_mvpoly_ideal_lem s h_step_43175 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := aeval_eq_zero_of_mvpoly_lem_19 s h_step_43175 hz
  refine ⟨a, P, of_mvpoly_coeff_lem_12 ?_ fun j => ?_⟩
  · rw [coeff_aeval_eq_of_mvpoly_lem_12, hP0]
    simp
  · rw [mvpoly_coeff_eq_lem_41, coeff_sub, coeff_C_mul, mvpoly_coeff_eq_lem, mvpoly_coeff_eq_lem,
      ← mvpoly_aeval_eq_lem_33]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem aux_lem_27172 : numberFieldMvpolyDef_7 := aux_lem_19942

end aux_sym_5167.aux_sym_10058
