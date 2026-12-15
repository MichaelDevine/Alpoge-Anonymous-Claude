import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

section ConvexMeasureNs280
variable {R : Type} [CommRing R] {r : ℕ}

private lemma polynomial_rings_exists_of_deg_lem_4 {μ : Fin r →₀ ℕ} (h : μ.degree < 2) :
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

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_944 {A B : MvPolynomial (Fin r) R} (h0 : A.coeff 0 = B.coeff 0)
    (h1 : ∀ j, A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1)) : MatrixLinearTaylorNs6 2 A B := by
  intro μ hμ
  rcases polynomial_rings_exists_of_deg_lem_4 hμ with rfl | ⟨j, rfl⟩
  · exact h0
  · exact h1 j

private lemma MatrixLinearTaylorNs6.coeff_eq_of_mvpoly_poly_lem_16 {A B : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 2 A B) :
    A.coeff 0 = B.coeff 0 :=
  h 0 (by simp)

private lemma MatrixLinearTaylorNs6.coeff_eq_of_mvpoly_poly_lem_14 {A B : MvPolynomial (Fin r) R} (h : MatrixLinearTaylorNs6 2 A B) (j : Fin r) :
    A.coeff (Finsupp.single j 1) = B.coeff (Finsupp.single j 1) :=
  h _ (by simp [Finsupp.degree_single])

private lemma mvpoly_poly_coeff_eq_lem_2 (i j : Fin r) :
    (X i : MvPolynomial (Fin r) R).coeff (Finsupp.single j 1) = (Pi.single i 1 : Fin r → R) j := by
  rw [coeff_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h, Finsupp.single_left_inj one_ne_zero, Ne.symm h]

end ConvexMeasureNs280

section Taylor
variable {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)

private lemma coeff_eq_of_mvpoly_poly_lem_154 (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyPolyMvpolyDef_258 s P).coeff 0 = aeval s P := by
  change constantCoeff (mvpolyPolyMvpolyDef_258 s P) = _
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_258]
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_258, map_add] at *; rw [hp, hq]
  | mul_X p i hp => simp only [mvpolyPolyMvpolyDef_258, map_mul, aeval_X] at *; rw [hp]; simp

private lemma deriv_eq_of_mvpoly_poly_lem_94 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    pderiv j (mvpolyPolyMvpolyDef_258 s P) = mvpolyPolyMvpolyDef_258 s (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_258]
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_258, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [mvpolyPolyMvpolyDef_258, map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul] at *
    rw [hp]
    rcases eq_or_ne j i with rfl | h
    · simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]

private lemma deriv_coeff_eq_of_mvpoly_poly_lem_12 (j : Fin r) (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyPolyMvpolyDef_258 s P).coeff (Finsupp.single j 1) = aeval s (pderiv j P) := by
  have h := coeff_pderiv (i := j) (mvpolyPolyMvpolyDef_258 s P) 0
  rw [deriv_eq_of_mvpoly_poly_lem_94, coeff_eq_of_mvpoly_poly_lem_154] at h
  simpa using h.symm

private lemma mvpoly_poly_surj_prop_lem (hs : Function.Surjective (value_2 s)) :
    Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F) := by
  intro x
  obtain ⟨c, rfl⟩ := hs x
  refine ⟨∑ J, C (c J) * ∏ i ∈ J, X i, ?_⟩
  simp [value_2, absProdMatrixDef]

private def deriv_sum_eq_lem_42 (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F := fun j => aeval s (pderiv j P)

private lemma deriv_eq_of_mvpoly_poly_lem_48 (P : MvPolynomial (Fin r) ℤ) (j : Fin r) :
    deriv_sum_eq_lem_42 s P j = aeval s (pderiv j P) := rfl

private lemma mvpoly_poly_eq_lem_304 (P Q : MvPolynomial (Fin r) ℤ) : deriv_sum_eq_lem_42 s (P + Q) = deriv_sum_eq_lem_42 s P + deriv_sum_eq_lem_42 s Q := by
  ext j; simp [deriv_sum_eq_lem_42]

private lemma mvpoly_poly_eq_lem_1310 (P Q : MvPolynomial (Fin r) ℤ) : deriv_sum_eq_lem_42 s (P - Q) = deriv_sum_eq_lem_42 s P - deriv_sum_eq_lem_42 s Q := by
  ext j; simp [deriv_sum_eq_lem_42]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1164 (P Q : MvPolynomial (Fin r) ℤ) :
    deriv_sum_eq_lem_42 s (P * Q) = aeval s P • deriv_sum_eq_lem_42 s Q + aeval s Q • deriv_sum_eq_lem_42 s P := by
  ext j; simp [deriv_sum_eq_lem_42, Derivation.leibniz]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_916 (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    deriv_sum_eq_lem_42 s (P ^ n) = ((n : 𝓞 F) * aeval s P ^ (n - 1)) • deriv_sum_eq_lem_42 s P := by
  ext j; simp [deriv_sum_eq_lem_42]; ring

private lemma deriv_abs_eq_lem_10 (i : Fin r) : deriv_sum_eq_lem_42 s (X i) = Pi.single i 1 := by
  classical
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [deriv_sum_eq_lem_42, pderiv_X]
  · simp [deriv_sum_eq_lem_42, pderiv_X, h, Ne.symm h]

private lemma submodule_eq_lem_318 (i : Fin r) (v : ℤ) : deriv_sum_eq_lem_42 s (X i - C v) = Pi.single i 1 := by
  rw [mvpoly_poly_eq_lem_1310, ← deriv_abs_eq_lem_10 s i]
  ext j; simp [deriv_sum_eq_lem_42]

private def IsMvpolyPolySubmoduleExistsPred18 : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) {g | ∃ P, aeval s P = 0 ∧ deriv_sum_eq_lem_42 s P = g}

private lemma polynomial_rings_exists_of_mvpoly_poly_lem_36
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F))
    {g : Fin r → 𝓞 F} (hg : g ∈ IsMvpolyPolySubmoduleExistsPred18 s) : ∃ P, aeval s P = 0 ∧ deriv_sum_eq_lem_42 s P = g := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by ext; simp [deriv_sum_eq_lem_42]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, by simp [hP, hQ], mvpoly_poly_eq_lem_304 s P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hs a
    exact ⟨Q * P, by simp [hP], by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1164, hP, zero_smul, add_zero]⟩

end Taylor

section Modules
variable {A : Type} [CommRing A]

private lemma submodule_sum_le_lem_10 {r : ℕ} (x : Fin r → A) : x = ∑ i, x i • Pi.single i 1 := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma polynomial_rings_le_of_submodule_lem_4 {r : ℕ} {L : Submodule A (Fin r → A)} (h : ∀ i, Pi.single i 1 ∈ L) :
    ⊤ ≤ L := by
  intro x _
  rw [submodule_sum_le_lem_10 x]
  exact L.sum_mem fun i _ => L.smul_mem _ (h i)

private lemma polynomial_rings_le_of_ideal_submodule_lem {M : Type} [AddCommGroup M] [Module A M] {K : Submodule A M}
    {I J : Ideal A} (hI : ⊤ ≤ K ⊔ I • ⊤) (matrix_eq_zero_lem_168 : ⊤ ≤ K ⊔ J • ⊤) : ⊤ ≤ K ⊔ (I * J) • ⊤ :=
  calc ⊤ ≤ K ⊔ I • ⊤ := hI
    _ ≤ K ⊔ I • (K ⊔ J • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl matrix_eq_zero_lem_168) _
    _ = K ⊔ (I • K ⊔ (I * J) • ⊤) := by rw [Submodule.smul_sup, Submodule.mul_smul]
    _ ≤ K ⊔ (I * J) • ⊤ :=
      sup_le le_sup_left (sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right)

end Modules

section Local
variable {F : Type} [Field F] [NumberField F]

private lemma ideal_le_lem_40 {P : Ideal (𝓞 F)} [h_step_hyp_1450 : P.IsMaximal] (hP : P ≠ ⊥) {θ : 𝓞 F}
    (h_mem_hyp_4152 : θ ∈ P) (h_step_hyp_16452 : θ ∉ P ^ 2) : P ≤ Ideal.span {θ} ⊔ P ^ 2 := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP h_step_hyp_1450.isPrime
  have hdvd : Ideal.span {θ} ⊔ P ^ 2 ∣ P ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
  obtain ⟨i, hi, h_eq_hyp_7968⟩ := (dvd_prime_pow hprime 2).1 hdvd
  rw [associated_iff_eq] at h_eq_hyp_7968
  have hmem : θ ∈ Ideal.span {θ} ⊔ P ^ 2 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self θ)
  interval_cases i
  · exfalso
    have hle : Ideal.span {θ} ⊔ P ^ 2 ≤ P :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 h_mem_hyp_4152) (Ideal.pow_le_self two_ne_zero)
    rw [h_eq_hyp_7968, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact h_step_hyp_1450.ne_top hle
  · rw [h_eq_hyp_7968, pow_one]
  · rw [h_eq_hyp_7968] at hmem
    exact absurd hmem h_step_hyp_16452

variable {r : ℕ} (s : Fin r → 𝓞 F)

private lemma polynomial_rings_le_of_mvpoly_poly_lem_68
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) {P : Ideal (𝓞 F)} [h_step_hyp_1450 : P.IsMaximal] (hP : P ≠ ⊥) (h_mem_hyp_4152 : θ ∈ P)
    (h_step_hyp_16452 : θ ∉ P ^ 2) :
    ⊤ ≤ ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ IsMvpolyPolySubmoduleExistsPred18 s) ⊔ P • ⊤ := by
  set K' := ((𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ IsMvpolyPolySubmoduleExistsPred18 s) ⊔ P • ⊤ with hK'
  have supp_deg_mem_lem : ∀ a ∈ P, ∀ g : Fin r → 𝓞 F, a • g ∈ K' := fun a ha g =>
    Submodule.mem_sup_right (Submodule.smul_mem_smul ha Submodule.mem_top)
  have inv : ∀ Q Q', aeval s Q = aeval s Q' → deriv_sum_eq_lem_42 s Q' ∈ K' → deriv_sum_eq_lem_42 s Q ∈ K' := by
    intro Q Q' h h'
    have hd : deriv_sum_eq_lem_42 s Q - deriv_sum_eq_lem_42 s Q' ∈ K' := by
      rw [← mvpoly_poly_eq_lem_1310]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨Q - Q', by simp [h], rfl⟩))
    simpa using K'.add_mem hd h'
  have hsq : ∀ y ∈ P ^ 2, ∀ Q, aeval s Q = y → deriv_sum_eq_lem_42 s Q ∈ K' := by
    intro y hy
    rw [pow_two] at hy
    refine Submodule.mul_induction_on (C := fun y => ∀ Q, aeval s Q = y → deriv_sum_eq_lem_42 s Q ∈ K') hy
      ?_ ?_
    · intro a ha b hb Q hQ
      obtain ⟨A, rfl⟩ := hs a
      obtain ⟨B, rfl⟩ := hs b
      refine inv Q (A * B) (by rw [hQ, map_mul]) ?_
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1164]
      exact K'.add_mem (supp_deg_mem_lem _ ha _) (supp_deg_mem_lem _ hb _)
    · intro x y hx hy Q hQ
      obtain ⟨A, rfl⟩ := hs x
      obtain ⟨B, rfl⟩ := hs y
      refine inv Q (A + B) (by rw [hQ, map_add]) ?_
      rw [mvpoly_poly_eq_lem_304]
      exact K'.add_mem (hx A rfl) (hy B rfl)
  have h_step_hyp_13444 : aeval s (X i₁ - C v) = θ := by simp [hθ]
  have hP1 : ∀ y ∈ P, ∀ Q, aeval s Q = y → deriv_sum_eq_lem_42 s Q ∈ K' := by
    intro y hy Q hQ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (ideal_le_lem_40 hP h_mem_hyp_4152 h_step_hyp_16452 hy)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨Z, rfl⟩ := hs z
    obtain ⟨B, rfl⟩ := hs b
    refine inv Q (Z * (X i₁ - C v) + B) (by rw [hQ, ← hab, map_add, map_mul, h_step_hyp_13444]) ?_
    rw [mvpoly_poly_eq_lem_304, polynomial_rings_eq_of_mvpoly_poly_lem_1164, submodule_eq_lem_318, h_step_hyp_13444]
    refine K'.add_mem (K'.add_mem ?_ (supp_deg_mem_lem _ h_mem_hyp_4152 _)) (hsq _ hb B rfl)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
  have hq : ((Fintype.card (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x : 𝓞 F, x - x ^ Fintype.card (𝓞 F ⧸ P) ∈ P := by
    intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have core_arithmetic_eq_lem_7230 : ∀ Q, deriv_sum_eq_lem_42 s Q ∈ K' := by
    intro Q
    have hsplit : deriv_sum_eq_lem_42 s Q =
        deriv_sum_eq_lem_42 s (Q - Q ^ Fintype.card (𝓞 F ⧸ P)) + deriv_sum_eq_lem_42 s (Q ^ Fintype.card (𝓞 F ⧸ P)) := by
      rw [mvpoly_poly_eq_lem_1310, sub_add_cancel]
    rw [hsplit, polynomial_rings_eq_of_mvpoly_poly_lem_916]
    exact K'.add_mem (hP1 _ (deriv_coeff_nat_deg_le_lem_6 (aeval s Q)) _ (by simp)) (supp_deg_mem_lem _ (P.mul_mem_right _ hq) _)
  exact polynomial_rings_le_of_submodule_lem_4 fun i => deriv_abs_eq_lem_10 s i ▸ core_arithmetic_eq_lem_7230 (X i)

private lemma polynomial_rings_le_of_mvpoly_poly_lem_12
    (hs : Function.Surjective (aeval s : MvPolynomial (Fin r) ℤ → 𝓞 F)) {i₁ : Fin r} {θ δ : 𝓞 F}
    {v : ℤ} (hθ : s i₁ = θ + v) (prop_fld_1244 : δ ≠ 0)
    (h_step_hyp_50992 : ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2)
    (hδ : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ IsMvpolyPolySubmoduleExistsPred18 s) :
    ⊤ ≤ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ IsMvpolyPolySubmoduleExistsPred18 s := by
  set K := (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ IsMvpolyPolySubmoduleExistsPred18 s with hK
  have key : ∀ I : Ideal (𝓞 F), Ideal.span {δ} ≤ I → ⊤ ≤ K ⊔ I • ⊤ := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exfalso
      have : δ ∈ (0 : Ideal (𝓞 F)) := h (Ideal.mem_span_singleton_self δ)
      exact prop_fld_1244 (by simpa using this)
    · intro x hx _
      rw [Ideal.isUnit_iff.1 hx, Submodule.top_smul]
      exact le_sup_right
    · intro a p _ hp ih h
      have hpb : p ≠ ⊥ := hp.ne_zero
      have : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hpb
      have h_mem_hyp_3054 : δ ∈ p := (h.trans Ideal.mul_le_left) (Ideal.mem_span_singleton_self δ)
      obtain ⟨h1, h2⟩ := h_step_hyp_50992 p inferInstance h_mem_hyp_3054
      exact polynomial_rings_le_of_ideal_submodule_lem (polynomial_rings_le_of_mvpoly_poly_lem_68 s hs hθ hpb h1 h2) (ih (h.trans Ideal.mul_le_right))
  have h_log_abs_hyp_18 : Ideal.span {δ} • (⊤ : Submodule (𝓞 F) (Fin r → 𝓞 F)) ≤ K := by
    refine Submodule.smul_le.2 fun c hc x _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    refine Submodule.mem_sup_right ?_
    rw [mul_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [submodule_sum_le_lem_10 x, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [smul_comm]; exact Submodule.smul_mem _ _ (hδ i)
  exact (key _ le_rfl).trans (sup_le le_rfl h_log_abs_hyp_18)

private lemma inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house _ _

private lemma polynomial_rings_le_of_inf_place_lem (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma ideal_mem_lem_98 (δ : 𝓞 F) (hδ : δ ≠ 0) :
    ∃ θ : 𝓞 F, house (θ : F) ≤ finrankExpDef_4 F * house (δ : F) ^ 2 ∧
      ∀ P : Ideal (𝓞 F), P.IsMaximal → δ ∈ P → θ ∈ P ∧ θ ∉ P ^ 2 := by
  classical
  have h_mem_hyp_2074 : Ideal.span {δ} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hδ
  set S := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).toFinset with hS
  have hmem : ∀ P : Ideal (𝓞 F), P ∈ S ↔ P.IsPrime ∧ Ideal.span {δ} ≤ P := fun P => by
    rw [hS, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff h_mem_hyp_2074]
  have coeff_ne_zero_of_val_lem : ∀ P ∈ S, P ≠ ⊥ := fun P hP h => h_mem_hyp_2074 (le_bot_iff.1 (h ▸ ((hmem P).1 hP).2))
  have hx : ∀ P : S, ∃ t, t ∈ (P : Ideal (𝓞 F)) ∧ t ∉ (P : Ideal (𝓞 F)) ^ 2 := by
    intro ⟨P, hP⟩
    have := ((hmem P).1 hP).1
    have hlt := Ideal.pow_succ_lt_pow (coeff_ne_zero_of_val_lem P hP) 1
    rw [pow_one] at hlt
    exact SetLike.exists_of_lt hlt
  choose x hxP hx2 using hx
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => 2)
    (fun P hP => Ideal.prime_of_isPrime (coeff_ne_zero_of_val_lem P hP) ((hmem P).1 hP).1) (fun _ _ _ _ h => h) x
  obtain ⟨c, hc⟩ := witt_subspace_ne_zero_lem_8 F y (δ ^ 2) (pow_ne_zero 2 hδ)
  refine ⟨y - c * δ ^ 2, ?_, fun P h_step_hyp_1450 h_le_hyp_7578 => ?_⟩
  · have hμ : 0 ≤ finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
    have h := polynomial_rings_le_of_inf_place_lem ((y          - c * δ ^ 2 : 𝓞 F) : F) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left (inf_place_le_lem_24 w _) hμ)
    simpa [house_pow] using h
  · have h_step_hyp_36616 : P ∈ S := (hmem P).2 ⟨h_step_hyp_1450.isPrime, (Ideal.span_singleton_le_iff_mem _).2 h_le_hyp_7578⟩
    have h1 : y - x ⟨P, h_step_hyp_36616⟩ ∈ P ^ 2 := hy P h_step_hyp_36616
    have has_deriv_eq_lem_62 : c * δ ^ 2 ∈ P ^ 2 := Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h_le_hyp_7578 2)
    have hdiff : (y - c * δ ^ 2) - x ⟨P, h_step_hyp_36616⟩ ∈ P ^ 2 := by
      have := Ideal.sub_mem _ h1 has_deriv_eq_lem_62
      convert this using 1
      ring
    constructor
    · have := P.add_mem (Ideal.pow_le_self two_ne_zero hdiff) (hxP ⟨P, h_step_hyp_36616⟩)
      simpa using this
    · intro hθ
      exact hx2 ⟨P, h_step_hyp_36616⟩ (by simpa using Ideal.sub_mem _ hθ hdiff)

end Local

theorem polynomial_rings_eq_lem_4424 : MvpolyPolySurjStruct := by
  intro F _ _ δ hδ
  obtain ⟨θ, h_log_height_hyp_22, hθ⟩ := ideal_mem_lem_98 δ hδ
  refine ⟨θ, h_log_height_hyp_22, fun r s i₁ v hs hsurj h_eq_hyp_5496 i => ?_⟩
  have h_surj_hyp_60 := mvpoly_poly_surj_prop_lem s hsurj
  have hN : ∀ i, δ • (Pi.single i 1 : Fin r → 𝓞 F) ∈ IsMvpolyPolySubmoduleExistsPred18 s := by
    intro i
    obtain ⟨P, hP⟩ := h_eq_hyp_5496 i
    refine Submodule.subset_span ⟨P, ?_, ?_⟩
    · have h := hP.coeff_eq_of_mvpoly_poly_lem_16
      rw [coeff_eq_of_mvpoly_poly_lem_154] at h
      simpa using h
    · ext j
      have h := hP.coeff_eq_of_mvpoly_poly_lem_14 j
      rw [deriv_coeff_eq_of_mvpoly_poly_lem_12] at h
      rw [deriv_eq_of_mvpoly_poly_lem_48, h, coeff_C_mul, mvpoly_poly_coeff_eq_lem_2]
      simp
  have hi : (Pi.single i 1 : Fin r → 𝓞 F) ∈ (𝓞 F) ∙ (Pi.single i₁ 1 : Fin r → 𝓞 F) ⊔ IsMvpolyPolySubmoduleExistsPred18 s :=
    polynomial_rings_le_of_mvpoly_poly_lem_12 s h_surj_hyp_60 hs hδ hθ hN Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hi
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨P, hP0, rfl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_36 s h_surj_hyp_60 hz
  refine ⟨a, P, polynomial_rings_prop_of_mvpoly_poly_lem_944 ?_ fun j => ?_⟩
  · rw [coeff_eq_of_mvpoly_poly_lem_154, hP0]
    simp
  · rw [deriv_coeff_eq_of_mvpoly_poly_lem_12, coeff_sub, coeff_C_mul, mvpoly_poly_coeff_eq_lem_2, mvpoly_poly_coeff_eq_lem_2,
      ← deriv_eq_of_mvpoly_poly_lem_48]
    have h := congrFun hyz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    linear_combination h

theorem polynomial_rings_eq_lem_6082 : MvpolyPolySurjStruct := polynomial_rings_eq_lem_4424

end Arithmetic2.AllDegreesForm
