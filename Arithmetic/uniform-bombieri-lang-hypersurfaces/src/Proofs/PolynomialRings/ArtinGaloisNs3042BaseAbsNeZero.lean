import Mathlib
import Proofs.PolynomialRings.ArtinGaloisNs3042MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs3042BaseMatrixLinearNs1976

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs
noncomputable section

section base
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

section build
variable {n M : ℕ} (q : Fin n ⊕ Fin M → Ω)

theorem abs_ne_zero_lem_78 {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') {a : O.ValueGroup} (h : a ≠ 0) : 0 < a := by
  first
    | exact zero_lt_iff.2 h
    | exact pos_iff_ne_zero.2 h
    | exact lt_of_le_of_ne zero_le' (Ne.symm h)

theorem polynomial_rings_lt_lem_120 {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') {a b c : O.ValueGroup} (hc : c ≠ 0)
    (h : a < b) : c * a < c * b := by
  first
    | exact mul_lt_mul_of_pos_left h (abs_ne_zero_lem_78 O hc)
    | exact (h_step_hyp_39284 (abs_ne_zero_lem_78 O hc)).2 h
    | exact h_step_hyp_39616 h c

theorem polynomial_rings_lt_lem_198 {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') {a b : O.ValueGroup} {m : ℕ} (h : a < b)
    (hm : m ≠ 0) : a ^ m < b ^ m := by
  first
    | exact pow_lt_pow_left₀ h zero_le' hm
    | exact pow_lt_pow_left h zero_le' hm

theorem val_exists_lem_182 {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') : (⊥ : O.ValueGroup) = 0 :=
  le_antisymm bot_le zero_le'

theorem val_exists_lem_76 {σ : Type} [Fintype σ] {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') (w : σ → Ω')
    (h : valDef_34 O w ≠ 0) : ∃ i, O.valuation (w i) = valDef_34 O w := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exfalso
    apply h
    show Finset.univ.sup _ = _
    rw [Finset.univ_eq_empty, Finset.sup_empty, val_exists_lem_182]
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
      (fun a => O.valuation (w a))
    exact ⟨i, hi.symm⟩

theorem val_le_lem_286 {σ : Type} [Fintype σ] {Ω' : Type} [Field Ω'] (O : ValuationSubring Ω') (w : σ → Ω') (i : σ) :
    O.valuation (w i) ≤ valDef_34 O w :=
  Finset.le_sup (f := fun a => O.valuation (w a)) (Finset.mem_univ i)

theorem sum_mem_of_mvpoly_poly_lem_88 {σ ι : Type} (s : Finset ι) (A : ι → MvPolynomial σ k) (D : ι → ℕ)
    (hA : ∀ t ∈ s, (A t).IsHomogeneous (D t)) (e : ℕ) :
    homogeneousComponent e (∑ t ∈ s, A t) = ∑ t ∈ s, if e = D t then A t else 0 := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  exact homogeneousComponent_of_mem ((mem_homogeneousSubmodule (D t) (A t)).2 (hA t ht))

theorem polynomial_rings_le_of_mvpoly_poly_lem_98 {σ : Type} (A G : MvPolynomial σ k) {m : ℕ} (hG : G.IsHomogeneous m) (e : ℕ) :
    homogeneousComponent e (A * G) = if m ≤ e then homogeneousComponent (e - m) A * G else 0 := by
  have hsum : A * G = ∑ t ∈ Finset.range (A.totalDegree + 1), homogeneousComponent t A * G := by
    rw [← Finset.sum_mul, sum_homogeneousComponent]
  rw [hsum, sum_mem_of_mvpoly_poly_lem_88 _ _ (fun t => t + m)
    (fun t _ => (homogeneousComponent_isHomogeneous t A).mul hG) e]
  beta_reduce
  split_ifs with h_step_hyp_3144
  · by_cases hr : e - m < A.totalDegree + 1
    · rw [Finset.sum_eq_single (e - m)]
      · rw [if_pos (by omega)]
      · intro b _ hb
        rw [if_neg (by omega)]
      · intro h
        exact absurd (Finset.mem_range.2 hr) h
    · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (by omega)]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_626 {σ τ : Type} (f : σ → τ) (A : MvPolynomial σ k) (t : ℕ) :
    homogeneousComponent t (rename f A) = rename f (homogeneousComponent t A) := by
  have hsum : rename f A = ∑ s ∈ Finset.range (A.totalDegree + 1), rename f (homogeneousComponent s A) := by
    rw [← map_sum, sum_homogeneousComponent]
  rw [hsum, sum_mem_of_mvpoly_poly_lem_88 _ _ (fun s => s)
    (fun s _ => (homogeneousComponent_isHomogeneous s A).rename_isHomogeneous) t]
  beta_reduce
  by_cases hr : t < A.totalDegree + 1
  · rw [Finset.sum_eq_single t]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_range.2 hr) h
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

theorem sum_mem_of_mvpoly_poly_lem_84 {σ : Type} (G : MvPolynomial σ k) (N : ℕ) (hN : G.totalDegree ≤ N) :
    ∑ t ∈ Finset.range (N + 1), homogeneousComponent t G = G := by
  have hsub : Finset.range (G.totalDegree + 1) ⊆ Finset.range (N + 1) := fun x hx =>
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) (by omega))
  rw [← Finset.sum_subset hsub
    (fun t _ ht => homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at ht; omega)),
    sum_homogeneousComponent]

theorem mvpoly_poly_eq_zero_lem_168 {σ : Type} (t : ℕ) :
    homogeneousComponent t (1 : MvPolynomial σ k) = if t = 0 then 1 else 0 :=
  homogeneousComponent_of_mem ((mem_homogeneousSubmodule 0 _).2 (isHomogeneous_one σ k))

theorem polynomial_rings_mem_of_mvpoly_poly_lem_182 {σ : Type} {Ω' : Type} [Field Ω'] [Algebra k Ω'] (O : ValuationSubring Ω')
    (hO : Over k O) (u : σ → Ω') (hu : ∀ a, u a ∈ O) (P : MvPolynomial σ k) : aeval u P ∈ O := by
  induction P using MvPolynomial.induction_on
  · rename_i a
    rw [aeval_C]
    exact hO a
  · rename_i p r hp hr
    rw [map_add]
    exact add_mem hp hr
  · rename_i p a hp
    rw [map_mul, aeval_X]
    exact mul_mem hp (hu a)

theorem val_le_of_mvpoly_poly_lem_4 {σ : Type} [Fintype σ] {Ω' : Type} [Field Ω'] [Algebra k Ω'] (O : ValuationSubring Ω')
    (hO : Over k O) (w : σ → Ω') {P : MvPolynomial σ k} {t : ℕ} (hP : P.IsHomogeneous t) :
    O.valuation (aeval w P) ≤ valDef_34 O w ^ t := by
  by_cases hw : ∃ a, w a ≠ 0
  · obtain ⟨a1, polynomial_rings_lt_lem_106⟩ := hw
    have coeff_ne_zero_of_val_lem : valDef_34 O w ≠ 0 := by
      intro h0
      have := val_le_lem_286 O w a1
      rw [h0, le_zero_iff, Valuation.zero_iff] at this
      exact polynomial_rings_lt_lem_106 this
    obtain ⟨a0, ha0⟩ := val_exists_lem_76 O w coeff_ne_zero_of_val_lem
    have h0 : w a0 ≠ 0 := by
      intro h
      rw [h, map_zero] at ha0
      exact coeff_ne_zero_of_val_lem ha0.symm
    have hu : ∀ a, w a / w a0 ∈ O := fun a => by
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have hpos : 0 < O.valuation (w a0) := abs_ne_zero_lem_78 O ((Valuation.ne_zero_iff _).2 h0)
      rw [div_le_one₀ hpos, ha0]
      exact val_le_lem_286 O w a
    have mvpoly_poly_supp_mem_lem_114 : aeval w P = w a0 ^ t * aeval (fun a => w a / w a0) P := by
      have hwe : w = fun a => w a0 * (w a / w a0) := by
        funext a
        field_simp
      conv_lhs => rw [hwe]
      exact artin_galois_eq_of_mvpoly_poly_lem_222 hP (w a0) (fun a => w a / w a0)
    rw [mvpoly_poly_supp_mem_lem_114, Valuation.map_mul, map_pow, ← ha0]
    calc O.valuation (w a0) ^ t * O.valuation (aeval (fun a => w a / w a0) P)
        ≤ O.valuation (w a0) ^ t * 1 := by
          apply mul_le_mul' (le_refl _)
          rw [ValuationSubring.valuation_le_one_iff]
          exact polynomial_rings_mem_of_mvpoly_poly_lem_182 O hO _ hu P
      _ = O.valuation (w a0) ^ t := mul_one _
  · push_neg at hw
    have mvpoly_poly_supp_mem_lem_114 : aeval w P = 0 ^ t * aeval w P := by
      have hw0 : w = fun a => (0 : Ω') * w a := by
        funext a
        rw [hw a, mul_zero]
      conv_lhs => rw [hw0]
      exact artin_galois_eq_of_mvpoly_poly_lem_222 hP (0 : Ω') w
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      rw [pow_zero, ValuationSubring.valuation_le_one_iff]
      exact polynomial_rings_mem_of_mvpoly_poly_lem_182 O hO w (fun a => by rw [hw a]; exact O.zero_mem) P
    · rw [mvpoly_poly_supp_mem_lem_114, zero_pow (Nat.pos_iff_ne_zero.1 ht), zero_mul, map_zero]
      exact zero_le'

theorem prime_not_of_ideal_lem {K : Type} [Field K] (A : Subring K) (P : Ideal A) [P.IsPrime] (x : A) (hx : x ∈ P) :
    ¬ IsUnit (⟨(x : K), LocalSubring.le_ofPrime A P x.2⟩ : (LocalSubring.ofPrime A P).toSubring) := by
  intro hu
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  have h_step_hyp_22414 : (t : K) ∈ (LocalSubring.ofPrime A P).toSubring := t.2
  simp only [LocalSubring.ofPrime, LocalSubring.range] at h_step_hyp_22414
  obtain ⟨z, hz⟩ := h_step_hyp_22414
  obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
  have key : (a : K) = ((u : A) : K) * (t : K) := (IsLocalization.lift_mk'_spec _ _ _ _).1 hz
  have ht' : (x : K) * (t : K) = 1 := congrArg Subtype.val ht
  have hxa : x * a = (u : A) := by
    apply Subtype.ext
    show (x : K) * (a : K) = ((u : A) : K)
    rw [key, ← mul_assoc, mul_comm (x : K), mul_assoc, ht', mul_one]
  have hu' : (u : A) ∈ P := hxa ▸ P.mul_mem_right a hx
  exact u.2 hu'

theorem ideal_mem_lem_150 {K : Type} [Field K] (A : Subring K) {ι : Type} (s : ι → A)
    (h : ∀ B : ValuationSubring K, (∀ x ∈ A, x ∈ B) → ∃ l, ((s l : A) : K) ≠ 0 ∧ ((s l : A) : K)⁻¹ ∈ B) :
    (1 : A) ∈ Ideal.span (Set.range s) := by
  by_contra coeff_ne_zero_of_val_lem
  have matrix_eq_zero_lem_168 : Ideal.span (Set.range s) ≠ ⊤ := fun h1 => coeff_ne_zero_of_val_lem (h1 ▸ Submodule.mem_top)
  obtain ⟨CombinatoricsGraphNs978, h_step_hyp_480, h_step_hyp_7114⟩ := Ideal.exists_le_maximal _ matrix_eq_zero_lem_168
  haveI := h_step_hyp_480.isPrime
  obtain ⟨B, h_log_hyp_276⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime A CombinatoricsGraphNs978)
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx => h_log_hyp_276.1 (LocalSubring.le_ofPrime A CombinatoricsGraphNs978 hx)
  obtain ⟨l, h_ne_zero_hyp_608, h_step_hyp_13732⟩ := h B hAB
  have hmem : s l ∈ CombinatoricsGraphNs978 := h_step_hyp_7114 (Ideal.subset_span ⟨l, rfl⟩)
  apply prime_not_of_ideal_lem A CombinatoricsGraphNs978 (s l) hmem
  haveI : IsLocalHom (Subring.inclusion h_log_hyp_276.1) := h_log_hyp_276.2
  apply isUnit_of_map_unit (Subring.inclusion h_log_hyp_276.1)
  exact isUnit_iff_exists_inv.2 ⟨⟨((s l : A) : K)⁻¹, h_step_hyp_13732⟩, Subtype.ext (mul_inv_cancel₀ h_ne_zero_hyp_608)⟩

theorem val_le_lem_306 (hint : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q)
    (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : Fin n ⊕ Fin M → Ω') (hz : IsMvpolyPolyIdealIffPred16 k q ≤ polyIdealPrimeDef k z)
    (O : ValuationSubring Ω') (hO : Over k O) (j : Fin M) :
    O.valuation (z (.inr j)) ≤ valDef_34 O (z ∘ Sum.inl) := by
  obtain ⟨χ, h_step_hyp_18768, hχ⟩ := mvpoly_poly_mem_lem_12 q hint j
  have hQ := artin_galois_eq_lem_4844 q _ hχ χ.natDegree
  have coreArithmeticDef_2274 : homogeneousComponent χ.natDegree (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k]
        MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j))) =
      ∑ m ∈ Finset.range (χ.natDegree + 1),
        rename Sum.inl (homogeneousComponent (χ.natDegree - m) (χ.coeff m)) * X (Sum.inr j) ^ m := by
    rw [Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' : m ≤ χ.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have e1 : (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (χ.coeff m) =
        rename Sum.inl (χ.coeff m) := rfl
    rw [e1, polynomial_rings_le_of_mvpoly_poly_lem_98 _ _ (isHomogeneous_X_pow _ m) _, if_pos hm', polynomial_rings_eq_of_mvpoly_poly_lem_626]
  rw [coreArithmeticDef_2274] at hQ
  have h0 : aeval z (∑ m ∈ Finset.range (χ.natDegree + 1),
      rename Sum.inl (homogeneousComponent (χ.natDegree - m) (χ.coeff m)) * X (Sum.inr j) ^ m :
        MvPolynomial (Fin n ⊕ Fin M) k) = 0 := RingHom.mem_ker.1 (hz hQ)
  have hc1 : homogeneousComponent 0 (1 : MvPolynomial (Fin n) k) = 1 := by
    rw [mvpoly_poly_eq_zero_lem_168, if_pos rfl]
  rw [Finset.sum_range_succ, map_add, Nat.sub_self, h_step_hyp_18768.coeff_natDegree, hc1, map_one, one_mul, map_pow,
    aeval_X] at h0
  by_contra hlt
  push_neg at hlt
  have h_diff_hyp : O.valuation (z (.inr j)) ≠ 0 := (lt_of_le_of_lt zero_le' hlt).ne'
  have h_eq_hyp_4868 : O.valuation (aeval z (∑ m ∈ Finset.range χ.natDegree,
      rename Sum.inl (homogeneousComponent (χ.natDegree - m) (χ.coeff m)) * X (Sum.inr j) ^ m :
        MvPolynomial (Fin n ⊕ Fin M) k)) < O.valuation (z (.inr j)) ^ χ.natDegree := by
    rw [map_sum]
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h_diff_hyp)
    intro m hm
    have h_step_hyp_34698 : m < χ.natDegree := Finset.mem_range.1 hm
    rw [map_mul, map_pow, aeval_X, aeval_rename, Valuation.map_mul, map_pow]
    have hb1 : O.valuation (aeval (z ∘ Sum.inl) (homogeneousComponent (χ.natDegree - m) (χ.coeff m))) ≤
        valDef_34 O (z ∘ Sum.inl) ^ (χ.natDegree - m) :=
      val_le_of_mvpoly_poly_lem_4 O hO _ (homogeneousComponent_isHomogeneous _ _)
    calc O.valuation (aeval (z ∘ Sum.inl) (homogeneousComponent (χ.natDegree - m) (χ.coeff m))) *
          O.valuation (z (.inr j)) ^ m
        ≤ valDef_34 O (z ∘ Sum.inl) ^ (χ.natDegree - m) * O.valuation (z (.inr j)) ^ m := mul_le_mul' hb1 (le_refl _)
      _ = O.valuation (z (.inr j)) ^ m * valDef_34 O (z ∘ Sum.inl) ^ (χ.natDegree - m) := mul_comm _ _
      _ < O.valuation (z (.inr j)) ^ m * O.valuation (z (.inr j)) ^ (χ.natDegree - m) :=
          polynomial_rings_lt_lem_120 O (pow_ne_zero _ h_diff_hyp) (polynomial_rings_lt_lem_198 O hlt (by omega))
      _ = O.valuation (z (.inr j)) ^ χ.natDegree := by
          rw [← pow_add, Nat.add_sub_cancel' h_step_hyp_34698.le]
  have heq := eq_neg_of_add_eq_zero_left h0
  rw [heq, Valuation.map_neg, map_pow] at h_eq_hyp_4868
  exact lt_irrefl _ h_eq_hyp_4868

theorem polynomial_rings_eq_lem_6400 (hint : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q)
    (Ω' : Type) [Field Ω'] [Algebra k Ω'] (z : Fin n ⊕ Fin M → Ω') (hz : IsMvpolyPolyIdealIffPred16 k q ≤ polyIdealPrimeDef k z)
    (O : ValuationSubring Ω') (hO : Over k O) : valDef_34 O z = valDef_34 O (z ∘ Sum.inl) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    rcases a with i | j
    · exact val_le_lem_286 O (z ∘ Sum.inl) i
    · exact val_le_lem_306 q hint Ω' z hz O hO j
  · apply Finset.sup_le
    intro i _
    exact val_le_lem_286 O z (Sum.inl i)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_42 (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (hint : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q)
    (hbase : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (fun i => aeval q (F i)) = valDef_34 O q ^ d)
    (hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0)
    (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : Fin n ⊕ Fin M → Ω') (O : ValuationSubring Ω') (hO : Over k O)
    (hy : IsMvpolyPolyIdealIffPred16 k q ≤ polyIdealPrimeDef k y) (i : Fin n ⊕ Fin M) (hi : O.valuation (y i) = valDef_34 O y) (hY : 1 < valDef_34 O y) :
    valDef_34 O y ^ d ≤ valDef_34 O (fun l => aeval y (F (.inl l))) := by
  have h_ideal_mem_hyp_54 : q i ≠ 0 := by
    intro h0
    have hX : (X i : MvPolynomial (Fin n ⊕ Fin M) k) ∈ IsMvpolyPolyIdealIffPred16 k q :=
      Ideal.subset_span ⟨1, isHomogeneous_X k i, by rw [aeval_X]; exact h0⟩
    have hy0 : aeval y (X i : MvPolynomial (Fin n ⊕ Fin M) k) = 0 := RingHom.mem_ker.1 (hy hX)
    rw [aeval_X] at hy0
    rw [← hi, hy0, map_zero] at hY
    exact absurd hY (not_lt.2 zero_le')
  obtain ⟨r, hr⟩ : ∃ r : Fin n ⊕ Fin M → Ω, r = fun a => q a / q i := ⟨_, rfl⟩
  have hqr : ∀ a, q a = q i * r a := fun a => by
    rw [hr]
    field_simp
  have mvpoly_poly_supp_mem_lem_114 : ∀ {m : ℕ} {P : MvPolynomial (Fin n ⊕ Fin M) k}, P.IsHomogeneous m →
      aeval q P = q i ^ m * aeval r P := by
    intro m P hP
    have hq' : q = fun a => q i * r a := funext hqr
    conv_lhs => rw [hq']
    exact artin_galois_eq_of_mvpoly_poly_lem_222 hP (q i) r
  have h_step_hyp_9060 : ∀ P : MvPolynomial (Fin n ⊕ Fin M) k, aeval r P ∈ (Algebra.adjoin k (Set.range r)).toSubring :=
    fun P => by
      show aeval r P ∈ Algebra.adjoin k (Set.range r)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨P, rfl⟩
  have h_mem_hyp_926 : IsMvpolyPolyIdealIffPred16 k q ≤ polyIdealPrimeDef k (fun j => aeval q (F j)) := Ideal.span_le.2 (by
    rintro P ⟨m, h_step_hyp_1450, h0⟩
    exact RingHom.mem_ker.2 (hmaps m P h_step_hyp_1450 h0))
  have matrix_linear_le_lem_796 : (1 : (Algebra.adjoin k (Set.range r)).toSubring) ∈
      Ideal.span (Set.range fun l : Fin n => (⟨aeval r (F (.inl l)), h_step_hyp_9060 _⟩ :
        (Algebra.adjoin k (Set.range r)).toSubring)) := by
    apply ideal_mem_lem_150
    intro B hAB
    have h_step_hyp_1302 : Over k B := fun c => hAB _ (Subalgebra.algebraMap_mem _ c)
    have h_step_hyp_18696 : ∀ a, r a ∈ B := fun a => hAB _ (Algebra.subset_adjoin ⟨a, rfl⟩)
    have h_le_hyp_120 : ∀ a, B.valuation (q a) ≤ B.valuation (q i) := fun a => by
      rw [hqr a, Valuation.map_mul]
      calc B.valuation (q i) * B.valuation (r a) ≤ B.valuation (q i) * 1 := by
            apply mul_le_mul' (le_refl _)
            rw [ValuationSubring.valuation_le_one_iff]
            exact h_step_hyp_18696 a
        _ = B.valuation (q i) := mul_one _
    have h_step_hyp_8524 : valDef_34 B q = B.valuation (q i) :=
      le_antisymm (Finset.sup_le fun a _ => h_le_hyp_120 a) (val_le_lem_286 B q i)
    have hb := hbase B h_step_hyp_1302
    rw [polynomial_rings_eq_lem_6400 q hint Ω (fun j => aeval q (F j)) h_mem_hyp_926 B h_step_hyp_1302, h_step_hyp_8524] at hb
    have h_ne_zero_hyp_1956 : B.valuation (q i) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ideal_mem_hyp_54
    have h_step_hyp_11710 : valDef_34 B ((fun j => aeval q (F j)) ∘ Sum.inl) ≠ 0 := by
      rw [hb]
      exact pow_ne_zero _ h_ne_zero_hyp_1956
    obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ := val_exists_lem_76 B _ h_step_hyp_11710
    rw [hb] at h_ne_zero_hyp_608
    have h3 : B.valuation (aeval q (F (.inl convexMeasureDef_642))) =
        B.valuation (q i) ^ d * B.valuation (aeval r (F (.inl convexMeasureDef_642))) := by
      rw [mvpoly_poly_supp_mem_lem_114 (hF _), Valuation.map_mul, map_pow]
    have hv1 : B.valuation (aeval r (F (.inl convexMeasureDef_642))) = 1 := by
      have h2 : B.valuation (q i) ^ d * B.valuation (aeval r (F (.inl convexMeasureDef_642))) = B.valuation (q i) ^ d * 1 := by
        rw [← h3, mul_one]
        exact h_ne_zero_hyp_608
      exact mul_left_cancel₀ (pow_ne_zero _ h_ne_zero_hyp_1956) h2
    refine ⟨convexMeasureDef_642, ?_, ?_⟩
    · intro h
      have h' : aeval r (F (.inl convexMeasureDef_642)) = 0 := h
      rw [h', map_zero] at hv1
      exact zero_ne_one hv1
    · show (aeval r (F (.inl convexMeasureDef_642)))⁻¹ ∈ B
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hv1, inv_one]
  obtain ⟨b, hb⟩ := (Ideal.mem_span_range_iff_exists_fun).1 matrix_linear_le_lem_796
  have h_le_hyp_8214 : ∀ l, ∃ B : MvPolynomial (Fin n ⊕ Fin M) k, aeval r B = ((b l : _) : Ω) := fun l => by
    have h' : ((b l : _) : Ω) ∈ (aeval r : MvPolynomial (Fin n ⊕ Fin M) k →ₐ[k] Ω).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (b l).2
    obtain ⟨B, hB⟩ := h'
    exact ⟨B, hB⟩
  choose B hB using h_le_hyp_8214
  have hb' : ∑ l, aeval r (B l) * aeval r (F (.inl l)) = 1 := by
    have h1 := congrArg (fun x : (Algebra.adjoin k (Set.range r)).toSubring => (x : Ω)) hb
    simp only [hB]
    simpa using h1
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin n ⊕ Fin M) k, G = 1 - ∑ l, B l * F (.inl l) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1506 : aeval r G = 0 := by
    rw [hG, map_sub, map_one, map_sum]
    simp only [map_mul]
    rw [hb', sub_self]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = G.totalDegree + d := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : MvPolynomial (Fin n ⊕ Fin M) k,
      H = ∑ t ∈ Finset.range (E + 1), X i ^ (E - t) * homogeneousComponent t G := ⟨_, rfl⟩
  have h_step_hyp_46282 : H.IsHomogeneous E := by
    rw [hH]
    apply IsHomogeneous.sum
    intro t ht
    have ht' : t ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    have h1 := (isHomogeneous_X_pow i (E - t)).mul (homogeneousComponent_isHomogeneous t G)
    rwa [Nat.sub_add_cancel ht'] at h1
  have h_le_hyp_4384 : aeval q H = 0 := by
    rw [hH, map_sum]
    have h_abs_hyp_36 : ∀ t ∈ Finset.range (E + 1), aeval q (X i ^ (E - t) * homogeneousComponent t G) =
        q i ^ E * aeval r (homogeneousComponent t G) := by
      intro t ht
      have ht' : t ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      rw [map_mul, map_pow, aeval_X, mvpoly_poly_supp_mem_lem_114 (homogeneousComponent_isHomogeneous t G), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel ht']
    rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum, ← map_sum, sum_mem_of_mvpoly_poly_lem_84 G E (by omega), h_ne_zero_hyp_1506, mul_zero]
  have h_mem_hyp_2484 : H ∈ IsMvpolyPolyIdealIffPred16 k q := Ideal.subset_span ⟨E, h_step_hyp_46282, h_le_hyp_4384⟩
  have h_matrix_mem_hyp_2 : aeval y H = 0 := RingHom.mem_ker.1 (hy h_mem_hyp_2484)
  have matrix_linear_eq_lem_5150 : aeval y H = y i ^ E - ∑ t ∈ Finset.range (E + 1), ∑ l,
      y i ^ (E - t) * aeval y (homogeneousComponent t (B l * F (.inl l))) := by
    rw [hH, map_sum]
    have h_abs_hyp_36 : ∀ t ∈ Finset.range (E + 1), aeval y (X i ^ (E - t) * homogeneousComponent t G) =
        y i ^ (E - t) * aeval y (homogeneousComponent t (1 : MvPolynomial (Fin n ⊕ Fin M) k)) -
          ∑ l, y i ^ (E - t) * aeval y (homogeneousComponent t (B l * F (.inl l))) := by
      intro t _
      rw [hG, map_sub, map_sum, map_mul, map_pow, aeval_X, map_sub, map_sum, mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single 0]
    · rw [mvpoly_poly_eq_zero_lem_168, if_pos rfl, map_one, mul_one, Nat.sub_zero]
    · intro t _ ht
      rw [mvpoly_poly_eq_zero_lem_168, if_neg ht, map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos E)) h
  rw [matrix_linear_eq_lem_5150, sub_eq_zero] at h_matrix_mem_hyp_2
  by_contra hlt
  push_neg at hlt
  have h_mem_hyp_2608 : valDef_34 O y ≠ 0 := (lt_trans zero_lt_one hY).ne'
  have hyi : O.valuation (y i) ^ E = valDef_34 O y ^ E := by rw [hi]
  have h_eq_hyp_4868 : O.valuation (∑ t ∈ Finset.range (E + 1), ∑ l,
      y i ^ (E - t) * aeval y (homogeneousComponent t (B l * F (.inl l)))) < valDef_34 O y ^ E := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h_mem_hyp_2608)
    intro t ht
    have ht' : t ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h_mem_hyp_2608)
    intro l _
    rw [polynomial_rings_le_of_mvpoly_poly_lem_98 _ _ (hF _) t]
    split_ifs with hdt
    · simp only [map_mul, map_pow]
      rw [hi]
      have hb1 : O.valuation (aeval y (homogeneousComponent (t - d) (B l))) ≤ valDef_34 O y ^ (t - d) :=
        val_le_of_mvpoly_poly_lem_4 O hO y (homogeneousComponent_isHomogeneous _ _)
      have hb2 : O.valuation (aeval y (F (.inl l))) ≤ valDef_34 O (fun l => aeval y (F (.inl l))) :=
        val_le_lem_286 O (fun l => aeval y (F (.inl l))) l
      calc valDef_34 O y ^ (E - t) * (O.valuation (aeval y (homogeneousComponent (t - d) (B l))) *
            O.valuation (aeval y (F (.inl l))))
          ≤ valDef_34 O y ^ (E - t) * (valDef_34 O y ^ (t - d) * valDef_34 O (fun l => aeval y (F (.inl l)))) :=
            mul_le_mul' (le_refl _) (mul_le_mul' hb1 hb2)
        _ < valDef_34 O y ^ (E - t) * (valDef_34 O y ^ (t - d) * valDef_34 O y ^ d) :=
            polynomial_rings_lt_lem_120 O (pow_ne_zero _ h_mem_hyp_2608) (polynomial_rings_lt_lem_120 O (pow_ne_zero _ h_mem_hyp_2608) hlt)
        _ = valDef_34 O y ^ E := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
    · rw [map_zero, mul_zero, map_zero]
      exact abs_ne_zero_lem_78 O (pow_ne_zero _ h_mem_hyp_2608)
  rw [← h_matrix_mem_hyp_2, map_pow, hyi] at h_eq_hyp_4868
  exact lt_irrefl _ h_eq_hyp_4868

theorem polynomial_rings_prop_of_mvpoly_poly_lem_124 (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (hint : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q)
    (hbase : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (fun i => aeval q (F i)) = valDef_34 O q ^ d)
    (hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0)
    (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : Fin n ⊕ Fin M → Ω') (O : ValuationSubring Ω') (hO : Over k O)
    (hy : IsMvpolyPolyIdealIffPred16 k q ≤ polyIdealPrimeDef k y) :
    max 1 (valDef_34 O fun i => aeval y (F (.inl i))) = max 1 (valDef_34 O fun i => y (.inl i)) ^ d := by
  have h_eq_hyp_4784 : valDef_34 O y = valDef_34 O (fun i => y (.inl i)) := polynomial_rings_eq_lem_6400 q hint Ω' y hy O hO
  have mvpoly_poly_ideal_exists_lem_42 : valDef_34 O (fun i => aeval y (F (.inl i))) ≤ valDef_34 O (fun i => y (.inl i)) ^ d := by
    apply Finset.sup_le
    intro l _
    rw [← h_eq_hyp_4784]
    exact val_le_of_mvpoly_poly_lem_4 O hO y (hF _)
  by_cases hT : valDef_34 O (fun i => y (.inl i)) ≤ 1
  · rw [max_eq_left hT, one_pow]
    apply max_eq_left
    refine le_trans mvpoly_poly_ideal_exists_lem_42 ?_
    first
      | exact pow_le_one₀ zero_le' hT
      | exact pow_le_one' hT d
  · push_neg at hT
    have hY : 1 < valDef_34 O y := by rw [h_eq_hyp_4784]; exact hT
    obtain ⟨i, hi⟩ := val_exists_lem_76 O y (lt_trans zero_lt_one hY).ne'
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := polynomial_rings_prop_of_mvpoly_poly_lem_42 q F hF hint hbase hmaps Ω' y O hO hy i hi hY
    rw [h_eq_hyp_4784] at polynomial_rings_le_of_mvpoly_poly_lem_152
    have heq : valDef_34 O (fun i => aeval y (F (.inl i))) = valDef_34 O (fun i => y (.inl i)) ^ d := le_antisymm mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
    have h1 : 1 ≤ valDef_34 O (fun i => y (.inl i)) ^ d := by
      first
        | exact one_le_pow₀ hT.le
        | exact one_le_pow_of_one_le' hT.le d
    rw [heq, max_eq_right hT.le, max_eq_right h1]

def mvpolyPolyDef_1086 (d : ℕ) (hd : 2 ≤ d) (hn : 0 < n) (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (hF : ∀ i, (F i).IsHomogeneous d)
    (hind : ∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0)
    (hint : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (q ∘ Sum.inl) = valDef_34 O q)
    (hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ valDef_34 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s)
    (hbase : ∀ O : ValuationSubring Ω, Over k O → valDef_34 O (fun i => aeval q (F i)) = valDef_34 O q ^ d)
    (hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0) : WittSubspaceNs1120 k where
  n := n
  M := M
  d := d
  two_le := hd
  I := IsMvpolyPolyIdealIffPred16 k q
  prime := mvpoly_poly_prime_eq_lem_6 q
  normal := mvpoly_poly_prop_lem_380 q hnorm
  indep := artin_galois_eq_zero_of_mvpoly_poly_lem_82 q hind
  integral := mvpoly_poly_mem_lem_12 q hint
  F := F
  maps := artin_galois_mem_of_mvpoly_poly_lem_110 q F hF hmaps
  pole := polynomial_rings_prop_of_mvpoly_poly_lem_124 q F hF hint hbase hmaps
  pos := hn
  hom := artin_galois_eq_lem_4844 q
  artin_galois_eq_lem_1890 := hF

end build
end base


section h_step_hyp_61162
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

variable (k) in
def mvpolyPolyIdealDef_114 {σ τ : Type} (y : σ → Ω) (q : τ → Ω) : Ideal (MvPolynomial (σ ⊕ τ) k) :=
  RingHom.ker (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1)) :
    MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω)


theorem polynomial_rings_eq_lem_3672 {ι R : Type} [CommRing R] [Algebra k R] (w : ι → ℕ) (s : R) (x : ι → R)
    (d : ι →₀ ℕ) (a : k) :
    aeval (fun i => s ^ (w i) * x i) (monomial d a) = s ^ (Finsupp.weight w d) * aeval x (monomial d a) := by
  rw [aeval_monomial, aeval_monomial]
  beta_reduce
  have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun i e => (s ^ (w i) * x i) ^ e) =
      s ^ (Finsupp.weight w d) * d.prod fun i e => x i ^ e := by
    have h1 : (fun i e => (s ^ (w i) * x i) ^ e) = fun i e => (s ^ (w i)) ^ e * x i ^ e := by
      funext i e
      rw [mul_pow]
    rw [h1, Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [smul_eq_mul, ← pow_mul, Nat.mul_comm]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  ring

theorem sum_mem_lem_1538 {ι R : Type} [CommRing R] [Algebra k R] (w : ι → ℕ) (s : R) (x : ι → R)
    (D : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → k) (a : ℕ) (hD : ∀ d ∈ D, Finsupp.weight w d = a) :
    aeval (fun i => s ^ (w i) * x i) (∑ d ∈ D, monomial d (c d)) =
      s ^ a * aeval x (∑ d ∈ D, monomial d (c d)) := by
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [polynomial_rings_eq_lem_3672, hD d hd]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_896 {ι R : Type} [CommRing R] [Algebra k R] (w : ι → ℕ) {P : MvPolynomial ι k} {m : ℕ}
    (hP : IsWeightedHomogeneous w P m) (s : R) (x : ι → R) :
    aeval (fun i => s ^ (w i) * x i) P = s ^ m * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  exact sum_mem_lem_1538 w s x _ _ m (fun d hd => hP (mem_support_iff.1 hd))

theorem mvpoly_poly_eq_lem_358 {ι : Type} (z : ι → Ω) (R : MvPolynomial ι k) :
    aeval (fun i => (MvPolynomial.C (z i) : MvPolynomial (Fin 2) Ω)) R = MvPolynomial.C (aeval z R) := by
  induction R using MvPolynomial.induction_on
  · rename_i a
    simp [MvPolynomial.algebraMap_apply]
  · rename_i p r hp hr
    simp [hp, hr]
  · rename_i p i hp
    simp [hp]

theorem mvpoly_poly_eq_lem_2474 (a b : ℕ) (v : Ω) :
    (X 0 : MvPolynomial (Fin 2) Ω) ^ a * ((X 1) ^ b * MvPolynomial.C v) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) v := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_comm (monomial (Finsupp.single 1 b) (1 : Ω)),
    C_mul_monomial, monomial_mul, one_mul, mul_one]

theorem coeff_sum_mem_lem_96 (S : Finset (ℕ × ℕ)) (v : ℕ × ℕ → Ω) (p : ℕ × ℕ) :
    (∑ matrixLinearDef_184 ∈ S, monomial (Finsupp.single (0 : Fin 2) matrixLinearDef_184.1 + Finsupp.single 1 matrixLinearDef_184.2) (v matrixLinearDef_184)).coeff
      (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) =
        if p ∈ S then v p else 0 := by
  rw [coeff_sum]
  have hinj : ∀ matrixLinearDef_184 : ℕ × ℕ, (Finsupp.single (0 : Fin 2) matrixLinearDef_184.1 + Finsupp.single 1 matrixLinearDef_184.2 =
      Finsupp.single 0 p.1 + Finsupp.single 1 p.2) ↔ matrixLinearDef_184 = p := by
    intro matrixLinearDef_184
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at h0 h1
      exact Prod.ext h0 h1
    · rintro rfl
      rfl
  simp_rw [coeff_monomial, hinj]
  exact Finset.sum_ite_eq' S p v

theorem mvpoly_poly_sum_exists_lem_32 {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) k) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → MvPolynomial (σ ⊕ τ) k), ∑ matrixLinearDef_184 ∈ S, c matrixLinearDef_184 = P ∧
      ∀ matrixLinearDef_184, ∀ (R : Type) [CommRing R] [Algebra k R] (s t : R) (x : σ ⊕ τ → R),
        aeval (fun i => s ^ (Sum.elim (fun _ => 1) (fun _ => 0) i) *
          (t ^ (Sum.elim (fun _ => 0) (fun _ => 1) i) * x i)) (c matrixLinearDef_184) = s ^ matrixLinearDef_184.1 * (t ^ matrixLinearDef_184.2 * aeval x (c matrixLinearDef_184)) := by
  obtain ⟨g, hg⟩ : ∃ g : (σ ⊕ τ →₀ ℕ) → ℕ × ℕ, g = fun d =>
      (Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d, Finsupp.weight (Sum.elim (fun _ => 0) (fun _ => 1)) d) :=
    ⟨_, rfl⟩
  refine ⟨P.support.image g, fun matrixLinearDef_184 => ∑ d ∈ P.support.filter (fun d => g d = matrixLinearDef_184), monomial d (P.coeff d), ?_, ?_⟩
  · beta_reduce
    rw [Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem g hd)]
    exact P.as_sum.symm
  · intro matrixLinearDef_184 R _ _ s t x
    beta_reduce
    rw [sum_mem_lem_1538 _ s _ _ _ matrixLinearDef_184.1 ?_, sum_mem_lem_1538 _ t x _ _ matrixLinearDef_184.2 ?_]
    all_goals
      intro d hd
      rw [Finset.mem_filter, hg] at hd
      first
        | exact congrArg Prod.fst hd.2
        | exact congrArg Prod.snd hd.2


theorem mvpoly_poly_iff_lem_158 {σ τ : Type} (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    P ∈ mvpolyPolyIdealDef_114 k y q ↔ aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1) :
      σ ⊕ τ → MvPolynomial (Fin 2) Ω) P = 0 := RingHom.mem_ker

theorem prime_le_lem_22 {σ τ : Type} (y : σ → Ω) (q : τ → Ω) : (mvpolyPolyIdealDef_114 k y q).IsPrime :=
  RingHom.ker_isPrime _

theorem mvpoly_poly_le_lem_232 {σ τ : Type} (y : σ → Ω) (q : τ → Ω) : mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim y q) := by
  intro P hP
  rw [mvpolyPolyIdealDef_114, RingHom.mem_ker] at hP
  rw [polyIdealPrimeDef, RingHom.mem_ker]
  have key : ∀ P : MvPolynomial (σ ⊕ τ) k, MvPolynomial.eval (fun _ : Fin 2 => (1 : Ω))
      (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1)) P) =
        aeval (Sum.elim y q) P := by
    intro P
    induction P using MvPolynomial.induction_on
    · rename_i a
      simp [MvPolynomial.algebraMap_apply]
    · rename_i p r hp hr
      simp only [map_add, hp, hr]
    · rename_i p i hp
      rcases i with i | j <;> simp [hp]
  rw [← key, hP, map_zero]

theorem polynomial_rings_eq_lem_3034 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) {σ : Type} (y : σ → Ω) :
    (mvpolyPolyIdealDef_114 k y q).comap (rename Sum.inr) = T.I := by
  ext P
  rw [Ideal.mem_comap, mvpolyPolyIdealDef_114, RingHom.mem_ker, aeval_rename]
  have hf : (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1) ∘ Sum.inr :
      T.ι → MvPolynomial (Fin 2) Ω) = fun j => (X 1 : MvPolynomial (Fin 2) Ω) ^ ((1 : T.ι → ℕ) j) * MvPolynomial.C (q j) := by
    funext j
    simp [mul_comm]
  refine Iff.trans (Eq.to_iff (congrArg (fun z => z = 0) (congrArg (fun f => aeval f P) hf))) ?_
  have h_abs_hyp_36 : ∀ m, aeval (fun j => (X 1 : MvPolynomial (Fin 2) Ω) ^ ((1 : T.ι → ℕ) j) * MvPolynomial.C (q j))
      (homogeneousComponent m P) =
        monomial (Finsupp.single 0 0 + Finsupp.single 1 m) (aeval q (homogeneousComponent m P)) := by
    intro m
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_896 1 (homogeneousComponent_isHomogeneous m P), mvpoly_poly_eq_lem_358, ← mvpoly_poly_eq_lem_2474 0 m, pow_zero,
      one_mul]
  have hsum : aeval (fun j => (X 1 : MvPolynomial (Fin 2) Ω) ^ ((1 : T.ι → ℕ) j) * MvPolynomial.C (q j)) P =
      ∑ matrixLinearDef_184 ∈ (Finset.range (P.totalDegree + 1)).image (fun m => ((0 : ℕ), m)),
        monomial (Finsupp.single (0 : Fin 2) matrixLinearDef_184.1 + Finsupp.single 1 matrixLinearDef_184.2) (aeval q (homogeneousComponent matrixLinearDef_184.2 P)) := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
    exact Finset.sum_congr rfl (fun m _ => h_abs_hyp_36 m)
  constructor
  · intro h0
    have core_arithmetic_eq_lem_7230 : ∀ m ∈ Finset.range (P.totalDegree + 1), homogeneousComponent m P ∈ T.I := by
      intro m hm
      apply (hrel m _ (homogeneousComponent_isHomogeneous m P)).2
      have h1 := congrArg (fun R : MvPolynomial (Fin 2) Ω => R.coeff (Finsupp.single 0 ((0 : ℕ), m).1 +
        Finsupp.single 1 ((0 : ℕ), m).2)) h0
      rw [hsum] at h1
      beta_reduce at h1
      rw [coeff_sum_mem_lem_96, if_pos (Finset.mem_image_of_mem _ hm)] at h1
      simpa using h1
    rw [← sum_homogeneousComponent P]
    exact Ideal.sum_mem _ core_arithmetic_eq_lem_7230
  · intro hP
    rw [hsum]
    apply Finset.sum_eq_zero
    intro matrixLinearDef_184 hab
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hab
    rw [(hrel m _ (homogeneousComponent_isHomogeneous m P)).1 (T.hom P hP m), monomial_zero]

theorem polynomial_rings_eq_lem_6734 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : S.GeneralPosition y) {τ : Type} (q : τ → Ω) :
    (mvpolyPolyIdealDef_114 k y q).comap (rename Sum.inl) = S.I := by
  refine Eq.trans (Ideal.ext fun P => ?_) (polynomial_rings_eq_lem_3034 S (fun _ P _ => (SetLike.ext_iff.1 hy P).symm) q)
  rw [Ideal.mem_comap, Ideal.mem_comap, mvpoly_poly_iff_lem_158, mvpoly_poly_iff_lem_158, aeval_rename, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, ← map_eq_zero_iff ((rename (Equiv.swap (0 : Fin 2) 1) : _ →ₐ[Ω] _).restrictScalars k)
      (rename_injective _ (Equiv.injective _)), comp_aeval_apply]
  simp

theorem polynomial_rings_le_lem_1222 {σ τ : Type} (y : σ → Ω) (q : τ → Ω) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y' : σ → Ω')
    (q' : τ → Ω') (c c' : Ω') (h : mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim y' q')) :
    mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim (c • y') (c' • q')) := by
  intro P hP
  rw [mvpoly_poly_iff_lem_158] at hP
  rw [polyIdealPrimeDef, RingHom.mem_ker]
  obtain ⟨S, cc, h_exists_hyp_268, mvpoly_poly_supp_mem_lem_114⟩ := mvpoly_poly_sum_exists_lem_32 P
  have hf : (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1) :
      σ ⊕ τ → MvPolynomial (Fin 2) Ω) = fun i => (X 0 : MvPolynomial (Fin 2) Ω) ^ (Sum.elim (fun _ => 1) (fun _ => 0) i) *
        ((X 1) ^ (Sum.elim (fun _ => 0) (fun _ => 1) i) * MvPolynomial.C (Sum.elim y q i)) := by
    funext i
    rcases i with i | j <;> simp [mul_comm]
  have zmodDef_48 : ∀ matrixLinearDef_184, aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun j => MvPolynomial.C (q j) * X 1) :
      σ ⊕ τ → MvPolynomial (Fin 2) Ω) (cc matrixLinearDef_184) =
      monomial (Finsupp.single 0 matrixLinearDef_184.1 + Finsupp.single 1 matrixLinearDef_184.2) (aeval (Sum.elim y q) (cc matrixLinearDef_184)) := by
    intro matrixLinearDef_184
    rw [hf, mvpoly_poly_supp_mem_lem_114 matrixLinearDef_184 (MvPolynomial (Fin 2) Ω) (X 0) (X 1) (fun i => MvPolynomial.C (Sum.elim y q i)), mvpoly_poly_eq_lem_358,
      mvpoly_poly_eq_lem_2474]
  have h_step_hyp_22144 : ∀ matrixLinearDef_184 ∈ S, aeval (Sum.elim y q) (cc matrixLinearDef_184) = 0 := by
    intro matrixLinearDef_184 hab
    have h1 := congrArg (fun R : MvPolynomial (Fin 2) Ω => R.coeff (Finsupp.single 0 matrixLinearDef_184.1 + Finsupp.single 1 matrixLinearDef_184.2)) hP
    rw [← h_exists_hyp_268, map_sum] at h1
    simp only [zmodDef_48] at h1
    rw [coeff_sum_mem_lem_96, if_pos hab] at h1
    simpa using h1
  have hmem : ∀ matrixLinearDef_184 ∈ S, cc matrixLinearDef_184 ∈ mvpolyPolyIdealDef_114 k y q := by
    intro matrixLinearDef_184 hab
    rw [mvpoly_poly_iff_lem_158, zmodDef_48, h_step_hyp_22144 matrixLinearDef_184 hab, monomial_zero]
  have matrix_linear_exists_lem_288 : (Sum.elim (c • y') (c' • q') : σ ⊕ τ → Ω') = fun i => c ^ (Sum.elim (fun _ => 1) (fun _ => 0) i) *
      (c' ^ (Sum.elim (fun _ => 0) (fun _ => 1) i) * Sum.elim y' q' i) := by
    funext i
    rcases i with i | j <;> simp
  refine (congrArg (fun f => aeval f P) matrix_linear_exists_lem_288).trans ?_
  rw [← h_exists_hyp_268, map_sum]
  apply Finset.sum_eq_zero
  intro matrixLinearDef_184 hab
  rw [mvpoly_poly_supp_mem_lem_114 matrixLinearDef_184 Ω' c c' (Sum.elim y' q')]
  have h2 := h (hmem matrixLinearDef_184 hab)
  rw [polyIdealPrimeDef, RingHom.mem_ker] at h2
  rw [h2, mul_zero, mul_zero]

theorem polynomial_rings_ne_zero_lem_98 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) : q ≠ 0 := by
  intro h
  have hX : (X (Sum.inl ⟨0, T.pos⟩) : T.R) ∈ T.I := by
    apply (hrel 1 _ (isHomogeneous_X k _)).2
    rw [h, aeval_X]
    rfl
  have h0 := T.indep (X ⟨0, T.pos⟩) (by rw [rename_X]; exact hX)
  first
    | exact MvPolynomial.X_ne_zero _ h0
    | exact absurd h0 (by simp)


theorem mvpoly_poly_sum_exists_lem_38 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) (j : Fin T.M) :
    ∃ (e : ℕ) (c : ℕ → MvPolynomial (Fin T.n) k), (∀ m, (c m).IsHomogeneous (e - m)) ∧ c e = 1 ∧
      ∑ m ∈ Finset.range (e + 1), aeval (q ∘ Sum.inl) (c m) * q (Sum.inr j) ^ m = 0 := by
  obtain ⟨χ, h_step_hyp_18768, hχ⟩ := T.integral j
  refine ⟨χ.natDegree, fun m => homogeneousComponent (χ.natDegree - m) (χ.coeff m),
    fun m => homogeneousComponent_isHomogeneous _ _, ?_, ?_⟩
  · beta_reduce
    rw [Nat.sub_self, h_step_hyp_18768.coeff_natDegree, mvpoly_poly_eq_zero_lem_168, if_pos rfl]
  · have hQ := T.hom _ hχ χ.natDegree
    have coreArithmeticDef_2274 : homogeneousComponent χ.natDegree (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) =
        ∑ m ∈ Finset.range (χ.natDegree + 1),
          rename Sum.inl (homogeneousComponent (χ.natDegree - m) (χ.coeff m)) * (X (Sum.inr j) : T.R) ^ m := by
      rw [Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm' : m ≤ χ.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have e1 : (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] T.R).toRingHom (χ.coeff m) =
          rename Sum.inl (χ.coeff m) := rfl
      rw [e1, polynomial_rings_le_of_mvpoly_poly_lem_98 _ _ (isHomogeneous_X_pow _ m) _, if_pos hm', polynomial_rings_eq_of_mvpoly_poly_lem_626]
    rw [coreArithmeticDef_2274] at hQ
    have hhom : (∑ m ∈ Finset.range (χ.natDegree + 1),
        rename Sum.inl (homogeneousComponent (χ.natDegree - m) (χ.coeff m)) * (X (Sum.inr j) : T.R) ^ m).IsHomogeneous
          χ.natDegree := by
      apply IsHomogeneous.sum
      intro m hm
      have hm' : m ≤ χ.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have h1 := ((homogeneousComponent_isHomogeneous (χ.natDegree - m) (χ.coeff m)).rename_isHomogeneous
        (f := Sum.inl)).mul (isHomogeneous_X_pow (R := k) (Sum.inr j : Fin T.n ⊕ Fin T.M) m)
      rwa [Nat.sub_add_cancel hm'] at h1
    have h0 := (hrel _ _ hhom).1 hQ
    rw [← h0, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_mul, map_pow, aeval_X, aeval_rename]

theorem sum_eq_zero_of_mvpoly_poly_lem_18 (T : WittSubspaceNs1120 k) {q : T.ι → Ω} (i0 : Fin T.n) (matrix_linear_exists_lem_1318 : q (Sum.inl i0) ≠ 0) (j : Fin T.M) (e : ℕ)
    (c : ℕ → MvPolynomial (Fin T.n) k) (hc : ∀ m, (c m).IsHomogeneous (e - m))
    (h : ∑ m ∈ Finset.range (e + 1), aeval (q ∘ Sum.inl) (c m) * q (Sum.inr j) ^ m = 0) :
    ∑ m ∈ Finset.range (e + 1), aeval (fun i => q (Sum.inl i) / q (Sum.inl i0)) (c m) *
      (q (Sum.inr j) / q (Sum.inl i0)) ^ m = 0 := by
  have hw : (q ∘ Sum.inl) = fun i => q (Sum.inl i0) * (q (Sum.inl i) / q (Sum.inl i0)) := by
    funext i
    simp only [Function.comp_apply]
    field_simp
  have h_abs_hyp_36 : ∀ m ∈ Finset.range (e + 1), aeval (q ∘ Sum.inl) (c m) * q (Sum.inr j) ^ m =
      q (Sum.inl i0) ^ e * (aeval (fun i => q (Sum.inl i) / q (Sum.inl i0)) (c m) *
        (q (Sum.inr j) / q (Sum.inl i0)) ^ m) := by
    intro m hm
    have hm' : m ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [hw, artin_galois_eq_of_mvpoly_poly_lem_222 (hc m), div_pow]
    have hp : q (Sum.inl i0) ^ e = q (Sum.inl i0) ^ (e - m) * q (Sum.inl i0) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm']
    rw [hp]
    field_simp
  rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ matrix_linear_exists_lem_1318)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_392 {σ A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B)
    (v : σ → A) (P : MvPolynomial σ k) : φ (aeval v P) = aeval (fun i => φ (v i)) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_184 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) (i0 : Fin T.n)
    (matrix_linear_exists_lem_1318 : q (Sum.inl i0) ≠ 0) (p : MvPolynomial {i : Fin T.n // i ≠ i0} k)
    (hp : aeval (fun j : {i : Fin T.n // i ≠ i0} => q (Sum.inl j.1) / q (Sum.inl i0)) p = 0) : p = 0 := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = p.totalDegree := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : MvPolynomial (Fin T.n) k,
      H = ∑ m ∈ Finset.range (E + 1), X i0 ^ (E - m) * rename Subtype.val (homogeneousComponent m p) := ⟨_, rfl⟩
  have h_step_hyp_46282 : H.IsHomogeneous E := by
    rw [hH]
    apply IsHomogeneous.sum
    intro m hm
    have hm' : m ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have h1 := (isHomogeneous_X_pow i0 (E - m)).mul
      ((homogeneousComponent_isHomogeneous m p).rename_isHomogeneous (f := Subtype.val))
    rwa [Nat.sub_add_cancel hm'] at h1
  have hw : (fun j : {i : Fin T.n // i ≠ i0} => q (Sum.inl j.1)) =
      fun j => q (Sum.inl i0) * (q (Sum.inl j.1) / q (Sum.inl i0)) := by
    funext j
    field_simp
  have h_le_hyp_4384 : aeval (q ∘ Sum.inl) H = 0 := by
    rw [hH, map_sum]
    have h_abs_hyp_36 : ∀ m ∈ Finset.range (E + 1), aeval (q ∘ Sum.inl) (X i0 ^ (E - m) * rename Subtype.val
        (homogeneousComponent m p)) = q (Sum.inl i0) ^ E *
          aeval (fun j : {i : Fin T.n // i ≠ i0} => q (Sum.inl j.1) / q (Sum.inl i0)) (homogeneousComponent m p) := by
      intro m hm
      have hm' : m ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [map_mul, map_pow, aeval_X, Function.comp_apply, aeval_rename]
      have e1 : ((q ∘ Sum.inl) ∘ Subtype.val : {i : Fin T.n // i ≠ i0} → Ω) = fun j => q (Sum.inl j.1) := rfl
      rw [e1, hw, artin_galois_eq_of_mvpoly_poly_lem_222 (homogeneousComponent_isHomogeneous m p), ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hm']
    rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum, ← map_sum, sum_mem_of_mvpoly_poly_lem_84 p E (by omega), hp, mul_zero]
  have h_ne_zero_hyp_280 : H = 0 := by
    apply T.indep
    apply (hrel E _ h_step_hyp_46282.rename_isHomogeneous).2
    rw [aeval_rename]
    exact h_le_hyp_4384
  let ψ : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial {i : Fin T.n // i ≠ i0} k :=
    aeval (fun i => if h : i = i0 then 1 else X ⟨i, h⟩)
  have h_step_hyp_11716 : ∀ R : MvPolynomial {i : Fin T.n // i ≠ i0} k, ψ (rename Subtype.val R) = R := by
    intro R
    simp only [ψ]
    rw [aeval_rename]
    have e2 : ((fun i => if h : i = i0 then (1 : MvPolynomial {i : Fin T.n // i ≠ i0} k) else X ⟨i, h⟩) ∘
        Subtype.val) = X := by
      funext j
      simp only [Function.comp_apply, dif_neg j.2]
    rw [e2, aeval_X_left_apply]
  have h_step_hyp_4776 : ψ H = p := by
    rw [hH, map_sum]
    have h_abs_hyp_36 : ∀ m ∈ Finset.range (E + 1), ψ (X i0 ^ (E - m) * rename Subtype.val (homogeneousComponent m p)) =
        homogeneousComponent m p := by
      intro m _
      rw [map_mul, map_pow, h_step_hyp_11716]
      simp [ψ]
    rw [Finset.sum_congr rfl h_abs_hyp_36, sum_mem_of_mvpoly_poly_lem_84 p E (by omega)]
  rw [← h_step_hyp_4776, h_ne_zero_hyp_280, map_zero]

theorem polynomial_rings_prop_lem_1336 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) (i0 : Fin T.n)
    (matrix_linear_exists_lem_1318 : q (Sum.inl i0) ≠ 0) (A : IntermediateField k Ω) (hA : ∀ a b, q a / q b ∈ A)
    (S : Subalgebra k A) (hS : ∀ i (h : i ≠ i0), (⟨q (Sum.inl i) / q (Sum.inl i0), hA _ _⟩ : A) ∈ S) (c : T.ι) :
    IsAlgebraic S (⟨q c / q (Sum.inl i0), hA _ _⟩ : A) := by
  rcases c with i | j
  · by_cases h : i = i0
    · have e : (⟨q (Sum.inl i) / q (Sum.inl i0), hA _ _⟩ : A) = 1 := by
        apply Subtype.ext
        show q (Sum.inl i) / q (Sum.inl i0) = 1
        rw [h]
        exact div_self matrix_linear_exists_lem_1318
      rw [e]
      first
        | exact isAlgebraic_one
        | simpa using isAlgebraic_algebraMap (1 : S)
    · exact isAlgebraic_algebraMap (⟨_, hS i h⟩ : S)
  · obtain ⟨e, c, hc, hce, hsum⟩ := mvpoly_poly_sum_exists_lem_38 T hrel j
    have hd := sum_eq_zero_of_mvpoly_poly_lem_18 T i0 matrix_linear_exists_lem_1318 j e c hc hsum
    let h_step_hyp_39778 : Fin T.n → S := fun i => if h : i = i0 then 1 else ⟨_, hS i h⟩
    let φ : S →ₐ[k] Ω := A.val.comp S.val
    have hφw : (fun i => φ (h_step_hyp_39778 i)) = fun i => q (Sum.inl i) / q (Sum.inl i0) := by
      funext i
      by_cases h : i = i0
      · simp only [h_step_hyp_39778, φ, dif_pos h, map_one]
        rw [h]
        exact (div_self matrix_linear_exists_lem_1318).symm
      · simp only [h_step_hyp_39778, φ, dif_neg h]
        rfl
    refine ⟨∑ m ∈ Finset.range (e + 1), Polynomial.C (aeval h_step_hyp_39778 (c m)) * Polynomial.X ^ m, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun r : Polynomial S => r.coeff e) h0
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_self e)), hce, map_one] at h1
      exact one_ne_zero h1
    · apply Subtype.val_injective
      show A.val (Polynomial.aeval _ _) = A.val 0
      rw [map_zero, map_sum, map_sum]
      refine Eq.trans ?_ hd
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_mul, map_pow, Polynomial.aeval_C, map_mul, map_pow, Polynomial.aeval_X]
      have matrix_linear_eq_lem_9940 : A.val (algebraMap S A (aeval h_step_hyp_39778 (c m))) = φ (aeval h_step_hyp_39778 (c m)) := rfl
      rw [matrix_linear_eq_lem_9940, polynomial_rings_eq_of_mvpoly_poly_lem_392, hφw]
      all_goals rfl

theorem polynomial_rings_eq_lem_4010 (T : WittSubspaceNs1120 k) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) : mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem q) + 1 = T.n := by
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i0 : Fin T.n, i0 = ⟨0, T.pos⟩ := ⟨_, rfl⟩
  have matrix_linear_exists_lem_1318 : q (Sum.inl i0) ≠ 0 := by
    intro h
    have hX : (X (Sum.inl i0) : T.R) ∈ T.I := by
      apply (hrel 1 _ (isHomogeneous_X k _)).2
      rw [aeval_X]
      exact h
    have h0 := T.indep (X i0) (by rw [rename_X]; exact hX)
    first
      | exact MvPolynomial.X_ne_zero _ h0
      | exact absurd h0 (by simp)
  have hA : ∀ a b, q a / q b ∈ adjoin k (linear_recurrence_le_lem q) := fun a b => subset_adjoin k _ ⟨a, b, rfl⟩
  let x : {i : Fin T.n // i ≠ i0} → adjoin k (linear_recurrence_le_lem q) := fun j => ⟨q (Sum.inl j.1) / q (Sum.inl i0), hA _ _⟩
  have hind : AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply polynomial_rings_eq_zero_of_mvpoly_poly_lem_184 T hrel i0 matrix_linear_exists_lem_1318 p
    have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_392 (adjoin k (linear_recurrence_le_lem q)).val x p
    rw [hp, map_zero] at h2
    exact h2.symm
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (adjoin k (linear_recurrence_le_lem q)) := by
    have hS : ∀ i (h : i ≠ i0), (⟨q (Sum.inl i) / q (Sum.inl i0), hA _ _⟩ : adjoin k (linear_recurrence_le_lem q)) ∈
        Algebra.adjoin k (Set.range x) := fun i h => Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
    have hc := polynomial_rings_prop_lem_1336 T hrel i0 matrix_linear_exists_lem_1318 (adjoin k (linear_recurrence_le_lem q)) hA (Algebra.adjoin k (Set.range x)) hS
    let B : IntermediateField k Ω :=
      { carrier := {z | ∃ h : z ∈ adjoin k (linear_recurrence_le_lem q), IsAlgebraic (Algebra.adjoin k (Set.range x)) (⟨z, h⟩ : adjoin k (linear_recurrence_le_lem q))}
        mul_mem' := fun ⟨ha, hA'⟩ ⟨hb, hB'⟩ => ⟨mul_mem ha hb, hA'.mul hB'⟩
        one_mem' := ⟨one_mem _, by
          first
            | exact isAlgebraic_one
            | simpa using isAlgebraic_algebraMap (1 : Algebra.adjoin k (Set.range x))⟩
        add_mem' := fun ⟨ha, hA'⟩ ⟨hb, hB'⟩ => ⟨add_mem ha hb, hA'.add hB'⟩
        zero_mem' := ⟨zero_mem _, by
          first
            | exact isAlgebraic_zero
            | simpa using isAlgebraic_algebraMap (0 : Algebra.adjoin k (Set.range x))⟩
        algebraMap_mem' := fun c => ⟨IntermediateField.algebraMap_mem _ c, by
          show IsAlgebraic (Algebra.adjoin k (Set.range x)) (algebraMap k (adjoin k (linear_recurrence_le_lem q)) c)
          rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k (Set.range x)) (adjoin k (linear_recurrence_le_lem q))]
          exact isAlgebraic_algebraMap _⟩
        inv_mem' := fun z ⟨ha, hA'⟩ => ⟨inv_mem ha, hA'.inv⟩ }
    have hle : adjoin k (linear_recurrence_le_lem q) ≤ B := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨a, b, rfl⟩
      refine ⟨hA a b, ?_⟩
      have e : (⟨q a / q b, hA a b⟩ : adjoin k (linear_recurrence_le_lem q)) =
          ⟨q a / q (Sum.inl i0), hA _ _⟩ * (⟨q b / q (Sum.inl i0), hA _ _⟩)⁻¹ := by
        apply Subtype.ext
        show q a / q b = q a / q (Sum.inl i0) * (q b / q (Sum.inl i0))⁻¹
        by_cases hb : q b = 0
        · simp [hb]
        · field_simp
      rw [e]
      exact (hc a).mul (hc b).inv
    refine ⟨fun z => ?_⟩
    obtain ⟨h, hz⟩ := hle z.2
    exact hz
  have hbasis := (hind.isTranscendenceBasis_iff_isAlgebraic).2 halg
  have hcard := hbasis.cardinalMk_eq_trdeg
  show Algebra.trdeg k (adjoin k (linear_recurrence_le_lem q)) + 1 = T.n
  rw [← hcard, Cardinal.mk_fintype]
  have matrix_eq_zero_lem_168 : Fintype.card {i : Fin T.n // i ≠ i0} = T.n - 1 := by simp
  rw [matrix_eq_zero_lem_168]
  norm_cast
  exact Nat.sub_add_cancel T.pos

theorem polynomial_rings_eq_lem_2718 (E : Type) [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω] :
    Algebra.trdeg k E + Algebra.trdeg E Ω = Algebra.trdeg k Ω := trdeg_add_eq k E

theorem polynomial_rings_eq_lem_6772 (E : Type) [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω] [Algebra.IsAlgebraic E Ω] :
    Algebra.trdeg k Ω = Algebra.trdeg k E := by
  rw [← trdeg_add_eq k E (A := Ω), trdeg_eq_zero (R := E), add_zero]

theorem polynomial_rings_le_lem_1334 {s : Set Ω} (B : IntermediateField k Ω) (h : ∀ a ∈ s, IsAlgebraic B a) :
    mvpoly_poly_eq_lem_4 k s ≤ Algebra.trdeg k B := by
  have := isAlgebraic_adjoin (K := B) fun a ha => (h a ha).isIntegral
  have e := polynomial_rings_eq_lem_6772 (k := k) (Ω := adjoin B s) B
  exact (trdeg_le_of_injective (inclusion (adjoin_le_iff.2 (subset_adjoin B s) : adjoin k s ≤
    (adjoin B s).restrictScalars k)) (inclusion_injective _)).trans e.le

theorem polynomial_rings_le_lem_1054 (S T : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : S.GeneralPosition y) {q : T.ι → Ω}
    (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0))
    (halg : ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (linear_recurrence_le_lem y)) a) : T.n ≤ S.n := by
  have h := add_le_add (polynomial_rings_le_lem_1334 _ halg) (le_refl 1)
  rw [polynomial_rings_eq_lem_4010 T hrel] at h
  exact_mod_cast h.trans_eq (polynomial_rings_eq_lem_4010 S fun _ P _ => (SetLike.ext_iff.1 hy P).symm)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem polynomial_rings_eq_lem_6364 (s : Set Ω) : mvpoly_poly_eq_lem_4 k s = Algebra.trdeg k (Algebra.adjoin k s) := by
  rw [mvpoly_poly_eq_lem_4, ← trdeg_add_eq k (Algebra.adjoin k s), trdeg_eq_zero (R := Algebra.adjoin k s), add_zero]

theorem polynomial_rings_eq_lem_5184 {K σ τ : Type} [Field K] [Algebra Ω K] [Algebra k K] [IsScalarTower k Ω K] {y : σ → Ω} {q : τ → Ω}
    {i : σ} {j : τ} (hi : y i ≠ 0) (hj : q j ≠ 0) (halg : ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (linear_recurrence_le_lem y)) a) {t : Fin 2 → K}
    (ht : AlgebraicIndependent Ω fun l => algebraMap Ω K (![y i, q j] l) * t l) :
    mvpoly_poly_eq_lem_4 k (Set.range (Sum.elim (fun i => algebraMap Ω K (y i) * t 0) fun j => algebraMap Ω K (q j) * t 1)) =
      mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem y) + 2 := by
  have h1 := ht.restrictScalars (algebraMap (adjoin k (linear_recurrence_le_lem y)) Ω).injective
  have h2 := (polynomial_rings_eq_lem_6364 _).trans h1.aevalEquiv.trdeg_eq.symm
  have h3 := polynomial_rings_eq_lem_2718 (k := k) (Ω := adjoin (adjoin k (linear_recurrence_le_lem y)) (Set.range fun l =>
    algebraMap Ω K (![y i, q j] l) * t l)) (adjoin k (linear_recurrence_le_lem y))
  rw [MvPolynomial.trdeg_of_isDomain, mvpoly_poly_eq_lem_4] at h2
  rw [h2] at h3
  refine Eq.trans (le_antisymm (polynomial_rings_le_lem_1334 ((adjoin (adjoin k (linear_recurrence_le_lem y)) (Set.range fun l =>
    algebraMap Ω K (![y i, q j] l) * t l)).restrictScalars k) ?_) (trdeg_le_of_injective (inclusion ?_)
      (inclusion_injective _))) (h3.symm.trans (by simp [mvpoly_poly_eq_lem_4]))
  · have key : ∀ (a : Ω) l, ![y i, q j] l ≠ 0 → IsAlgebraic (adjoin k (linear_recurrence_le_lem y)) (a / ![y i, q j] l) →
        IsAlgebraic (adjoin (adjoin k (linear_recurrence_le_lem y)) (Set.range fun l => algebraMap Ω K (![y i, q j] l) * t l))
          (algebraMap Ω K a * t l) := fun a l h0 h => by
      rw [← div_mul_cancel₀ a h0, map_mul, mul_assoc]
      exact ((h.algebraMap (A := K)).tower_top _).mul (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨l, rfl⟩⟩ :
        adjoin (adjoin k (linear_recurrence_le_lem y)) (Set.range fun l => algebraMap Ω K (![y i, q j] l) * t l)))
    rintro _ ⟨a | a, rfl⟩
    exacts [key _ 0 hi (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨a, i, rfl⟩⟩ : adjoin k (linear_recurrence_le_lem y))),
      key _ 1 hj (halg _ ⟨a, j, rfl⟩)]
  · refine fun x hx => (Subfield.closure_le (t := (adjoin k _).toSubfield)).2 ?_ hx
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · refine (adjoin_le_iff (T := (adjoin k _).comap (IsScalarTower.toAlgHom k Ω K))).2 ?_ a.2
      rintro _ ⟨a, b, rfl⟩
      show algebraMap Ω K _ ∈ adjoin k _
      rw [map_div₀, ← mul_div_mul_right _ _ (right_ne_zero_of_mul (ht.ne_zero 0))]
      exact div_mem (subset_adjoin _ _ ⟨.inl a, rfl⟩) (subset_adjoin _ _ ⟨.inl b, rfl⟩)
    · fin_cases l
      exacts [subset_adjoin k _ ⟨.inl i, rfl⟩, subset_adjoin k _ ⟨.inr j, rfl⟩]

theorem mvpoly_poly_eq_lem_428 (S : WittSubspaceNs1120 k) {y : S.ι → Ω} (hy : S.GeneralPosition y) {τ : Type} [Fintype τ] (q : τ → Ω) (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (halg : ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (linear_recurrence_le_lem y)) a) :
    Algebra.trdeg k (MvPolynomial (S.ι ⊕ τ) k ⧸ mvpolyPolyIdealDef_114 k y q) = S.n + 1 := by
  have hr := fun (m : ℕ) (P : S.R) (_ : P.IsHomogeneous m) => (SetLike.ext_iff.1 hy P).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (polynomial_rings_ne_zero_lem_98 S hr)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 polynomial_rings_eq_lem_1442
  let f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin 2) Ω) (FractionRing (MvPolynomial (Fin 2) Ω))
  have f1 : Function.Injective f := IsFractionRing.injective _ _
  have f2 : ∀ a l, f (MvPolynomial.C a * X l) = algebraMap Ω _ a * f (X l) := fun a l => by
    rw [map_mul, algHom_C]
  have h1 : AlgebraicIndependent Ω fun l => (MvPolynomial.C (![y i, q j] l) * X l : MvPolynomial (Fin 2) Ω) :=
    Function.LeftInverse.injective (g := aeval fun l => MvPolynomial.C (![y i, q j] l)⁻¹ * X l) fun P => by
      rw [comp_aeval_apply]
      refine (congrArg (aeval · P) (_root_.funext fun l => ?_)).trans (aeval_X_left_apply P)
      rw [map_mul, algHom_C, aeval_X, algebraMap_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (by
        fin_cases l; exacts [hi, hj]), map_one, one_mul]
  have h2 := polynomial_rings_eq_lem_5184 hi hj halg (t := fun l => f (X l)) (by simpa only [Function.comp_def, f2] using h1.map' f1)
  rw [polynomial_rings_eq_lem_6364, Algebra.adjoin_range_eq_range_aeval, ← (Ideal.quotientKerEquivRange _).trdeg_eq] at h2
  rw [← polynomial_rings_eq_lem_4010 S hr, add_assoc, one_add_one_eq_two, ← h2]
  refine (Ideal.quotientEquivAlgOfEq k (Ideal.ext fun P => ?_)).trdeg_eq
  rw [mvpoly_poly_iff_lem_158, RingHom.mem_ker, ← map_eq_zero_iff (f.restrictScalars k) f1, comp_aeval_apply]
  refine Eq.congr_left (congrArg (aeval · P) (_root_.funext ?_))
  rintro (a | a) <;> exact f2 _ _

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1352 (Φ : IntermediateField k Ω) {σ : Type} (x : σ → Φ) (P : MvPolynomial σ k) :
    aeval (fun i => (x i : Ω)) P = ((aeval x P : Φ) : Ω) := comp_aeval_apply x Φ.val P ▸ rfl

theorem polynomial_rings_eq_lem_2696 {E : IntermediateField k Ω} {a : Ω} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)

theorem polynomial_rings_finite_lem {K : Type} [Field K] [Algebra k K] {E : IntermediateField k K} (h : E = ⊤) :
    FiniteDimensional E K := by
  subst h
  exact Module.Finite.of_surjective (Algebra.linearMap _ K) fun a => ⟨⟨a, mem_top⟩, rfl⟩

theorem polynomial_rings_eq_lem_4796 (Φ : IntermediateField k Ω) {σ : Type} (x : σ → Φ) (h : adjoin k (linear_recurrence_le_lem x) = ⊤) :
    mvpoly_poly_eq_lem_4 k (linear_recurrence_le_lem fun i => (x i : Ω)) = Algebra.trdeg k Φ := by
  have e : linear_recurrence_le_lem (fun i => (x i : Ω)) = Φ.val '' linear_recurrence_le_lem x := by
    ext a
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨_, ⟨i, j, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨i, j, by simp⟩
  rw [mvpoly_poly_eq_lem_4, e, ← adjoin_map, h, ← AlgHom.fieldRange_eq_map, fieldRange_val]

def polynomialRingsDef_162 (S T : WittSubspaceNs1120 k) (b : ℕ) (hb : 0 < b) (IsPolyCoeffNatDegLePred6 : T.d = S.d ^ b) (hle : T.n ≤ S.n) (y : S.ι → Ω) (q : T.ι → Ω)
    (hy : S.GeneralPosition y) (hrel : ∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) (polynomial_rings_eq_lem_1442 : q ≠ 0)
    (halg : ∀ a ∈ linear_recurrence_le_lem q, IsAlgebraic (adjoin k (linear_recurrence_le_lem y)) a)
    (core_arithmetic_exists_lem_630 : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y' : S.ι → Ω') (q' : T.ι → Ω'),
      polyIdealPrimeDef k (Sum.elim y' q') = mvpolyPolyIdealDef_114 k y q →
        polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20^[b] y') (T.matrix_linear_exists_lem_20 q')) = mvpolyPolyIdealDef_114 k y q ∧ linear_recurrence_le_lem q' ⊆ adjoin k (linear_recurrence_le_lem y' ∪ linear_recurrence_le_lem (T.matrix_linear_exists_lem_20 q')))
    (h_eq_hyp_158 : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω'] (y' : S.ι → Ω') (q' : T.ι → Ω'), S.ArtinGaloisNs2186 y' →
      mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim (S.matrix_linear_exists_lem_20^[b] y') q') → ∃ q'', mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim y' q'') ∧ T.matrix_linear_exists_lem_20 q'' = q')
    (h_step_hyp_26934 : ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y' : S.ι → Ω') (q' : T.ι → Ω'),
      mvpolyPolyIdealDef_114 k y q ≤ polyIdealPrimeDef k (Sum.elim y' q') → q' ≠ 0 → mvpoly_poly_eq_lem_4 (adjoin k (linear_recurrence_le_lem q')) (linear_recurrence_le_lem y') ≤ S.n - T.n) : Quot S where
  T := T
  b := b
  m := S.n - T.n
  b_pos := hb
  deg := IsPolyCoeffNatDegLePred6
  dim := Nat.add_sub_cancel' hle
  D := mvpolyPolyIdealDef_114 k y q
  prime := prime_le_lem_22 y q
  left := polynomial_rings_eq_lem_6734 S hy q
  right := polynomial_rings_eq_lem_3034 T hrel y
  scale := polynomial_rings_le_lem_1222 y q
  trdeg := mvpoly_poly_eq_lem_428 S hy q polynomial_rings_eq_lem_1442 halg
  step := core_arithmetic_exists_lem_630
  combinatorics_graph_eq_lem_462 := h_eq_hyp_158
  fibre := h_step_hyp_26934

end h_step_hyp_61162

end
end ArtinGaloisNs3042
