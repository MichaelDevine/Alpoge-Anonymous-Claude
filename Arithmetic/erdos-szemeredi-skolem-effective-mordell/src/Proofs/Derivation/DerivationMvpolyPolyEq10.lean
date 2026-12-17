module
public import Proofs.WittVector.WittMvpolyPoly2

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private lemma poly_aeval_eq_of_mvpoly_lem_16 {S : Set ι} {w : ι} (f : MvPolynomial ι ℤ)
    (hf : f ∈ supported ℤ (insert w S)) :
    ∃ p : Polynomial (supported ℤ S), Polynomial.aeval (X w) p = f := by
  rw [supported_eq_adjoin_X] at hf
  have hle : Algebra.adjoin ℤ (X '' insert w S) ≤
      ((Polynomial.aeval (R := supported ℤ S) (X w : MvPolynomial ι ℤ)).range.restrictScalars
        ℤ) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    rcases aux_sym_6589 with rfl | aux_sym_6589
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    · exact ⟨Polynomial.C ⟨X v, (X_mem_supported).2 aux_sym_6589⟩, by simp⟩
  exact hle hf

omit [DecidableEq ι] in
private lemma aeval_mem_lem_28 {S : Set ι} {w : ι} (p : Polynomial (supported ℤ S)) :
    Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ supported ℤ (insert w S) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ((X_mem_supported).2 (Set.mem_insert w S)) _)
  exact supported_mono (Set.subset_insert w S) (p.coeff i).2

omit [DecidableEq ι] in
private lemma mvpoly_aeval_lem_20 {S : Set ι} {w : ι} (hw : w ∉ S) (p : Polynomial (supported ℤ S)) :
    pderiv w (Polynomial.aeval (X w : MvPolynomial ι ℤ) p) =
      Polynomial.aeval (X w : MvPolynomial ι ℤ) (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    have ha : pderiv w (a : MvPolynomial ι ℤ) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      exact hw ((mem_supported.mp a.2) hmem)
    have hC : ∀ (b : supported ℤ S) (m : ℕ), Polynomial.aeval (X w : MvPolynomial ι ℤ)
        (Polynomial.C b * Polynomial.X ^ m) = (b : MvPolynomial ι ℤ) * X w ^ m := by
      intro b m
      rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow, hC, hC,
      Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, ha, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, mul_one]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma mvpoly_coeff_mem_of_poly_lem_2 {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) (N : ℕ)
    (aux_sym_2099 : ∀ q : Polynomial (supported ℤ S), Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
      q.natDegree < N → (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P)
    (p : Polynomial (supported ℤ S)) (hp : Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P)
    (hN : p.natDegree < N) (a : ℕ) : (p.coeff a : MvPolynomial ι ℤ) ∈ P := by
  suffices H : ∀ n, ∀ p : Polynomial (supported ℤ S), p.natDegree = n →
      Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ P → p.natDegree < N →
      ∀ a, (p.coeff a : MvPolynomial ι ℤ) ∈ P from H _ p rfl hp hN a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hpn hp hN a
  have hlc : (p.leadingCoeff : MvPolynomial ι ℤ) ∈ P := aux_sym_2099 p hp hN
  have hsplit := Polynomial.eraseLead_add_C_mul_X_pow p
  have h_step_12338 : Polynomial.aeval (X w : MvPolynomial ι ℤ)
      (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) ∈ P := by
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    exact P.mul_mem_right _ hlc
  have h_step_12352 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead ∈ P := by
    have h1 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) hsplit
    rw [map_add] at h1
    have h2 : Polynomial.aeval (X w : MvPolynomial ι ℤ) p.eraseLead =
        Polynomial.aeval (X w : MvPolynomial ι ℤ) p - Polynomial.aeval (X w : MvPolynomial ι ℤ)
          (Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree) := by
      rw [← h1]; ring
    rw [h2]
    exact P.sub_mem hp h_step_12338
  by_cases ha : a = p.natDegree
  · subst ha
    exact hlc
  · have hc : p.coeff a = p.eraseLead.coeff a := (Polynomial.eraseLead_coeff_of_ne a ha).symm
    rw [hc]
    rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p with hlt | h0
    · exact ih _ (hpn ▸ hlt) _ rfl h_step_12352 (lt_trans hlt hN) a
    · rw [h0, Polynomial.coeff_zero]
      simp

private lemma poly_lt_lem_19 {A : Type*} [CommRing A] (g p : Polynomial A)
    (hg : 0 < g.natDegree) : ∃ (n : ℕ) (q r : Polynomial A),
      Polynomial.C (g.leadingCoeff ^ n) * p = q * g + r ∧ r.natDegree < g.natDegree := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
  by_cases hlt : p.natDegree < g.natDegree
  · exact ⟨0, 0, p, by simp, hlt⟩
  push Not at hlt
  set k := p.natDegree - g.natDegree with hk
  set p' := Polynomial.C g.leadingCoeff * p -
    Polynomial.C p.leadingCoeff * Polynomial.X ^ k * g with hp'
  have hm : 0 < m := h ▸ lt_of_lt_of_le hg hlt
  have hle : p'.natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le_of_le (m := m) (n := m) ?_ ?_).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h.le
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_C_mul_X_pow_le p.leadingCoeff k
      omega
  have hcoeff : p'.coeff m = 0 := by
    rw [hp', Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', ← h]
    have hkp : k ≤ p.natDegree := by omega
    have : p.natDegree - k = g.natDegree := by omega
    simp only [hkp, ↓reduceIte, this, Polynomial.coeff_natDegree]
    ring
  have aux_sym_8921 : p'.natDegree < m := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : p'.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff]
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, Polynomial.natDegree_zero] at heq
    omega
  obtain ⟨n, q, r, hqr, hr⟩ := ih _ aux_sym_8921 p' rfl
  refine ⟨n + 1, q + Polynomial.C (g.leadingCoeff ^ n * p.leadingCoeff) * Polynomial.X ^ k, r,
    ?_, hr⟩
  rw [hp'] at hqr
  simp only [map_pow, map_mul] at hqr ⊢
  linear_combination hqr

private lemma aux_lem_10939 (V : AuxNs426 ι) (r : ι → ℕ)
    (hr : Set.InjOn r (V.dependent : Set ι))
    (h : ∀ i : V.dependent, ∀ v ∈ (V.eqn i).vars, v ∈ V.dependent → r v ≤ r i) :
    V.auxDef_11764 := by
  let : LinearOrder V.dependent := LinearOrder.lift' (fun x : V.dependent => r x.1)
    (fun a b hab => Subtype.ext (hr a.2 b.2 hab))
  let o : Fin V.dependent.card ≃o V.dependent :=
    monoEquivOfFin V.dependent (Fintype.card_coe V.dependent)
  refine ⟨o.toEquiv, fun i v aux_sym_6589 => ?_⟩
  by_cases h_step_50115 : v ∈ V.dependent
  · right
    refine ⟨o.symm ⟨v, h_step_50115⟩, ?_, by simp⟩
    rw [← o.le_iff_le, o.apply_symm_apply]
    exact h _ v aux_sym_6589 h_step_50115
  · exact Or.inl h_step_50115

private lemma mvpoly_matrix_eq_of_finset_lem (D : Finset ι) (G : ι → MvPolynomial ι ℤ) (r : ι → ℕ)
    (hr : Function.Injective r) (h : ∀ v ∈ D, G v ∈ supported ℤ {u | r u ≤ r v}) :
    (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det = ∏ i : D, pderiv (i : ι) (G i) := by
  let : LinearOrder D := LinearOrder.lift' (fun x : D => r x.1)
    (fun a b hab => Subtype.ext (hr hab))
  refine (Matrix.det_of_isLowerTriangular _ ?_).trans (by simp)
  intro i j hij
  have hij' : r i.1 < r j.1 := OrderDual.toDual_lt_toDual.1 hij
  simp only [Matrix.of_apply]
  apply pderiv_eq_zero_of_notMem_vars
  intro hj
  have := (mem_supported.1 (h i.1 i.2)) hj
  simp only [Set.mem_ofPred_eq] at this
  omega

variable [Fintype ι]

private def cardDef_89 (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Set ι := {v | (e v : ℕ) < k}

omit [DecidableEq ι] [Fintype ι] in
private lemma mvpoly_poly_mem_of_ideal_lem_5 {S : Set ι} {w : ι} (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (J : Ideal (MvPolynomial ι ℤ)) (p : Polynomial (supported ℤ S))
    (hc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ J) :
    ∃ h ∉ P, h * Polynomial.aeval (X w : MvPolynomial ι ℤ) p ∈ J := by
  classical
  choose hh h_step_150 h_step_20671 using hc
  refine ⟨∏ a ∈ p.support, hh a, ?_, ?_⟩
  · intro hmem
    obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact h_step_150 a ha
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum]
    refine J.sum_mem fun a ha => ?_
    rw [← Finset.prod_erase_mul _ _ ha]
    have : (algebraMap (supported ℤ S) (MvPolynomial ι ℤ)) (p.coeff a) =
        (p.coeff a : MvPolynomial ι ℤ) := rfl
    rw [this, mul_assoc, ← mul_assoc (hh a)]
    exact J.mul_mem_left _ (J.mul_mem_right _ (h_step_20671 a))

omit [DecidableEq ι] in
private lemma mvpoly_ideal_le_lem_11 (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) (e : ι ≃ Fin (Fintype.card ι)) :
    ∀ k ≤ Fintype.card ι, ∃ (D : Finset ι) (G : ι → MvPolynomial ι ℤ),
      (∀ v ∈ D, (e v : ℕ) < k) ∧
      (∀ v ∈ D, G v ∈ P ∧ G v ∈ supported ℤ {u | (e u : ℕ) ≤ e v} ∧ pderiv v (G v) ∉ P) ∧
      ∀ f ∈ P, f ∈ supported ℤ (cardDef_89 e k) → ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := by
  classical
  have aux_sym_3753 : (1 : MvPolynomial ι ℤ) ∉ P :=
    (Ideal.ne_top_iff_one P).1 (Ideal.IsPrime.ne_top inferInstance)
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
    intro f hf aux_sym_6822
    have h0 : cardDef_89 e 0 = ∅ := by ext v; simp [cardDef_89]
    rw [h0, supported_empty] at aux_sym_6822
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 aux_sym_6822
    have hc : c = 0 := hP c (by simpa using hf)
    exact ⟨1, aux_sym_3753, by simp [hc]⟩
  | succ k ih =>
    obtain ⟨D, G, hD, hG, h_step_23599⟩ := ih (by omega)
    set w : ι := e.symm ⟨k, by omega⟩ with hw
    have h_step_48818 : (e w : ℕ) = k := by simp [hw]
    have h_step_35346 : cardDef_89 e (k + 1) = insert w (cardDef_89 e k) := by
      ext v
      simp only [cardDef_89, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
        · exact Or.inr h
        · left
          apply e.injective
          ext
          simp [hw, h]
      · rintro (rfl | h) <;> omega
    have h_step_53232 : w ∉ cardDef_89 e k := by simp [cardDef_89, h_step_48818]
    have h_step_37703 : w ∉ D := fun h => by have := hD w h; omega
    have hcoe : ∀ a : supported ℤ (cardDef_89 e k),
        (algebraMap (supported ℤ (cardDef_89 e k)) (MvPolynomial ι ℤ)) a =
          (a : MvPolynomial ι ℤ) := fun a => rfl
    by_cases h_step_32633 : ∃ m, ∃ q : Polynomial (supported ℤ (cardDef_89 e k)),
        Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P ∧
          (q.leadingCoeff : MvPolynomial ι ℤ) ∉ P ∧ q.natDegree = m
    · obtain ⟨g, h_step_12339, h_step_54123, hgd⟩ := Nat.find_spec h_step_32633
      have aux_sym_2099 : ∀ q : Polynomial (supported ℤ (cardDef_89 e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P → q.natDegree < g.natDegree →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq h_step_8192
        by_contra hlc
        exact Nat.find_min h_step_32633 (hgd ▸ h_step_8192) ⟨q, hq, hlc, rfl⟩
      have hd : 0 < g.natDegree := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        apply h_step_54123
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C, hcoe] at h_step_12339
        simpa [Polynomial.leadingCoeff, h0] using h_step_12339
      refine ⟨insert w D, Function.update G w (Polynomial.aeval (X w : MvPolynomial ι ℤ) g),
        ?_, ?_, ?_⟩
      · intro v aux_sym_6589
        rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
        · omega
        · have := hD v aux_sym_6589; omega
      · intro v aux_sym_6589
        rcases Finset.mem_insert.1 aux_sym_6589 with rfl | aux_sym_6589
        · simp only [Function.update_self]
          refine ⟨h_step_12339, ?_, ?_⟩
          · refine supported_mono ?_ (aeval_mem_lem_28 g)
            intro u hu
            simp only [Set.mem_insert_iff, cardDef_89, Set.mem_ofPred_eq] at hu ⊢
            rcases hu with rfl | hu <;> omega
          · rw [mvpoly_aeval_lem_20 h_step_53232]
            intro aux_sym_2511
            have hlt : (Polynomial.derivative g).natDegree < g.natDegree :=
              Polynomial.natDegree_derivative_lt hd.ne'
            have aux_sym_8282 := mvpoly_coeff_mem_of_poly_lem_2 P g.natDegree aux_sym_2099 _ aux_sym_2511 hlt (g.natDegree - 1)
            rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd] at aux_sym_8282
            have hcast : (((g.natDegree - 1 : ℕ) : supported ℤ (cardDef_89 e k)) + 1 :
                supported ℤ (cardDef_89 e k)) =
                  ((g.natDegree : ℕ) : supported ℤ (cardDef_89 e k)) := by
              rw [← Nat.cast_add_one, Nat.sub_add_cancel hd]
            rw [hcast, Subalgebra.coe_mul] at aux_sym_8282
            rcases (inferInstance : P.IsPrime).mem_or_mem aux_sym_8282 with h1 | h1
            · exact h_step_54123 h1
            · have h2 : ((g.natDegree : ℤ) : MvPolynomial ι ℤ) ∈ P := by
                rw [Int.cast_natCast]; exact h1
              have := hP _ h2
              omega
        · have hvw : v ≠ w := fun h => h_step_37703 (h ▸ aux_sym_6589)
          simp only [Function.update_of_ne hvw]
          exact hG v aux_sym_6589
      · intro f hf aux_sym_6822
        rw [h_step_35346] at aux_sym_6822
        obtain ⟨p, rfl⟩ := poly_aeval_eq_of_mvpoly_lem_16 f aux_sym_6822
        obtain ⟨n, Q, r, aux_sym_2075, hr⟩ := poly_lt_lem_19 g p hd
        have aux_sym_398 := congrArg (Polynomial.aeval (X w : MvPolynomial ι ℤ)) aux_sym_2075
        simp only [map_mul, map_add, Polynomial.aeval_C, hcoe, SubmonoidClass.coe_pow] at aux_sym_398
        have h_step_29253 : Polynomial.aeval (X w : MvPolynomial ι ℤ) r ∈ P := by
          have : Polynomial.aeval (X w : MvPolynomial ι ℤ) r =
              (g.leadingCoeff : MvPolynomial ι ℤ) ^ n * Polynomial.aeval (X w) p -
                Polynomial.aeval (X w) Q * Polynomial.aeval (X w) g := by
            rw [aux_sym_398]; ring
          rw [this]
          exact P.sub_mem (P.mul_mem_left _ hf) (P.mul_mem_left _ h_step_12339)
        have hrc : ∀ a, ∃ h ∉ P, h * (r.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
          fun a => h_step_23599 _ (mvpoly_coeff_mem_of_poly_lem_2 P g.natDegree aux_sym_2099 r h_step_29253 hr a) (r.coeff a).2
        obtain ⟨h', h_step_6918, h_step_15871⟩ := mvpoly_poly_mem_of_ideal_lem_5 (w := w) P _ r hrc
        have hsub : Ideal.span (G '' D) ≤ Ideal.span (Function.update G w
            (Polynomial.aeval (X w : MvPolynomial ι ℤ) g) '' ↑(insert w D)) := by
          apply Ideal.span_mono
          rintro _ ⟨v, aux_sym_6589, rfl⟩
          have hvw : v ≠ w := fun h => h_step_37703 (h ▸ aux_sym_6589)
          exact ⟨v, by simp [aux_sym_6589], by simp [Function.update_of_ne hvw]⟩
        refine ⟨h' * (g.leadingCoeff : MvPolynomial ι ℤ) ^ n, ?_, ?_⟩
        · intro hm
          rcases (inferInstance : P.IsPrime).mem_or_mem hm with h1 | h1
          · exact h_step_6918 h1
          · exact h_step_54123 ((inferInstance : P.IsPrime).mem_of_pow_mem _ h1)
        · rw [mul_assoc, aux_sym_398, mul_add]
          refine Ideal.add_mem _ ?_ (hsub h_step_15871)
          refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ?_))
          exact ⟨w, by simp, by simp⟩
    · push Not at h_step_32633
      have aux_sym_2099 : ∀ q : Polynomial (supported ℤ (cardDef_89 e k)),
          Polynomial.aeval (X w : MvPolynomial ι ℤ) q ∈ P →
            (q.leadingCoeff : MvPolynomial ι ℤ) ∈ P := by
        intro q hq
        by_contra hlc
        exact h_step_32633 q.natDegree q hq hlc rfl
      refine ⟨D, G, fun v aux_sym_6589 => by have := hD v aux_sym_6589; omega, hG, ?_⟩
      intro f hf aux_sym_6822
      rw [h_step_35346] at aux_sym_6822
      obtain ⟨p, rfl⟩ := poly_aeval_eq_of_mvpoly_lem_16 f aux_sym_6822
      have hpc : ∀ a, ∃ h ∉ P, h * (p.coeff a : MvPolynomial ι ℤ) ∈ Ideal.span (G '' D) :=
        fun a => h_step_23599 _ (mvpoly_coeff_mem_of_poly_lem_2 P (p.natDegree + 1)
          (fun q hq _ => aux_sym_2099 q hq) p hf (Nat.lt_succ_self _) a) (p.coeff a).2
      exact mvpoly_poly_mem_of_ideal_lem_5 P _ p hpc

omit [Fintype ι] in
private lemma ideal_mem_of_mvpoly_lem [Finite ι] (P : Ideal (MvPolynomial ι ℤ)) [P.IsPrime]
    (hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ P → c = 0) :
    ∃ V : AuxNs426 ι, V.auxDef_11764 ∧ (∀ i, V.eqn i ∈ P) ∧ V.Δ ∉ P ∧
      ∀ f ∈ P, V.Δ * f ∈ Ideal.span (Set.range V.eqn) := by
  classical
  have := Fintype.ofFinite ι
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨D, G, -, hG, hmul⟩ := mvpoly_ideal_le_lem_11 P hP e (Fintype.card ι) le_rfl
  have aux_sym_8976 : cardDef_89 e (Fintype.card ι) = Set.univ := by
    ext v
    simp [cardDef_89]
  have aux_sym_3246 : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ Ideal.span (G '' D) := fun f hf =>
    hmul f hf (by rw [aux_sym_8976, supported_univ]; trivial)
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian P : P.FG)
  have key : ∀ t : T, ∃ h ∉ P, h * t ∈ Ideal.span (G '' D) := fun t =>
    aux_sym_3246 t (hT ▸ Submodule.subset_span t.2)
  choose H hH h_step_32088 using key
  have hr : Function.Injective fun v : ι => ((e v : Fin _) : ℕ) :=
    fun a b hab => e.injective (Fin.ext hab)
  let V : AuxNs426 ι :=
    { dependent := D
      eqn := fun i => G i
      Δ := (Matrix.of fun i j : D => pderiv (j : ι) (G i)).det * ∏ t : T, H t
      matrix_fld_6 := dvd_mul_right _ _ }
  have hrange : Set.range V.eqn = G '' D := by
    ext y
    simp [V]
  refine ⟨V, ?_, fun i => (hG i i.2).1, ?_, ?_⟩
  · refine aux_lem_10939 V (fun v => ((e v : Fin _) : ℕ)) hr.injOn ?_
    intro i v aux_sym_6589 _
    exact (mem_supported.1 (hG i i.2).2.1) aux_sym_6589
  · change _ * _ ∉ P
    rw [mvpoly_matrix_eq_of_finset_lem D G _ hr fun v aux_sym_6589 => (hG v aux_sym_6589).2.1]
    intro hmem
    rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem inferInstance).1 hmem with h | h
    · obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact (hG i i.2).2.2 hi
    · obtain ⟨t, -, ht⟩ := Ideal.IsPrime.prod_mem_iff.1 h
      exact hH t ht
  · intro f hf
    rw [hrange]
    rw [← hT] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      have aux_sym_8200 : ∏ t : T, H t = (∏ t ∈ Finset.univ.erase ⟨x, hx⟩, H t) * H ⟨x, hx⟩ :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
      change _ * _ * x ∈ _
      rw [aux_sym_8200, mul_assoc, mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (h_step_32088 ⟨x, hx⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

omit [DecidableEq ι] [Fintype ι] in
private lemma ideal_aeval_eq_zero_of_mvpoly_lem {K : Type} [Field K] (x : ι → K)
    (I : Ideal (MvPolynomial ι ℤ)) (a : MvPolynomial ι ℤ) (hI : ∀ f ∈ I, aeval x f = 0)
    (ha : aeval x a = 0) : ∀ f ∈ I ⊔ Ideal.span {a}, aeval x f = 0 := by
  intro f hf
  have h : I ⊔ Ideal.span {a} ≤ RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
    sup_le (fun g hg => (RingHom.mem_ker).2 (hI g hg))
      ((Ideal.span_singleton_le_iff_mem _).2 ((RingHom.mem_ker).2 ha))
  exact (RingHom.mem_ker).1 (h hf)

omit [Fintype ι] in
private lemma ideal_list_ne_zero_of_mvpoly_lem [Finite ι] (I : Ideal (MvPolynomial ι ℤ)) :
    ∃ L : List (AuxNs426 ι), (∀ V ∈ L, V.auxDef_11764 ∧
      ∀ f ∈ I, V.Δ * f ∈ Ideal.span (Set.range V.eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ f ∈ I, aeval x f = 0) →
        ∃ V ∈ L, (∀ i, aeval x (V.eqn i) = 0) ∧ aeval x V.Δ ≠ 0 := by
  induction I using IsNoetherian.induction
  rename_i I ih
  by_cases htop : I = ⊤
  · refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
    exfalso
    have h1 := hx 1 (htop ▸ Submodule.mem_top)
    simp at h1
  by_cases hprime : Ideal.IsPrime I
  · by_cases hint : ∃ c : ℤ, c ≠ 0 ∧ (c : MvPolynomial ι ℤ) ∈ I
    · obtain ⟨c, hc, h_step_51065⟩ := hint
      refine ⟨[], by simp, fun K _ _ x hx => ?_⟩
      exfalso
      have h1 := hx _ h_step_51065
      simp [hc] at h1
    · have hP : ∀ c : ℤ, (c : MvPolynomial ι ℤ) ∈ I → c = 0 := fun c hc => by
        by_contra h
        exact hint ⟨c, h, hc⟩
      have := hprime
      obtain ⟨V, h_step_28709, h_step_46993, h_step_18818, h_step_17758⟩ := ideal_mem_of_mvpoly_lem I hP
      have hlt : I < I ⊔ Ideal.span {V.Δ} := lt_of_le_of_ne le_sup_left fun h =>
        h_step_18818 (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      obtain ⟨L, hL, hcov⟩ := ih _ hlt
      refine ⟨V :: L, fun W hW => ?_, fun K _ _ x hx => ?_⟩
      · rcases List.mem_cons.1 hW with rfl | hW
        · exact ⟨h_step_28709, h_step_17758⟩
        · exact ⟨(hL W hW).1, fun f hf => (hL W hW).2 f (Ideal.mem_sup_left hf)⟩
      · by_cases hΔ : aeval x V.Δ = 0
        · obtain ⟨W, hW, h⟩ := hcov K x (ideal_aeval_eq_zero_of_mvpoly_lem x I V.Δ hx hΔ)
          exact ⟨W, List.mem_cons_of_mem _ hW, h⟩
        · exact ⟨V, List.mem_cons_self, fun i => hx _ (h_step_46993 i), hΔ⟩
  · obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      rw [Ideal.isPrime_iff] at hprime
      push Not at hprime
      exact hprime htop
    have h_step_8603 : I < I ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_step_44712 : I < I ⊔ Ideal.span {b} := lt_of_le_of_ne le_sup_left fun h =>
      hb (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨AuxStruct291, h_step_20551, h_step_21572⟩ := ih _ h_step_8603
    obtain ⟨aux_sym_1288, h_step_47151, h_step_13514⟩ := ih _ h_step_44712
    refine ⟨AuxStruct291 ++ aux_sym_1288, fun W hW => ?_, fun K _ _ x hx => ?_⟩
    · rcases List.mem_append.1 hW with hW | hW
      · exact ⟨(h_step_20551 W hW).1, fun f hf => (h_step_20551 W hW).2 f (Ideal.mem_sup_left hf)⟩
      · exact ⟨(h_step_47151 W hW).1, fun f hf => (h_step_47151 W hW).2 f (Ideal.mem_sup_left hf)⟩
    · have h0 : aeval x a * aeval x b = 0 := by rw [← map_mul]; exact hx _ hab
      rcases mul_eq_zero.1 h0 with h | h
      · obtain ⟨W, hW, hW'⟩ := h_step_21572 K x (ideal_aeval_eq_zero_of_mvpoly_lem x I a hx h)
        exact ⟨W, List.mem_append_left _ hW, hW'⟩
      · obtain ⟨W, hW, hW'⟩ := h_step_13514 K x (ideal_aeval_eq_zero_of_mvpoly_lem x I b hx h)
        exact ⟨W, List.mem_append_right _ hW, hW'⟩

public theorem aux_lem_12939 : mvpolyIdealAevalDef_11 := by
  intro ι κ _ _ _ ρ
  obtain ⟨L, hL, hcov⟩ := ideal_list_ne_zero_of_mvpoly_lem (Ideal.span (Set.range ρ))
  have hmem : ∀ s : Fin L.length, L.get s ∈ L := fun s => List.get_mem L s
  refine ⟨L.length, fun s => L.get s, fun s => (hL _ (hmem s)).1,
    fun s j => (hL _ (hmem s)).2 _ (Ideal.subset_span ⟨j, rfl⟩), fun K _ _ x hx => ?_⟩
  have hI : ∀ f ∈ Ideal.span (Set.range ρ), aeval x f = 0 := by
    intro f hf
    have h : Ideal.span (Set.range ρ) ≤
        RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (RingHom.mem_ker).2 (hx j))
    exact (RingHom.mem_ker).1 (h hf)
  obtain ⟨V, hV, h⟩ := hcov K x hI
  obtain ⟨s, rfl⟩ := List.mem_iff_get.1 hV
  exact ⟨s, h⟩

end aux_sym_5167.aux_sym_6953
