module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset Real

private lemma abs_sum_le_lem_136 {n : ℕ} (a b : Fin (n + 1) → ℤ) (Q : ℤ → (Fin n → ℤ) → Prop)
    [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma polynomial_rings_eq_lem_4922 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma abs_zmod_le_lem {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤ #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have core_arithmetic_eq_of_matrix_lem_356 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤ (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have artin_galois_eq_lem_4406 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤ (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast core_arithmetic_eq_of_matrix_lem_356
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by exact_mod_cast hmul
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ h_eq_hyp_7056]; exact hmul'
  linarith

private lemma nat_deg_abs_le_of_prime_zmod_lem {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have h_step_hyp_26934 : ∀ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (abs_zmod_le_lem hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum h_step_hyp_26934
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma zmod_ne_zero_of_coeff_lem_2 {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma mvpoly_poly_supp_le_lem_78 {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma abs_le_lem_680 {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  classical
  calc T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ))
      = ∏ _p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), T := (prod_const _).symm
    _ ≤ ∏ p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ (N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)), p : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma polynomial_rings_le_of_abs_lem {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ} (hη : 0 < η)
    (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := abs_le_lem_680 hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

theorem polynomial_rings_eq_lem_5126 : IsPolynomialRingsEqPred1026 := by
  classical
  intro IsConvexMeasureExistsPred82 n R G hR η hη
  obtain ⟨CoreArithmeticNs3844, h_step_hyp_23582, h_step_hyp_7000⟩ := IsConvexMeasureExistsPred82 n R hR
  obtain ⟨m₀, hm₀⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  obtain ⟨C', h_le_hyp_4982, h_step_hyp_9722, h_lt_hyp_996⟩ : ∃ C' : ℝ, CoreArithmeticNs3844 ≤ C' ∧ |((R.coeff m₀ : ℤ) : ℝ)| ≤ C' ∧ 0 < C' :=
    ⟨max CoreArithmeticNs3844 |((R.coeff m₀ : ℤ) : ℝ)|, le_max_left _ _, le_max_right _ _,
      lt_max_of_lt_right (abs_pos.2 (Int.cast_ne_zero.2 hm₀))⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ y, (g y).natDegree ≤ d :=
    ⟨_, fun y => by rw [hg]; exact natDegree_map_le⟩
  obtain ⟨M, D, h_step_hyp_43588⟩ : ∃ (M : ℝ) (D : ℕ), ∀ (y : Fin n → ℤ) (X : ℝ), 1 ≤ X →
      (∀ i, |(y i : ℝ)| ≤ X) → |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ M * X ^ D :=
    ⟨_, _, fun y X hX hy => mvpoly_poly_supp_le_lem_78 R y hX hy⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ N : ℤ, N ≠ 0 → ∀ X : ℝ, 1 ≤ X → M < X → |(N : ℝ)| ≤ M * X ^ D →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K :=
    ⟨_, fun N hN X hX hM h => polynomial_rings_le_of_abs_lem hN hη hX hM h⟩
  refine ⟨4 * d * C' + 1, fun z hz => ?_⟩
  have h_step_hyp_21172 : (0 : ℝ) < z := by exact_mod_cast hz
  refine ⟨max (M + 1) (max 1 ((z * (C' + 2 * K * d)) ^ (1 / η))), fun X hX a b hB => ?_⟩
  have h_step_hyp_34626 : M < X := by linarith [le_max_left (M + 1) (max 1 ((z * (C' + 2 * K * d)) ^ (1 / η)))]
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) ((le_max_right _ _).trans hX)
  have h_le_hyp_470 : z * (C' + 2 * K * d) ≤ X ^ η := by
    have h1 : (z * (C' + 2 * K * d)) ^ (1 / η) ≤ X :=
      le_trans (le_max_right _ _) ((le_max_right _ _).trans hX)
    have hT : (0 : ℝ) ≤ z * (C' + 2 * K * d) := by positivity
    calc z * (C' + 2 * K * d) = ((z * (C' + 2 * K * d)) ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul hT, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow (by positivity) h1 hη.le
  have hL : 0 < X ^ η := by positivity
  have h_step_hyp_57970 : ∀ i, X ^ η ≤ ((b i - a i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : a 0 ≤ b 0 := by
    have h0 : (0 : ℝ) < ((b 0 - a 0 : ℤ) : ℝ) := hL.trans_le (h_step_hyp_57970 0)
    have : (0 : ℤ) < b 0 - a 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, h_log_abs_hyp_20⟩ : ∃ L : ℝ, ((b 0 - a 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (a 0) (b 0)) : ℝ) = h := ⟨_, rfl⟩
  have h_step_hyp_63388 : L + 1 = h := by
    have e : ((#(Icc (a 0) (b 0)) : ℕ) : ℤ) = b 0 + 1 - a 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (a 0) (b 0)) : ℝ) = ((b 0 + 1 - a 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← h_log_abs_hyp_20]; push_cast; ring
  have h_step_hyp_27468 : X ^ η ≤ L := h_log_abs_hyp_20 ▸ h_step_hyp_57970 0
  have h_le_hyp_4022 : 0 ≤ L := hL.le.trans h_step_hyp_27468
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail a) (Fin.tail b) = s := ⟨_, rfl⟩
  have prod_prop_lem : (#(Icc a b) : ℝ) = h * #B' := by rw [polynomial_rings_eq_lem_4922, hh, hB']
  have h_step_hyp_26934 : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc a b | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := abs_sum_le_lem_136 a b Q
    rw [hB'] at h1
    calc (#{x ∈ Icc a b | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, h_eq_hyp_9128⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have h_step_hyp_45128 : ∀ p y, p.Prime →
      (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ) ≤ d * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg h_le_hyp_4022 hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (a 0) (b 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((h_eq_hyp_9128 _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((b 0 - a 0 : ℤ) : ℝ) / p + 1) := nat_deg_abs_le_of_prime_zmod_lem hp hgm hab
        _ ≤ d * (L / p + 1) := by
            rw [h_log_abs_hyp_20]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((h_eq_hyp_9128 _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨CoreArithmeticNs1462, h_step_hyp_38010⟩ : ∃ CoreArithmeticNs1462 : (Fin n → ℤ) → Finset ℕ, ∀ y,
      CoreArithmeticNs1462 y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨MatrixLinearNs900, h_le_hyp_8790⟩ : ∃ MatrixLinearNs900 : (Fin n → ℤ) → Prop, ∀ y, MatrixLinearNs900 y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨CoreArithmeticNs2106, h_lt_hyp_898⟩ : ∃ CoreArithmeticNs2106 : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, CoreArithmeticNs2106 p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨MatrixLinearNs1976, h_step_hyp_18422⟩ : ∃ MatrixLinearNs1976 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, MatrixLinearNs1976 t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ CoreArithmeticNs1462 y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨h_step_hyp_48642, h_le_hyp_2852⟩ : ∃ h_step_hyp_48642 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, h_step_hyp_48642 t y ↔ ∃ p ∈ P, CoreArithmeticNs2106 p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc a b | MatrixLinearNs900 (Fin.tail x)} ∪
    {x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} ∪ {x ∈ Icc a b | MatrixLinearNs1976 (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, h_norm_lt_hyp_2, h_eq_hyp_7056, ⟨j, hj⟩, h_dvd_hyp_36⟩ := hx
    have hG : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      zmod_ne_zero_of_coeff_lem_2 (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG] at h_dvd_hyp_36
    have h_eq_hyp_7654 := (h_eq_hyp_9128 p (x 0) (Fin.tail x)).2 ⟨hgm, h_dvd_hyp_36⟩
    by_cases h_step_hyp_14068 : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (h_le_hyp_8790 _).2 h_step_hyp_14068⟩)
    by_cases h_dvd_hyp_62 : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (h_le_hyp_2852 _ _).2 ⟨p, (hP p).2 ⟨hp, h_norm_lt_hyp_2, h_dvd_hyp_62⟩,
        (h_lt_hyp_898 _ _ _).2 ⟨h_eq_hyp_7056, h_eq_hyp_7654⟩⟩⟩)
    · refine Or.inr ⟨hxB, (h_step_hyp_18422 _ _).2 ⟨h_step_hyp_14068, p, ?_, h_eq_hyp_7654⟩⟩
      rw [h_step_hyp_38010, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 h_eq_hyp_7056, Int.natAbs_ne_zero.2 h_step_hyp_14068⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 h_dvd_hyp_62)⟩
  have hA : (#{x ∈ Icc a b | MatrixLinearNs900 (Fin.tail x)} : ℝ) ≤ C' * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | MatrixLinearNs900 y} : ℝ) ≤ if MatrixLinearNs900 y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | MatrixLinearNs900 y} : ℝ) ≤ C' * #B' / X ^ η := by
      have h4 := h_step_hyp_7000 (Fin.tail a) (Fin.tail b) (X ^ η) hL fun i => h_step_hyp_57970 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => h_le_hyp_8790 y]
      refine h4.trans ?_
      gcongr
    calc (#{x ∈ Icc a b | MatrixLinearNs900 (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if MatrixLinearNs900 y then h else 0 := h_step_hyp_26934 (fun _ y => MatrixLinearNs900 y) _ h2
      _ = #{y ∈ B' | MatrixLinearNs900 y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ C' * #B' / X ^ η * h := by gcongr; rw [← h_step_hyp_63388]; linarith
  have hSp : ∀ p ∈ P, (#{x ∈ Icc a b | CoreArithmeticNs2106 p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, _, h_dvd_hyp_62⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 h_dvd_hyp_62
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h_card_hyp_132 : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ C' * #B' / p := by
      by_cases h_step_hyp_29856 : R.map (Int.castRingHom (ZMod p)) = 0
      · have hc : (p : ℤ) ∣ R.coeff m₀ := by
          have := congrArg (fun q => q.coeff m₀) h_step_hyp_29856
          simp only [MvPolynomial.coeff_map, eq_intCast] at this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
        have hpc : (p : ℝ) ≤ |((R.coeff m₀ : ℤ) : ℝ)| := by
          have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₀) (Int.ofNat_dvd_left.1 hc)
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast h1
        calc (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ #B' := by
              exact_mod_cast card_filter_le _ _
          _ = p * #B' / p := by field_simp
          _ ≤ C' * #B' / p := by gcongr; exact hpc.trans h_step_hyp_9722
      · have h4 := h_step_hyp_23582 p (Fin.tail a) (Fin.tail b) hp h_step_hyp_29856 fun i => hpX.trans (h_step_hyp_57970 i.succ)
        rw [hB'] at h4
        refine h4.trans ?_
        gcongr
    have hy : ∀ y ∈ B', (#{t ∈ Icc (a 0) (b 0) | CoreArithmeticNs2106 p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then d * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (h_step_hyp_45128 p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((h_lt_hyp_898 _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((h_lt_hyp_898 _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans h_step_hyp_27468)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc a b | CoreArithmeticNs2106 p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then d * (L / p + 1) else 0 :=
          h_step_hyp_26934 (CoreArithmeticNs2106 p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (d * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ C' * #B' / p * (d * (2 * h / p)) := by
          refine mul_le_mul h_card_hyp_132 (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg h_le_hyp_4022 hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg h_lt_hyp_996.le (Nat.cast_nonneg _)) hp0.le
      _ = 2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [prod_prop_lem]; field_simp
  have hM : (#{x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} : ℝ) ≤ 4 * d * C' / z * #(Icc a b) := by
    have hsub : {x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc a b | CoreArithmeticNs2106 p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (h_le_hyp_2852 _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 2 / (z + 1) := sum_Ioo_inv_sq_le _ _
        _ ≤ 2 / z := by gcongr; linarith
    have hB0 : 0 ≤ 2 * d * C' * #(Icc a b) := by
      have := h_lt_hyp_996.le
      positivity
    calc (#{x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc a b | CoreArithmeticNs2106 p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * d * C' * #(Icc a b) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * d * C' * #(Icc a b) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * d * C' * #(Icc a b) * (2 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 4 * d * C' / z * #(Icc a b) := by ring
  have val_fld_6034 : (#{x ∈ Icc a b | MatrixLinearNs1976 (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (d * (2 * h / X ^ η)) := by
    have infPlaceFinPlaceDiscrDef : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
    have hnn : (0 : ℝ) ≤ d * (2 * h / X ^ η) := by positivity
    refine h_step_hyp_26934 MatrixLinearNs1976 _ fun y hy => ?_
    by_cases h_step_hyp_14068 : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((h_step_hyp_18422 _ _).1 ht).1 h_step_hyp_14068]
      simp only [card_empty, Nat.cast_zero]
      positivity
    have h_step_hyp_50516 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((a i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ b i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(CoreArithmeticNs1462 y) ≤ K := by
      rw [h_step_hyp_38010]; exact hK _ h_step_hyp_14068 X hX1 h_step_hyp_34626 (h_step_hyp_43588 y X hX1 h_step_hyp_50516)
    have hsub : {t ∈ Icc (a 0) (b 0) | MatrixLinearNs1976 t y} ⊆
        (CoreArithmeticNs1462 y).biUnion fun p => {t ∈ Icc (a 0) (b 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (h_step_hyp_18422 _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (a 0) (b 0) | MatrixLinearNs1976 t y} : ℝ)
        ≤ ∑ p ∈ CoreArithmeticNs1462 y, (#{t ∈ Icc (a 0) (b 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ CoreArithmeticNs1462 y, (d : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [h_step_hyp_38010, mem_filter] at hp
          refine (h_step_hyp_45128 p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left h_le_hyp_4022 hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(CoreArithmeticNs1462 y) * (d * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (d * (2 * h / X ^ η)) := by gcongr
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  calc (#({x ∈ Icc a b | MatrixLinearNs900 (Fin.tail x)} ∪ {x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc a b | MatrixLinearNs1976 (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc a b | MatrixLinearNs900 (Fin.tail x)} + #{x ∈ Icc a b | h_step_hyp_48642 (x 0) (Fin.tail x)} +
          #{x ∈ Icc a b | MatrixLinearNs1976 (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ C' * #B' / X ^ η * h + 4 * d * C' / z * #(Icc a b) +
          ∑ y ∈ B', (K : ℝ) * (d * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) val_fld_6034
    _ ≤ (4 * d * C' + 1) / z * #(Icc a b) := by
        rw [sum_const, nsmul_eq_mul, prod_prop_lem]
        have key : (C' + 2 * K * d) / X ^ η ≤ 1 / z := by
          rw [div_le_div_iff₀ hL h_step_hyp_21172]; linarith
        have e : C' * #B' / X ^ η * h + #B' * (K * (d * (2 * h / X ^ η))) =
            (C' + 2 * K * d) / X ^ η * (h * #B') := by
          field_simp
        have e2 : (4 * d * C' + 1) / z * (h * #B') =
            4 * d * C' / z * (h * #B') + 1 / z * (h * #B') := by ring
        have mvpoly_poly_tot_deg_le_lem_206 : (C' + 2 * K * d) / X ^ η * (h * #B') ≤ 1 / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (by positivity)
        linarith

end Corollaries
