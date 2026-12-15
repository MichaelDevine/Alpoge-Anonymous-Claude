import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodulePart2
import Proofs.CoreArithmetic.EffectiveFormTensorLiouvilleLe
import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2Part2
import Proofs.WittSubspace.FixedDegreeSpanWittCoeffLtPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

section h_step_hyp_34624
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private lemma witt_teichmuller_coeff_eq_lem_26 (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (x.shift 1) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · cases n with
    | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
    | succ n =>
      rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
        WittVector.shift_coeff, zero_add, Nat.add_comm]
  · intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma coeff_eq_zero_of_witt_lem {x y : WittVector p R} {n : ℕ}
    (hy : ∀ i < n, y.coeff i = 0) : ∀ i < n, (x * y).coeff i = 0 := by
  intro i hi
  rw [WittVector.eq_iterate_verschiebung hy, mul_comm, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

private lemma coeff_lt_of_witt_lem {x y : WittVector p R} {n : ℕ} (hy : ∀ i < n, y.coeff i = 0) :
    ∀ i < n, (x + y).coeff i = x.coeff i := by
  intro i hi
  have h0 : WittVector.truncate n y = 0 := by
    ext k
    rw [WittVector.coeff_truncate, hy k k.isLt, TruncatedWittVector.coeff_zero]
  have h : WittVector.truncate n (x + y) = WittVector.truncate n x := by
    rw [map_add, h0, add_zero]
  have := congrArg (fun z => TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n) z) h
  simpa only [WittVector.coeff_truncate] using this

variable [CharP R p]

private lemma witt_teichmuller_eq_lem_26 (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma witt_teichmuller_coeff_eq_lem_42 (n : ℕ) : ∀ (r : R) (x : WittVector p R),
    (WittVector.teichmuller p r * x).coeff n = r ^ p ^ n * x.coeff n := by
  induction n with
  | zero =>
    intro r x
    simp only [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    intro r x
    have h1 : WittVector.teichmuller p r * WittVector.teichmuller p (x.coeff 0) =
        WittVector.teichmuller p (r * x.coeff 0) := (map_mul (WittVector.teichmuller p) _ _).symm
    have h2 : WittVector.teichmuller p r * WittVector.verschiebung (x.shift 1) =
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, witt_teichmuller_eq_lem_26, mul_comm]
    have h3 : WittVector.teichmuller p r * x = WittVector.teichmuller p (r * x.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      conv_lhs => rw [witt_teichmuller_coeff_eq_lem_26 x]
      rw [mul_add, h1, h2]
    rw [h3, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      zero_add, WittVector.verschiebung_coeff_succ, ih, WittVector.shift_coeff, ← pow_mul,
      ← pow_succ', Nat.add_comm 1 n]
    intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)

private lemma coeff_eq_zero_of_witt_lem_10 {c : WittVector p R} (hc : c.coeff 0 = 0) :
    ∀ k i, i < k → (c ^ k).coeff i = 0 := by
  have hV : c = WittVector.verschiebung^[1] (c.shift 1) :=
    WittVector.eq_iterate_verschiebung (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hc)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : c ^ k = WittVector.verschiebung^[k] ((c ^ k).shift k) :=
      WittVector.eq_iterate_verschiebung ih
    have h : c ^ (k + 1) = WittVector.verschiebung^[k] ((c ^ k).shift k) *
        WittVector.verschiebung^[1] (c.shift 1) := by
      rw [← hk, ← hV, pow_succ]
    rw [h, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi

end h_step_hyp_34624

private lemma sum_mem_lem_1836 {R : Type} [CommRing R] (u u₁ t : R) (h : u * u₁ = 1) (n : ℕ) :
    u₁ = t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i + u₁ * (1 - u * t) ^ n := by
  have h1 := mul_neg_geom_sum (1 - u * t) n
  rw [sub_sub_cancel] at h1
  linear_combination (-u₁) * h1 + (t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i) * h

theorem coeff_abs_eq_zero_lem_4 : IsWittSubspaceEqPred678 := by
  intro val_fld_5846 hSub p _ m K S _ _ _ _ u u₁ h_step_hyp_24928 j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j = 0 := Subsingleton.elim _ _
    rw [h0]
    exact zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨hmono, matrix_linear_le_lem_796, hmul, hgen, -, -, -, -⟩ := val_fld_5846 p K (m + 1) Unit S (fun _ => u)
  set J := wittSubmoduleWittDef_2 p K (m + 1) (fun _ : Unit => u) with matrix_eq_zero_lem_168
  set ub := u.coeff 0 with combinatoricsGraphDef_132
  set b := u₁.coeff 0 with h_step_hyp_54758
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ub * b = 1 := by
    have := congrArg (fun z => WittVector.coeff z 0) h_step_hyp_24928
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] using this
  have hcomp : ∀ i ≤ m, u.coeff i ∈ J (((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m) := by
    intro i hi
    have h := hgen () i (by omega)
    have e : (1 : ℝ) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ (m + 1) = ((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      rw [one_mul, pow_succ, pow_succ, mul_div_mul_right _ _ h_eq_hyp_7056.ne', Nat.cast_pow]
    rw [e] at h
    exact h
  have hu0 : ub ∈ J ((1 : ℕ) / (p : ℝ) ^ m) := by simpa using hcomp 0 (Nat.zero_le _)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, ub ^ k ∈ J ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    induction k with
    | zero => simpa using matrix_linear_le_lem_796
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ m = (k : ℝ) / (p : ℝ) ^ m + (1 : ℕ) / (p : ℝ) ^ m := by
        push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih hu0
  let Φ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else (J ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
        (LinearMap.mulLeft K (ub ^ a.toNat))
  have h_step_hyp_23034 : ∀ (a : ℕ) (s : S), s ∈ Φ (a : ℤ) ↔ ub ^ a * s ∈ J ((a : ℝ) / (p : ℝ) ^ m) := by
    intro a s
    simp only [Φ, if_neg (by omega : ¬ ((a : ℤ) < 0)), Int.toNat_natCast, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  have h_step_hyp_5794 : ∀ a : ℤ, a < 0 → Φ a = ⊥ := by
    intro a ha
    simp only [Φ, if_pos ha]
  have h_mono_hyp_16 : Monotone Φ := by
    intro a c hac
    by_cases ha : a < 0
    · rw [h_step_hyp_5794 a ha]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (not_lt.mp ha) hac)
    have h_le_hyp_14182 : a' ≤ c' := by exact_mod_cast hac
    intro s hs
    rw [h_step_hyp_23034] at hs ⊢
    have e1 : ub ^ c' * s = ub ^ (c' - a') * (ub ^ a' * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_hyp_14182]
    have e2 : (c' : ℝ) / (p : ℝ) ^ m = ((c' - a' : ℕ) : ℝ) / (p : ℝ) ^ m + (a' : ℝ) /
        (p : ℝ) ^ m := by
      rw [Nat.cast_sub h_le_hyp_14182]; ring
    rw [e1, e2]
    exact hmul _ _ _ _ (deriv_coeff_nat_deg_le_lem_6 _) hs
  have h_mem_hyp_3214 : (1 : S) ∈ Φ 0 := by
    have h := (h_step_hyp_23034 0 1).2 (by simpa using matrix_linear_le_lem_796)
    exact h
  have h_le_hyp_11226 : ∀ a c, Φ a * Φ c ≤ Φ (a + c) := by
    intro a c
    by_cases ha : a < 0
    · rw [h_step_hyp_5794 a ha, Submodule.bot_mul]; exact bot_le
    by_cases hc : c < 0
    · rw [h_step_hyp_5794 c hc, Submodule.mul_bot]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
    rw [Submodule.mul_le]
    intro s hs t ht
    rw [h_step_hyp_23034] at hs ht
    rw [← Nat.cast_add, h_step_hyp_23034]
    have e1 : ub ^ (a' + c') * (s * t) = (ub ^ a' * s) * (ub ^ c' * t) := by ring
    have e2 : ((a' + c' : ℕ) : ℝ) / (p : ℝ) ^ m =
        (a' : ℝ) / (p : ℝ) ^ m + (c' : ℝ) / (p : ℝ) ^ m := by
      push_cast; ring
    rw [e1, e2]
    exact hmul _ _ _ _ hs ht
  have h_step_hyp_11622 : ∀ (k : ℕ) (s : S), s ∈ J ((k : ℝ) / (p : ℝ) ^ m) → b ^ k * s ∈ Φ (k : ℤ) := by
    intro k s hs
    rw [h_step_hyp_23034, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]
    exact hs
  obtain ⟨h_step_hyp_63192, h_step_hyp_60222, -⟩ := hSub p m K S Empty Φ (fun _ => 0) h_mono_hyp_16 h_mem_hyp_3214 h_le_hyp_11226
  let G : ℤ → WittVector p S → Prop := fun γ a =>
    ∀ j ≤ m, a.coeff j ∈ Φ (-((p : ℤ) ^ j * (γ - 2 * (j : ℤ))))
  have hw : ∀ I : CombinatoricsGraphNs4 (fun _ : Empty => m + 1), Finsupp.weight (fun _ => (0 : ℤ)) I = 0 := by
    intro I; simp [Finsupp.weight_apply]
  have hto : ∀ γ a, G γ a → ∀ j ≤ m, ∀ I : CombinatoricsGraphNs4 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ))) := by
    intro γ a ha j hj I
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_C]
    split_ifs
    · exact ha j hj
    · exact zero_mem _
  have h_step_hyp_16948 : ∀ γ (a : WittVector p S), (∀ j ≤ m, ∀ I : CombinatoricsGraphNs4 (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ)))) → G γ a := by
    intro γ a ha j hj
    have h := ha j hj 0
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_zero_C] at h
    exact h
  have h_step_hyp_25542 : ∀ γ a c, G γ a → G γ c → G γ (a + c) := by
    intro γ a c ha hc
    have h := (h_step_hyp_63192 γ _ _ (hto γ a ha) (hto γ c hc)).1
    rw [← map_add] at h
    exact h_step_hyp_16948 γ _ h
  have h_step_hyp_7766 : ∀ γ a, G γ a → G γ (-a) := by
    intro γ a ha
    have h := (h_step_hyp_63192 γ _ _ (hto γ a ha) (hto γ a ha)).2
    rw [← map_neg] at h
    exact h_step_hyp_16948 γ _ h
  have h_step_hyp_24816 : ∀ γ γ' a c, G γ a → G γ' c → G (γ + γ') (a * c) := by
    intro γ γ' a c ha hc
    have h := h_step_hyp_60222 γ γ' _ _ (hto γ a ha) (hto γ' c hc)
    rw [← map_mul] at h
    exact h_step_hyp_16948 (γ + γ') _ h
  have h_step_hyp_51990 : ∀ γ, G γ 0 := by
    intro γ j _
    rw [WittVector.zero_coeff]
    exact zero_mem _
  have h_step_hyp_11748 : G 0 1 := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.one_coeff_zero]
      simpa using h_mem_hyp_3214
    | succ j =>
      rw [WittVector.one_coeff_eq_of_pos p S (j + 1) j.succ_pos]
      exact zero_mem _
  have hT : G (-1) (WittVector.teichmuller p b) := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero]
      have h := h_step_hyp_11622 1 1 (by simpa using hmono
                                           (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (p : ℝ) ^ m) matrix_linear_le_lem_796)
      rw [pow_one, mul_one] at h
      have e : -((p : ℤ) ^ (0 : ℕ) * (-1 - 2 * ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) := by simp
      rw [e]
      exact h
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ j.succ_pos]
      exact zero_mem _
  have hA : G 0 (WittVector.teichmuller p b * u) := by
    intro j hj
    rw [witt_teichmuller_coeff_eq_lem_42]
    have h := h_step_hyp_11622 (p ^ j) (u.coeff j) (hcomp j hj)
    cases j with
    | zero =>
      have e : b ^ p ^ 0 * u.coeff 0 = 1 := by
        simp only [pow_zero, pow_one]
        rw [← combinatoricsGraphDef_132, mul_comm, hb]
      rw [e]
      simpa using h_mem_hyp_3214
    | succ j =>
      refine h_mono_hyp_16 ?_ h
      have h1 : (0 : ℤ) < (p : ℤ) ^ (j + 1) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      push_cast
      nlinarith
  have hc0 : (1 - WittVector.teichmuller p b * u).coeff 0 = 0 := by
    have h := congrArg (fun z => WittVector.coeff z 0)
      (sub_add_cancel (1 : WittVector p S) (WittVector.teichmuller p b * u))
    simp only [WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero] at h
    rw [← combinatoricsGraphDef_132, mul_comm b ub, hb] at h
    linear_combination h
  set c := 1 - WittVector.teichmuller p b * u with h_step_hyp_53444
  have h_cont_hyp_150 : G 0 c := by
    rw [h_step_hyp_53444, sub_eq_add_neg]
    exact h_step_hyp_25542 0 _ _ h_step_hyp_11748 (h_step_hyp_7766 0 _ hA)
  have h_step_hyp_8394 : ∀ i : ℕ, G 0 (c ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact h_step_hyp_11748
    | succ i ih =>
      rw [pow_succ]
      have h := h_step_hyp_24816 0 0 _ _ ih h_cont_hyp_150
      rw [add_zero] at h
      exact h
  have h_step_hyp_29896 : ∀ n : ℕ, G 0 (∑ i ∈ Finset.range n, c ^ i) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact h_step_hyp_51990 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact h_step_hyp_25542 0 _ _ ih (h_step_hyp_8394 n)
  have h_ne_zero_hyp_1812 : G (-1) (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i) := by
    have h := h_step_hyp_24816 (-1) 0 _ _ hT (h_step_hyp_29896 (m + 1))
    rw [add_zero] at h
    exact h
  have hsplit := sum_mem_lem_1836 u u₁ (WittVector.teichmuller p b) h_step_hyp_24928 (m + 1)
  rw [mul_comm u (WittVector.teichmuller p b), ← h_step_hyp_53444] at hsplit
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i < m + 1, (u₁ * c ^ (m + 1)).coeff i = 0 :=
    coeff_eq_zero_of_witt_lem (coeff_eq_zero_of_witt_lem_10 hc0 (m + 1))
  have hj' : u₁.coeff j = (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1),
      c ^ i).coeff j := by
    conv_lhs => rw [hsplit]
    exact coeff_lt_of_witt_lem polynomial_rings_le_of_mvpoly_poly_lem_152 j (by omega)
  have hfin := h_ne_zero_hyp_1812 j hj
  rw [← hj'] at hfin
  have e : -((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, h_step_hyp_23034] at hfin
  exact hfin

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Finset

private lemma sum_eq_lem_38 {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

private lemma core_arithmetic_eq_zero_of_supp_lem_2 {p m N : ℕ} (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    absDef_436 p I (i, k) = 0 := by
  unfold absDef_436
  rw [sum_eq_lem_38]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have core_arithmetic_eq_lem_15176 : I v = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := hsupp v (Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [core_arithmetic_eq_lem_15176]
  · simp

private lemma core_arithmetic_le_lem_1980 {p m N : ℕ} (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    absDef_436 p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : ConvexMeasureNs106 (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold absDef_436
  rw [sum_eq_lem_38, sum_eq_lem_38, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp

private lemma card_le_lem_438 (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _

private lemma core_arithmetic_le_of_sum_lem_50 {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (artin_galois_le_lem_3434 : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (h_le_hyp_7034 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with h_step_hyp_43226
  set AbsStruct68 := univ.filter fun r : Fin N => i < r with h_step_hyp_27022
  set CoreArithmeticNs3500 := S.filter fun r => r < i with h_step_hyp_37868
  have hiS : i ∈ S := by simp [S, hi]
  have h_step_hyp_20518 : i ∉ AbsStruct68 := by simp [AbsStruct68]
  have h_step_hyp_35432 : S.erase i = CoreArithmeticNs3500 ∪ AbsStruct68 := by
    ext r
    simp only [S, CoreArithmeticNs3500, AbsStruct68, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨coeff_ne_zero_of_val_lem, hr⟩
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint CoreArithmeticNs3500 AbsStruct68 := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [CoreArithmeticNs3500, AbsStruct68, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have h_sum_hyp_184 : ∑ k, t i k = t i i + ∑ k ∈ AbsStruct68, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [AbsStruct68, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [AbsStruct68, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have h_sum_mem_hyp_78 : ∀ r ∈ AbsStruct68, ∑ k, t r k = ∑ k ∈ AbsStruct68, t r k := by
    intro r hr
    simp only [AbsStruct68, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [AbsStruct68, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ AbsStruct68, t i k + ∑ r ∈ AbsStruct68, ∑ k, t r k ≤ AbsStruct68.card * P := by
    rw [sum_congr rfl h_sum_mem_hyp_78]
    calc ∑ k ∈ AbsStruct68, t i k + ∑ r ∈ AbsStruct68, ∑ k ∈ AbsStruct68, t r k
        = ∑ r ∈ insert i AbsStruct68, ∑ k ∈ AbsStruct68, t r k := by rw [sum_insert h_step_hyp_20518]
      _ ≤ ∑ r, ∑ k ∈ AbsStruct68, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ AbsStruct68, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ AbsStruct68, P := sum_le_sum fun k _ => hcol k
      _ = AbsStruct68.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k ≤ CoreArithmeticNs3500.card * P := by
    calc ∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k ≤ ∑ _r ∈ CoreArithmeticNs3500, P := sum_le_sum fun r _ => artin_galois_le_lem_3434 r
      _ = CoreArithmeticNs3500.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ CoreArithmeticNs3500, ∑ k, t r k + ∑ r ∈ AbsStruct68, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, h_step_hyp_35432, sum_union hdisj]
  have hcard : CoreArithmeticNs3500.card + AbsStruct68.card + 1 ≤ N - j := by
    have h1 := card_le_lem_438 N j
    have h2 := card_erase_add_one hiS
    rw [h_step_hyp_35432, card_union_of_disjoint hdisj] at h2
    rw [← h_step_hyp_43226] at h1
    omega
  have hmul : (CoreArithmeticNs3500.card + AbsStruct68.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, h_sum_hyp_184] at h_le_hyp_7034
  nlinarith

theorem core_arithmetic_le_lem_1966 : IsPrimeSuppSumLePred := by
  intro p _ m N j T y I hsupp hW artin_galois_le_lem_3434 hcol h_le_hyp_7034 i hi
  have key : T * p ^ m ≤ absDef_436 p I (i, i) + y * p ^ m :=
    core_arithmetic_le_of_sum_lem_50 (fun r k => absDef_436 p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => core_arithmetic_eq_zero_of_supp_lem_2 I hsupp h) artin_galois_le_lem_3434 hcol (by rw [← mul_assoc]; exact h_le_hyp_7034) i hi
  have hd := core_arithmetic_le_lem_1980 (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_lem_1814 (diagonal : IsPrimeSuppSumLePred) (quotient : IsWittPrimeCoeffNeZeroPred4)
    (monomial : IsWittSubspaceEqPred232) (norm_sum_exists_of_diff_on_diff_lem : IsWittSubspaceEqPred748) : IsWittPrimeCoeffNeZeroPred12 :=
  norm_sum_exists_of_diff_on_diff_lem diagonal (monomial quotient)

theorem core_arithmetic_eq_lem_13552 : IsWittPrimeCoeffNeZeroPred12 :=
  core_arithmetic_prop_lem_1814 core_arithmetic_le_lem_1966 witt_subspace_eq_lem_1982 witt_subspace_eq_lem_1830 supp_exists_lem_14

end Arithmetic2.FixedDegree
