import Proofs.WittVector.WittMvpolyPrime

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V

private theorem finsupp_le_lem_26 {ι : Type} {w w' : ι → ℕ} (h : ∀ v, w v ≤ w' v) (f : ι →₀ ℕ) :
    Finsupp.weight w f ≤ Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

private theorem finsupp_eq_lem_44 {ι : Type} (w w' : ι → ℕ) (c : ℕ) (f : ι →₀ ℕ) :
    Finsupp.weight (fun v => w v + c * w' v) f = Finsupp.weight w f + c * Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem finsupp_sum_eq_lem_16 {p m N : ℕ} (c : Fin N × Fin N → ℕ)
    (I : aux_sym_87 fun _ : Fin N × Fin N => m + 1) :
    ∑ q, c q * aux_sym_8248 p I q = Finsupp.weight (fun v => c v.1.1 * p ^ v.1.2) I := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (v : WittVector p S) (n : ℕ) : (v ^ n).coeff 0 = v.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem aux_lem_8859 {p : ℕ} {K : Type} [Field K] {n : ℕ} {η S : Type}
    [CommRing S] [Algebra K S] (x : η → WittVector p S) {c d : ℝ} (h : c ≤ d) :
    aux_sym_280.submoduleDef_114 p K n x c ≤ aux_sym_280.submoduleDef_114 p K n x d := by
  unfold aux_sym_280.submoduleDef_114 submoduleDef_45
  refine Submodule.map_mono fun P hP => ?_
  rw [mem_restrictSupport_iff] at hP ⊢
  exact fun a ha => le_trans (hP ha) h

theorem aux_lem_9415 : auxDef_6437 := by
  intro h_step_5674 hSM p _ m N j T y G s K S _ _ _ _ a b v σ I aux_sym_6589 hab aux_sym_8976 hσ hI2 aux_sym_10077 hcol h_step_45035 h_step_27145
  by_cases hbelow : ∃ q ∈ I.support, q.1.1.2 < q.1.1.1
  · obtain ⟨q, hq, hlt⟩ := hbelow
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    have hu : IsUnit (v ^ σ q.1.1.2) := (WittVector.isUnit_of_coeff_zero_ne_zero v aux_sym_6589).pow _
    have ha : a q.1.1 = 0 := by
      have h := hab q.1.1
      rw [aux_sym_8976 q.1.1 hlt] at h
      exact hu.mul_left_eq_zero.1 h
    have aux_sym_398 : ev K _ a (monomial I (1 : K)) = 0 := by
      simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_eq_zero hq ?_
      rw [ha, WittVector.zero_coeff]
      exact zero_pow (Finsupp.mem_support_iff.1 hq)
    rw [aux_sym_398, mul_zero]
    exact Submodule.zero_mem _
  push Not at hbelow
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  set e := (T - 2 * y - 1) * p ^ m with he
  have hdiag := h_step_5674 p m N j T y I hbelow hI2 aux_sym_10077 hcol h_step_45035
  let dg : Fin N → aux_sym_384 fun _ : Fin N × Fin N => m + 1 := fun i => ⟨((i, i), 0), Nat.succ_pos m⟩
  have aux_sym_4448 : Function.Injective dg := fun i i' h => by
    simpa [dg] using congrArg (fun w : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => w.1.1.1) h
  let D : aux_sym_87 fun _ : Fin N × Fin N => m + 1 := ∑ i : Fin N with j ≤ i.val, Finsupp.single (dg i) e
  have h_step_26455 : D ≤ I := by
    refine Finsupp.le_def.2 fun q => ?_
    simp only [D, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, j ≤ i.val ∧ dg i = q
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa using hdiag i hi
      · intro i' _ aux_sym_8036
        exact ite_eq_right_iff.2 fun h' => absurd (aux_sym_4448 h') aux_sym_8036
      · intro h'
        simp [hi] at h'
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi
        exact ite_eq_right_iff.2 fun h' => absurd ⟨i, (Finset.mem_filter.1 hi).2, h'⟩ h
  set J := I - D with h_step_5234
  have hIJ : I = D + J := (add_tsub_cancel_of_le h_step_26455).symm
  have hw : ∀ w : (aux_sym_384 fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w I = Finsupp.weight w D + Finsupp.weight w J := fun w => by
    conv_lhs => rw [hIJ]
    exact map_add _ _ _
  have h_step_37703 : ∀ w : (aux_sym_384 fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w D = ∑ i : Fin N with j ≤ i.val, e * w (dg i) := fun w => by
    simp only [D, map_sum, Finsupp.weight_single, smul_eq_mul]
  have h_step_54689 : ∑ k, σ k * ∑ i, aux_sym_8248 p I (i, k) =
      Finsupp.weight (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) I := by
    rw [← finsupp_sum_eq_lem_16 (fun q => σ q.2) I, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h_step_46883 : Finsupp.weight (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) D
      = e * ∑ i : Fin N with j ≤ i.val, σ i := by
    rw [h_step_37703, Finset.mul_sum]
    simp [dg]
  have h_step_17681 : Finsupp.weight (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2) I ≤
      N * T * p ^ m := by
    have h := finsupp_sum_eq_lem_16 (p := p) (fun _ => 1) I
    simp only [one_mul] at h
    rw [← h, Fintype.sum_prod_type]
    calc ∑ i, ∑ k, aux_sym_8248 p I (i, k) ≤ ∑ _i : Fin N, T * p ^ m := Finset.sum_le_sum fun i _ => aux_sym_10077 i
      _ = N * T * p ^ m := by simp [mul_assoc]
  have f1 : Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 =>
        σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤
      Finsupp.weight (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) J +
        s * Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J := by
    rw [← finsupp_eq_lem_44]
    refine finsupp_le_lem_26 (fun q => ?_) J
    have h := Nat.mul_le_mul_right (q.1.2 * p ^ q.1.2) (hσ q.1.1.2)
    calc σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2
        = σ q.1.1.2 * p ^ q.1.2 + σ q.1.1.2 * (q.1.2 * p ^ q.1.2) := by ring
      _ ≤ _ := Nat.add_le_add_left h _
  have f2 : s * Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J ≤
      s * p ^ m := by
    refine Nat.mul_le_mul_left _ ?_
    have := hw (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2)
    omega
  have aux_sym_2616 := hw (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2)
  have aux_sym_9157 := hw (fun v : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2)
  rw [h_step_54689] at h_step_27145
  set E := G * p ^ m - e * ∑ i : Fin N with j ≤ i.val, σ i with hE
  have hGE : G * p ^ m = E + e * ∑ i : Fin N with j ≤ i.val, σ i := by omega
  have h_step_52469 : Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 =>
      σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E := by omega
  have h_step_12352 := hSM p m N K S a b v σ J E aux_sym_6589 hab h_step_52469
  have aux_sym_8921 : ((E + Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J : ℕ)
      / p ^ m : ℝ) ≤ (G + N * T : ℕ) := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 hpos) m)]
    have h : E + Finsupp.weight (fun q : aux_sym_384 fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J ≤
        (G + N * T) * p ^ m := by
      rw [add_mul]
      omega
    exact_mod_cast h
  have aux_sym_6647 : ∀ q, (a q).coeff 0 * v.coeff 0 ^ σ q.2 = (b q).coeff 0 := fun q => by
    rw [← hab q, WittVector.mul_coeff_zero, coeff_of_witt_lem_6]
  have h_step_16576 : monomial I (1 : K) = monomial D 1 * monomial J 1 := by
    rw [monomial_mul_monomial, one_mul, ← hIJ]
  have h_step_35278 :
      ev K _ a (monomial D (1 : K)) = ∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e := by
    simp only [D, monomial_sum_one, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← X_pow_eq_monomial, map_pow]
    congr 1
    exact aeval_X _ _
  have aux_sym_8200 : (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e =
      (∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e) *
        v.coeff 0 ^ (e * ∑ i : Fin N with j ≤ i.val, σ i) := by
    rw [← Finset.prod_pow, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← aux_sym_6647 (i, i)]
    ring
  have h_step_2030 : v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I (1 : K)) =
      (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e *
        (v.coeff 0 ^ E * ev K _ a (monomial J (1 : K))) := by
    rw [h_step_16576, map_mul, h_step_35278, aux_sym_8200, hGE]
    ring
  rw [h_step_2030]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (aux_lem_8859 _ aux_sym_8921 h_step_12352)

end aux_sym_5167.AuxNs1036
