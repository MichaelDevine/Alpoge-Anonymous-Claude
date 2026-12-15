module
public import Foundations.WittJets.WittJetPolynomialsPolySuppMem
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : FilteredRingGrading K} {τ : K}

namespace WittSubspaceNs1080

theorem coeff_eq_of_witt_lem_10 {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_eq_of_coeff_lem_10 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (core_arithmetic_eq_lem_15176 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    witt_eq_of_coeff_lem_6 core_arithmetic_eq_lem_15176, one_pow, mul_one]

omit [Fact p.Prime] in
theorem coeff_eq_of_witt_lem_46 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    core_arithmetic_eq_lem_7168 p (fun j => a.coeff j) = a := by
  ext j
  simp only [core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end WittSubspaceNs1080

open WittSubspaceNs1080 in
theorem complex_analytic_exists_lem_44 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (IsConvexMeasureExistsPred82 : LinearRecurrenceNs54 Φ 0 m Z) (h_diff_hyp : Z.coeff 0 = τ) (hS : ∀ i, LinearRecurrenceNs54 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, LinearRecurrenceNs54 Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (wittSubspaceDef_1018 p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (artin_galois_eq_lem_7100 p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have h_ne_hyp_304 : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have h_step_hyp_21332 : Z = t τ * u := by rw [hu, ← mul_assoc, h_ne_hyp_304, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, h_diff_hyp,
      inv_mul_cancel₀ hΦ.ne]
  have h_mem_hyp_2442 : LinearRecurrenceNs54 Φ 1 m u := by
    have := (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (p := p) (m := m) hΦ.inv).mul IsConvexMeasureExistsPred82
    simpa using this
  have h_mem_hyp_98 : WittSubspaceNs982 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (h_mem_hyp_2442 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have matrix_linear_eq_lem_7668 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have val_fld_5822 : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, witt_eq_of_coeff_lem_6 hu0, one_pow]
  have h_step_hyp_60566 : ∀ r : ℕ, LinearRecurrenceNs54 Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (WittSubspaceNs982.pow hm h_mem_hyp_98 ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have h_mem_hyp_4144 : ∀ i, LinearRecurrenceNs54 Φ (-1) m (ζ i) := by
    intro i
    have h := ((LinearRecurrenceNs54.pow (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (p := p) (m := m) hΦ.inv) (e i)).mul (h_step_hyp_60566 (e i))).mul (hη i)
    refine LinearRecurrenceNs54.mono hm h ?_
    have := hE i
    push_cast
    omega
  have h_step_hyp_61266 : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, h_ne_hyp_304, one_pow, one_mul, map_mul, val_fld_5822, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have h_step_hyp_58822 : ∀ i, LinearRecurrenceNs54 Φ 0 m (S' i) := fun i => (hS i).add ((h_mem_hyp_4144 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have h_step_hyp_23708 : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using h_mem_hyp_4144 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [core_arithmetic_eq_lem_15176, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (h_step_hyp_23708 i).1
  have h_supp_mem_hyp_32 : ∀ i, LinearRecurrenceNs54 Φ 0 m (v i) := by
    intro i
    simpa using (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (p := p) (m := m) (h_step_hyp_23708 i).2.2).mul (h_step_hyp_58822 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with val_fld_4140
  have h_eq_hyp_1326 : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (h_step_hyp_23708 i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [val_fld_4140, t]; rw [map_mul, map_pow]
      rw [this]; simp only [core_arithmetic_eq_lem_15176, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, h_step_hyp_61266, h_step_hyp_21332, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with matrix_linear_eq_zero_lem_1192
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have h_le_hyp_7034 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [matrix_linear_eq_zero_lem_1192, ← pow_succ', Nat.sub_add_cancel h_le_hyp_7034]
    exact this
  set ρ := v i0 ^ e' with hρ
  have h_lt_hyp_894 : ρ.coeff 0 = 1 := by rw [hρ, coeff_eq_of_witt_lem_10, abs_sum_le_lem_246, one_pow]
  set u' := u * ρ with hu'
  have h_ne_zero_hyp_660 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, h_lt_hyp_894, one_mul]
  have h_step_hyp_21486 : LinearRecurrenceNs54 Φ 1 m u' := by
    simpa using h_mem_hyp_2442.mul (LinearRecurrenceNs54.pow (h_supp_mem_hyp_32 i0) e' : LinearRecurrenceNs54 Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have h_sum_eq_zero_hyp_2 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, abs_sum_le_lem_246, coeff_eq_of_witt_lem_10, h_lt_hyp_894, one_pow, one_mul]
  have h_step_hyp_39062 : ∀ i, LinearRecurrenceNs54 Φ 0 m (v' i) := by
    intro i
    simpa using (h_supp_mem_hyp_32 i).mul (LinearRecurrenceNs54.pow (LinearRecurrenceNs54.pow (h_supp_mem_hyp_32 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, val_fld_4140]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (h_step_hyp_23708 i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, wittSubspaceDef_1018]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using h_step_hyp_21486 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using h_step_hyp_39062 i j hjm
  · intro i
    have matrix_linear_le_lem_796 : core_arithmetic_eq_lem_7168 p (fun j => y (i0, j)) = u' := by
      rw [← coeff_eq_of_witt_lem_46 u' h_ne_zero_hyp_660]; ext j
      rcases j with _ | j
      · simp [core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
      · simp [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [h_eq_hyp_1326 i]
    simp only [artin_galois_eq_lem_7100, matrix_linear_le_lem_796, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        witt_eq_of_coeff_lem_10 (abs_sum_le_lem_246 i) (e' * e i), mul_comm e' (e i), hee, ← witt_eq_of_coeff_lem_10 (abs_sum_le_lem_246 i), pow_one]
      simp only [T, t, mul_assoc]
    · have h_submodule_mem_hyp_18 : core_arithmetic_eq_lem_7168 p (fun j => y (i, j)) = v' i := by
        rw [← coeff_eq_of_witt_lem_46 (v' i) (h_sum_eq_zero_hyp_2 i)]; ext j
        rcases j with _ | j
        · simp [core_arithmetic_eq_lem_7168, WittVector.coeff_mk]
        · simp [core_arithmetic_eq_lem_7168, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, h_submodule_mem_hyp_18, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, witt_eq_of_coeff_lem_6 h_lt_hyp_894, one_pow, mul_one]

end WittJetPolynomials
