module
public import Foundations.MvPolynomial.MvpolyPolyLinearMapMem
public import Foundations.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : aux_sym_6440 K} {τ : K}

namespace WittMvpolyNs24

theorem aux_sym_1579 {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_eq_of_coeff_lem_4 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (aux_sym_6589 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    witt_eq_of_coeff_lem_2 aux_sym_6589, one_pow, mul_one]

omit [Fact p.Prime] in
theorem coeff_eq_of_witt_lem_19 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    aux_sym_3211 p (fun j => a.coeff j) = a := by
  ext j
  simp only [aux_sym_3211, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end WittMvpolyNs24

open WittMvpolyNs24 in
theorem aux_lem_12013 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (aux_sym_5944 : aux_sym_3264 Φ 0 m Z) (h_step_1054 : Z.coeff 0 = τ) (hS : ∀ i, aux_sym_3264 Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, aux_sym_3264 Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (aux_sym_10634 p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (aux_sym_7565 p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have h_step_36891 : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have h_step_18853 : Z = t τ * u := by rw [hu, ← mul_assoc, h_step_36891, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, h_step_1054,
      inv_mul_cancel₀ hΦ.ne]
  have h_step_31596 : aux_sym_3264 Φ 1 m u := by
    have := (aux_sym_3264.aux_sym_8355 (p := p) (m := m) hΦ.inv).mul aux_sym_5944
    simpa using this
  have h_step_1129 : AuxNs5581 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (h_step_31596 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have aux_sym_6094 : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have aux_sym_9572 : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, witt_eq_of_coeff_lem_2 hu0, one_pow]
  have h_step_53609 : ∀ r : ℕ, aux_sym_3264 Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (AuxNs5581.pow hm h_step_1129 ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have h_step_53296 : ∀ i, aux_sym_3264 Φ (-1) m (ζ i) := by
    intro i
    have h := ((aux_sym_3264.pow (aux_sym_3264.aux_sym_8355 (p := p) (m := m) hΦ.inv) (e i)).mul (h_step_53609 (e i))).mul (hη i)
    refine aux_sym_3264.mono hm h ?_
    have := hE i
    push_cast
    omega
  have h_step_54206 : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, h_step_36891, one_pow, one_mul, map_mul, aux_sym_9572, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have h_step_52069 : ∀ i, aux_sym_3264 Φ 0 m (S' i) := fun i => (hS i).add ((h_step_53296 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have h_step_21001 : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using h_step_53296 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with aux_sym_6589
  have aux_sym_10642 : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [aux_sym_6589, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (h_step_21001 i).1
  have h_step_23704 : ∀ i, aux_sym_3264 Φ 0 m (v i) := by
    intro i
    simpa using (aux_sym_3264.aux_sym_8355 (p := p) (m := m) (h_step_21001 i).2.2).mul (h_step_52069 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with aux_sym_6910
  have h_step_7688 : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (h_step_21001 i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [aux_sym_6910, t]; rw [map_mul, map_pow]
      rw [this]; simp only [aux_sym_6589, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, h_step_54206, h_step_18853, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with aux_sym_7719
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have h_step_25190 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [aux_sym_7719, ← pow_succ', Nat.sub_add_cancel h_step_25190]
    exact this
  set ρ := v i0 ^ e' with hρ
  have h_step_22640 : ρ.coeff 0 = 1 := by rw [hρ, aux_sym_1579, aux_sym_10642, one_pow]
  set u' := u * ρ with hu'
  have h_step_19278 : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, h_step_22640, one_mul]
  have h_step_19004 : aux_sym_3264 Φ 1 m u' := by
    simpa using h_step_31596.mul (aux_sym_3264.pow (h_step_23704 i0) e' : aux_sym_3264 Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have h_step_34911 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, aux_sym_10642, aux_sym_1579, h_step_22640, one_pow, one_mul]
  have h_step_34521 : ∀ i, aux_sym_3264 Φ 0 m (v' i) := by
    intro i
    simpa using (h_step_23704 i).mul (aux_sym_3264.pow (aux_sym_3264.pow (h_step_23704 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, aux_sym_6910]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (h_step_21001 i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, aux_sym_10634]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using h_step_19004 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using h_step_34521 i j hjm
  · intro i
    have aux_sym_3753 : aux_sym_3211 p (fun j => y (i0, j)) = u' := by
      rw [← coeff_eq_of_witt_lem_19 u' h_step_19278]; ext j
      rcases j with _ | j
      · simp [aux_sym_3211, WittVector.coeff_mk]
      · simp [aux_sym_3211, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [h_step_7688 i]
    simp only [aux_sym_7565, aux_sym_3753, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        witt_eq_of_coeff_lem_4 (aux_sym_10642 i) (e' * e i), mul_comm e' (e i), hee, ← witt_eq_of_coeff_lem_4 (aux_sym_10642 i), pow_one]
      simp only [T, t, mul_assoc]
    · have h_step_12345 : aux_sym_3211 p (fun j => y (i, j)) = v' i := by
        rw [← coeff_eq_of_witt_lem_19 (v' i) (h_step_34911 i)]; ext j
        rcases j with _ | j
        · simp [aux_sym_3211, WittVector.coeff_mk]
        · simp [aux_sym_3211, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, h_step_12345, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, witt_eq_of_coeff_lem_2 h_step_22640, one_pow, mul_one]

end aux_sym_6310
