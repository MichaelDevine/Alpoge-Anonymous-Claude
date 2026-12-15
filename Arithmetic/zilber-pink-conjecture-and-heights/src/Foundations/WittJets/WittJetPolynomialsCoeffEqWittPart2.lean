module
public import Foundations.WittJets.WittJetPolynomialsPolySuppMemPart2
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328Part2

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
  | succ r ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, ih]
theorem witt_eq_of_coeff_lem_10 {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (core_arithmetic_eq_lem_15176 : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.div_add_mod a (p ^ m), pow_add, pow_mul]
  rw [map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m), witt_eq_of_coeff_lem_6 core_arithmetic_eq_lem_15176, one_pow, one_mul]
omit [Fact p.Prime] in
theorem coeff_eq_of_witt_lem_46 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    core_arithmetic_eq_lem_7168 p (fun j => a.coeff j) = a :=
  WittVector.ext fun j => by rcases j with _ | j <;> simp [core_arithmetic_eq_lem_7168, ha]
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
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  have hτ := hΦ.ne
  obtain ⟨u, h_step_hyp_21332, h_step_hyp_54954⟩ : ∃ u, Z = WittVector.teichmuller p τ * u ∧
      u = WittVector.teichmuller p τ⁻¹ * Z :=
    ⟨_, by rw [← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ hτ, map_one,
      one_mul], rfl⟩
  have hu0 : u.coeff 0 = 1 := by rw [h_step_hyp_54954, witt_teichmuller_coeff_eq_lem_30]; simp [h_diff_hyp, hτ]
  have hu1 : LinearRecurrenceNs54 Φ 1 m u := by rw [h_step_hyp_54954]; exact (LinearRecurrenceNs54.mul (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 hΦ.inv) IsConvexMeasureExistsPred82).core_arithmetic_eq_lem_216 (add_zero 1)
  have h_mem_hyp_98 : WittSubspaceNs982 Φ 0 m u := fun j hj => by
    rcases j with _ | j
    · simpa [hu0] using Φ.one
    · exact hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (hu1 _ hj)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, c i = (Z ^ e i * S i + η i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hq : ∀ i, Φ.U ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i =>
    hΦ.loc _ _ (hS0 i) (hm (by have := hE i; simp only [pow_zero, mul_one]; omega)
      (Φ.mul (hη i 0 (Nat.zero_le _)) (Φ.pow hΦ.inv (e i))))
  have hc' : ∀ i, c i = τ ^ e i * ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i => by
    rw [hc, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_lem_10, h_diff_hyp]
    linear_combination (-(η i).coeff 0) * mul_inv_cancel₀ (pow_ne_zero (e i) hτ)
  have h_ne_zero_hyp_144 : ∀ i, c i ≠ 0 := fun i => by rw [hc' i]; exact mul_ne_zero (pow_ne_zero _ hτ) (hq i).1
  obtain ⟨B, h_step_hyp_16512⟩ : ∃ B : _ → WittVector p K,
      ∀ i, B i = WittVector.teichmuller p (c i)⁻¹ * (Z ^ e i * S i + η i) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ i, Z ^ e i * S i + η i = WittVector.teichmuller p (c i) * B i := fun i => by
    rw [h_step_hyp_16512 i, ← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ (h_ne_zero_hyp_144 i),
      map_one, one_mul]
  have hB0 : ∀ i, (B i).coeff 0 = 1 := fun i => by
    rw [h_step_hyp_16512 i, witt_teichmuller_coeff_eq_lem_30, ← hc i]; simp [h_ne_zero_hyp_144 i]
  obtain ⟨G, h_eq_hyp_7670⟩ : ∃ G : _ → WittVector p K, ∀ i, G i =
      WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * u ^ (p ^ m * e i - e i) := ⟨_, fun _ => rfl⟩
  have hpe : ∀ k : ℕ, k + (p ^ m * k - k) = p ^ m * k := fun k =>
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (pow_pos hp.pos m))
  have h_le_hyp_7698 : ∀ i, WittVector.truncate (m + 1) (B i) =
      WittVector.truncate (m + 1) (u ^ e i * G i) := fun i => by
    have e1 : B i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i := by
      simp only [h_step_hyp_16512 i, h_step_hyp_21332, mul_pow, ← map_pow, map_mul]; ring
    have e2 : u ^ e i * G i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * (u ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, h_eq_hyp_7670 i]; ring
    rw [e1, e2, map_add, map_add, map_mul (WittVector.truncate (m + 1))
      (WittVector.teichmuller p (c i)⁻¹ * η i), map_pow, witt_eq_of_coeff_lem_6 hu0, one_pow, mul_one]
  have h_ne_zero_hyp_1506 : ∀ i, (G i).coeff 0 = 1 := fun i => by
    simpa [hB0, WittVector.mul_coeff_zero, coeff_eq_of_witt_lem_10, hu0] using
      (witt_coeff_iff_lem_8.1 (h_le_hyp_7698 i) 0 (Nat.zero_le m)).symm
  have h_mem_hyp_2910 : ∀ i, LinearRecurrenceNs54 Φ 0 m (G i) := fun i => by
    rw [h_eq_hyp_7670 i]
    refine (LinearRecurrenceNs54.mul (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (γ := 0) ?_) (hS i)).add ((WittSubspaceNs982.toI hm
      (WittSubspaceNs982.mul hm (LinearRecurrenceNs54.toR hm (LinearRecurrenceNs54.mul (LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (γ := e i) ?_) (hη i))) (WittSubspaceNs982.pow hm h_mem_hyp_98 _))).mono
        hm (by have := hE i; omega))
    · rw [hc' i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
      exact (hq i).2.2
    · rw [hc' i, mul_inv, ← inv_pow]; simpa using Φ.mul (Φ.pow hΦ.inv (e i)) (hq i).2.2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm) (pow_pos hp.pos m).ne'
  obtain ⟨R, h_step_hyp_33862⟩ : ∃ R, R = G i0 ^ a := ⟨_, rfl⟩
  have h_step_hyp_14068 : R.coeff 0 = 1 := by rw [h_step_hyp_33862, coeff_eq_of_witt_lem_10, h_ne_zero_hyp_1506, one_pow]
  have hRI : LinearRecurrenceNs54 Φ 0 m R := by rw [h_step_hyp_33862]; simpa using LinearRecurrenceNs54.pow (h_mem_hyp_2910 i0) a
  obtain ⟨v, h_eq_hyp_6104⟩ : ∃ v, v = u * R := ⟨_, rfl⟩
  have h_step_hyp_4784 : WittVector.truncate (m + 1) (v ^ e i0) = WittVector.truncate (m + 1) (B i0) := by
    rw [h_le_hyp_7698 i0, h_eq_hyp_6104, mul_pow, map_mul, map_mul, h_step_hyp_33862, ← pow_mul', witt_eq_of_coeff_lem_10 (h_ne_zero_hyp_1506 i0), ha,
      ← witt_eq_of_coeff_lem_10 (h_ne_zero_hyp_1506 i0), pow_one]
  obtain ⟨D, h_le_hyp_4568⟩ : ∃ D : _ → WittVector p K, ∀ i, D i = G i * R ^ (p ^ m * e i - e i) :=
    ⟨_, fun _ => rfl⟩
  have h_ideal_eq_hyp_44 : ∀ i, WittVector.truncate (m + 1) (v ^ e i * D i) =
      WittVector.truncate (m + 1) (B i) := fun i => by
    have matrix_linear_eq_lem_9940 : v ^ e i * D i = u ^ e i * G i * (R ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, h_eq_hyp_6104, h_le_hyp_4568 i]; ring
    rw [matrix_linear_eq_lem_9940, h_le_hyp_7698 i, map_mul (WittVector.truncate (m + 1)) (u ^ e i * G i),
      map_pow (WittVector.truncate (m + 1)) (R ^ p ^ m), witt_eq_of_coeff_lem_6 h_step_hyp_14068, one_pow, mul_one]
  obtain ⟨y, hy0, h_step_hyp_22812, hyi⟩ : ∃ y : V n → K, (∀ i, y (i, 0) = c i) ∧
      (∀ j, j ≠ 0 → y (i0, j) = v.coeff j) ∧
      (∀ i j, i ≠ i0 → j ≠ 0 → y (i, j) = (D i).coeff j) :=
    ⟨fun x => if x.2 = 0 then c x.1 else if x.1 = i0 then v.coeff x.2 else (D x.1).coeff x.2,
      fun i => by simp, fun j hj => by simp [hj], fun i j hi hj => by simp [hi, hj]⟩
  have matrix_linear_le_lem_796 : ∀ i (w : WittVector p K), w.coeff 0 = 1 →
      (∀ j, j ≠ 0 → y (i, j) = w.coeff j) → core_arithmetic_eq_lem_7168 p (fun j => y (i, j)) = w := fun i w hw h =>
    WittVector.ext fun j => by rcases j with _ | j <;> simp [core_arithmetic_eq_lem_7168, hw, h]
  have hv1 := matrix_linear_le_lem_796 i0 v (by rw [h_eq_hyp_6104, WittVector.mul_coeff_zero, hu0, h_step_hyp_14068, one_mul]) h_step_hyp_22812
  refine ⟨y, fun i => by rw [hy0, hc' i]; simpa using Φ.mul (Φ.pow hΦ.mem (e i)) (hq i).2.1,
    fun i j hj1 hjm => ?_, fun i => ?_⟩
  · have hj0 : j ≠ 0 := by omega
    by_cases hi : i = i0
    · rw [hi, h_step_hyp_22812 j hj0, h_eq_hyp_6104]; simpa [wittSubspaceDef_1018, hj0] using LinearRecurrenceNs54.mul hu1 hRI j hjm
    · rw [hyi i j hi hj0, h_le_hyp_4568 i]
      simpa [wittSubspaceDef_1018, hi] using (h_mem_hyp_2910 i).mul (LinearRecurrenceNs54.pow hRI _) j hjm
  · rw [hAB i, map_mul]
    unfold artin_galois_eq_lem_7100
    by_cases hi : i = i0
    · subst hi
      rw [← h_step_hyp_4784, if_pos rfl, mul_one, hy0, hv1, map_mul]
    · rw [← h_ideal_eq_hyp_44 i, if_neg hi, hy0, hv1, matrix_linear_le_lem_796 i (D i) (by
        rw [h_le_hyp_4568 i, WittVector.mul_coeff_zero, coeff_eq_of_witt_lem_10, h_ne_zero_hyp_1506, h_step_hyp_14068, one_pow, one_mul])
          (fun j hj => hyi i j hi hj), mul_assoc,
        map_mul (WittVector.truncate (m + 1)) (WittVector.teichmuller p (c i))]
end WittJetPolynomials
