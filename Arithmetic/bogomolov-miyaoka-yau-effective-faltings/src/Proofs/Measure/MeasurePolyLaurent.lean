import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1341

def AuxNs5705 (y : ℂ⸨X⸩) (p : ℤ) (α : ℂ) : Prop := y.coeff p = α ∧ ∀ n < p, y.coeff n = 0

theorem aux_lem_3076 {y z : ℂ⸨X⸩} {p q : ℤ} {α β : ℂ} (hy : AuxNs5705 y p α) (hz : AuxNs5705 z q β) :
    AuxNs5705 (y * z) (p + q) (α * β) := by
  obtain ⟨hyp, aux_sym_4173⟩ := hy
  obtain ⟨h_step_50983, h_step_8231⟩ := hz
  rcases eq_or_ne y 0 with rfl | hy0
  · subst hyp; simp [AuxNs5705]
  rcases eq_or_ne z 0 with rfl | h_step_18726
  · subst h_step_50983; simp [AuxNs5705]
  have hpo : p ≤ y.order := by
    by_contra h; rw [not_le] at h
    exact hy0 (HahnSeries.coeff_order_eq_zero.mp (aux_sym_4173 _ h))
  have h_step_49821 : q ≤ z.order := by
    by_contra h; rw [not_le] at h
    exact h_step_18726 (HahnSeries.coeff_order_eq_zero.mp (h_step_8231 _ h))
  have hlc : y.leadingCoeff * z.leadingCoeff ≠ 0 := mul_ne_zero
    (HahnSeries.leadingCoeff_ne_zero.mpr hy0) (HahnSeries.leadingCoeff_ne_zero.mpr h_step_18726)
  have h_step_26621 := HahnSeries.order_mul_of_ne_zero hlc
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_26621]; linarith)⟩
  rcases hpo.lt_or_eq with hp | hp
  · rw [← hyp, HahnSeries.coeff_eq_zero_of_lt_order hp, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_26621]; linarith)
  rcases h_step_49821.lt_or_eq with hq | hq
  · rw [← h_step_50983, HahnSeries.coeff_eq_zero_of_lt_order hq, mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_26621]; linarith)
  subst hp hq hyp h_step_50983
  rw [HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq,
    HahnSeries.leadingCoeff_eq]

theorem aux_lem_8604 {y : ℂ⸨X⸩} {p : ℤ} {α : ℂ} (h : AuxNs5705 y p α) (j : ℕ) :
    AuxNs5705 (y ^ j) (j * p) (α ^ j) := by
  induction j with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [Nat.cast_zero, zero_mul] at hn
    simp [HahnSeries.coeff_one, hn.ne]
  | succ j ih =>
    have := aux_lem_3076 ih h
    rw [pow_succ, pow_succ]
    convert this using 2
    push_cast; ring

theorem eq_zero_of_laurent_subalgebra_lem_2 {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ} (hA : AuxNs923 A γ) {y : ℂ⸨X⸩}
    (hy : y ∈ A) (h : ∀ n ≤ (0 : ℤ), y.coeff n = 0) : y = 0 := by
  by_contra hy0
  exact hy0 (HahnSeries.coeff_order_eq_zero.mp (h _ (hA.1 y hy)))

theorem of_laurent_complex_lem_9 {y z : ℂ⸨X⸩} {p : ℤ} {α β : ℂ} (hy : AuxNs5705 y p α) (hz : AuxNs5705 z p β) :
    AuxNs5705 (y - z) p (α - β) :=
  ⟨by rw [HahnSeries.coeff_sub, hy.1, hz.1],
    fun n hn => by rw [HahnSeries.coeff_sub, hy.2 n hn, hz.2 n hn, sub_zero]⟩

theorem laurent_alg_hom_lem (c : ℂ) : AuxNs5705 (algebraMap ℂ ℂ⸨X⸩ c) 0 c := by
  have h : ∀ n : ℤ, (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := fun n => by
    rw [HahnSeries.algebraMap_apply']
    simp [HahnSeries.coeff_single]
  exact ⟨by rw [h]; simp, fun n hn => by rw [h]; simp [hn.ne]⟩

def AuxNs6116 (A : Subalgebra ℂ ℂ⸨X⸩) (p : ℕ) : Prop := ∃ y ∈ A, ∃ α ≠ (0 : ℂ), AuxNs5705 y (-(p : ℤ)) α

theorem aux_lem_24872 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : AuxNs923 A γ) (hk : 0 < k)
    (r : Fin k) : ∃ p, p % k = r ∧ AuxNs6116 A p := by
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe hA.2).bddAbove
  refine ⟨r + k * (B + 1), ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  have hnot : r + k * (B + 1) ∉ {j : ℕ | ∀ y ∈ A, y.order ≠ -j} := fun h => by
    have := hB h
    nlinarith
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
  obtain ⟨y, hyA, hy⟩ := hnot
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [HahnSeries.order_zero] at hy
    push_cast at hy
    have : (0 : ℤ) < k * (B + 1) := by exact_mod_cast Nat.mul_pos hk (Nat.succ_pos B)
    omega
  refine ⟨y, hyA, y.coeff y.order, fun h => hy0 (HahnSeries.coeff_order_eq_zero.mp h), ?_, ?_⟩
  · rw [hy]
  · intro n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy]; exact hn)

theorem complex_ne_zero_of_laurent_subalgebra_lem {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : AuxNs923 A γ) (hk : 0 < k) :
    ∃ (m : Fin k → ℕ) (b : Fin k → A) (ℓ : Fin k → ℂ), ∀ r, m r % k = r ∧ ℓ r ≠ 0 ∧
      AuxNs5705 (b r).1 (-(m r : ℤ)) (ℓ r) ∧ ∀ p, AuxNs6116 A p → p % k = r → m r ≤ p := by
  classical
  have h : ∀ r : Fin k, ∃ p, p % k = r ∧ AuxNs6116 A p := aux_lem_24872 hA hk
  have key : ∀ r : Fin k, ∃ p, (p % k = r ∧ AuxNs6116 A p) ∧ ∀ p', p' % k = r ∧ AuxNs6116 A p' → p ≤ p' :=
    fun r => ⟨Nat.find (h r), Nat.find_spec (h r), fun p' hp' => Nat.find_min' (h r) hp'⟩
  choose m hm using key
  choose b h_step_11398 ℓ hℓ hb using fun r => (hm r).1.2
  exact ⟨m, fun r => ⟨b r, h_step_11398 r⟩, ℓ,
    fun r => ⟨(hm r).1.1, hℓ r, hb r, fun p hp hpk => (hm r).2 p ⟨hpk, hp⟩⟩⟩

end AuxNs1341

namespace AuxNs1341

section
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (hA : AuxNs923 A γ) (hk : 0 < k) (φ : A)
  (hφ : AuxNs5705 φ.1 (-(k : ℤ)) 1) (m : Fin k → ℕ) (b : Fin k → A) (ℓ : Fin k → ℂ)
  (hb : ∀ r, m r % k = r ∧ ℓ r ≠ 0 ∧ AuxNs5705 (b r).1 (-(m r : ℤ)) (ℓ r) ∧
    ∀ p, AuxNs6116 A p → p % k = r → m r ≤ p)
include hA hk hφ hb

omit hA in
theorem aux_lem_16882 (N : ℕ) (hQ : ∀ y : A, (∀ n ≤ -(N : ℤ), y.1.coeff n = 0) →
      ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧ ∀ r i, (q r).coeff i ≠ 0 → k * i + m r < N)
    (y : A) (hy : ∀ n < -(N : ℤ), y.1.coeff n = 0) :
    ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧
      ∀ r i, (q r).coeff i ≠ 0 → k * i + m r ≤ N := by
  classical
  by_cases hc : y.1.coeff (-(N : ℤ)) = 0
  · obtain ⟨q, hq, hw⟩ := hQ y (fun n hn => (hn.lt_or_eq).elim (hy n) (fun h => h ▸ hc))
    exact ⟨q, hq, fun r i h => (hw r i h).le⟩
  set r : Fin k := ⟨N % k, Nat.mod_lt _ hk⟩ with hr
  obtain ⟨h_step_37784, hℓ, hbl, aux_sym_2099⟩ := hb r
  have hle : m r ≤ N := aux_sym_2099 N ⟨y, y.2, _, hc, rfl, hy⟩ rfl
  obtain ⟨j, hj⟩ : ∃ j, N = m r + k * j := by
    have h1 : m r % k = N % k := by rw [h_step_37784]
    refine ⟨(N - m r) / k, ?_⟩
    have h2 : k ∣ N - m r := (Nat.modEq_iff_dvd' hle).mp h1
    have := Nat.div_mul_cancel h2
    rw [mul_comm] at this
    omega
  have hlead : AuxNs5705 (φ ^ j * b r).1 (-(N : ℤ)) (ℓ r) := by
    have := aux_lem_3076 (aux_lem_8604 hφ j) hbl
    rw [one_pow, one_mul] at this
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    convert this using 2
    rw [hj]; push_cast; ring
  set c := y.1.coeff (-(N : ℤ)) / ℓ r with h_step_47321
  have hy' : AuxNs5705 (y - algebraMap ℂ A c * (φ ^ j * b r)).1 (-(N : ℤ)) 0 := by
    have h0 := aux_lem_3076 (laurent_alg_hom_lem c) hlead
    rw [zero_add] at h0
    have h1 := of_laurent_complex_lem_9 ⟨rfl, hy⟩ h0
    have h2 : c * ℓ r = y.1.coeff (-(N : ℤ)) := div_mul_cancel₀ _ hℓ
    rw [h2, sub_self] at h1
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using h1
  obtain ⟨q, hq, hw⟩ := hQ (y - algebraMap ℂ A c * (φ ^ j * b r)) (fun n hn => by
    rcases hn.lt_or_eq with hn | rfl
    · exact hy'.2 n hn
    · exact hy'.1)
  refine ⟨fun s => q s + if s = r then Polynomial.C c * X ^ j else 0, ?_, ?_⟩
  · have h_step_17688 : y = (y - algebraMap ℂ A c * (φ ^ j * b r)) + algebraMap ℂ A c * (φ ^ j * b r) := by
      abel
    rw [h_step_17688, hq]
    simp only [map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval φ), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_C,
      map_pow, aeval_X, mul_assoc]
  · intro s i h
    rw [Polynomial.coeff_add] at h
    by_cases h1 : (q s).coeff i = 0
    · rw [h1, zero_add] at h
      split_ifs at h with hs
      · subst hs
        rw [Polynomial.coeff_C_mul_X_pow] at h
        split_ifs at h with hi
        · subst hi; omega
        · exact absurd rfl h
      · exact absurd rfl h
    · exact (hw s i h1).le

theorem rep (N : ℕ) (y : A) (hy : ∀ n < -(N : ℤ), y.1.coeff n = 0) :
    ∃ q : Fin k → ℂ[X], y = ∑ r, aeval φ (q r) * b r ∧
      ∀ r i, (q r).coeff i ≠ 0 → k * i + m r ≤ N := by
  induction N generalizing y with
  | zero =>
    refine aux_lem_16882 hk φ hφ m b ℓ hb 0 (fun y' hy' => ⟨0, ?_, by simp⟩) y hy
    have : y'.1 = 0 := eq_zero_of_laurent_subalgebra_lem_2 hA y'.2 (by simpa using hy')
    simp [Subtype.ext_iff, this]
  | succ N ih =>
    refine aux_lem_16882 hk φ hφ m b ℓ hb (N + 1) (fun y' hy' => ?_) y hy
    obtain ⟨q, hq, hw⟩ := ih y' (fun n hn => hy' n (by push_cast; omega))
    exact ⟨q, hq, fun r i h => Nat.lt_succ_of_le (hw r i h)⟩

theorem aux_decl_293 (M : ℕ) (z : A) (hz : ∀ n < -(M : ℤ), z.1.coeff n = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : A →ₐ[ℂ] ℂ, 1 ≤ ‖x φ‖ →
      ‖x z‖ ≤ K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ M := by
  have hzb : ∀ r, ∀ n < -((M + m r : ℕ) : ℤ), (z * b r).1.coeff n = 0 := fun r n hn => by
    have := (aux_lem_3076 (⟨rfl, hz⟩ : AuxNs5705 z.1 (-(M : ℤ)) _) (hb r).2.2.1).2 n
      (by push_cast at hn; linarith)
    simpa only [Subalgebra.coe_mul] using this
  choose Q hQ hw using fun r => rep hA hk φ hφ m b ℓ hb (M + m r) (z * b r) (hzb r)
  obtain ⟨aux_sym_1323, aux_sym_1386, -⟩ := rep hA hk φ hφ m b ℓ hb 0 1 (fun n hn => by
    have hn' : n ≠ 0 := by omega
    simp [HahnSeries.coeff_one, hn'])
  set K : ℝ := ∑ r, ∑ s, ∑ i ∈ Finset.range ((Q r s).natDegree + 1), ‖(Q r s).coeff i‖
    with h_step_23840
  refine ⟨K, by positivity, fun x hx => ?_⟩
  set T := x φ with hT
  set L := ‖T‖ ^ ((k : ℝ)⁻¹) with hL
  have aux_sym_9303 : 1 ≤ L := Real.one_le_rpow hx (by positivity)
  have h_step_14704 : 0 < L := by linarith
  have h_step_48636 : L ^ k = ‖T‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne'
  have aux_sym_398 : ∀ p : ℂ[X], x (aeval φ p) = p.eval T := fun p => by
    rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
  have aux_sym_8036 : ∃ s, x (b s) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := congrArg x aux_sym_1386
    simp [map_sum, map_mul, aux_sym_398, h] at this
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨s0, hs0⟩ := Finite.exists_max fun s => ‖x (b s)‖ / L ^ m s
  have hpos : 0 < ‖x (b s0)‖ := by
    obtain ⟨s, hs⟩ := aux_sym_8036
    have h2 : 0 < ‖x (b s)‖ / L ^ m s := div_pos (norm_pos_iff.mpr hs) (pow_pos h_step_14704 _)
    exact (div_pos_iff_of_pos_right (pow_pos h_step_14704 _)).mp (lt_of_lt_of_le h2 (hs0 s))
  have h_step_9400 : ∀ s, ‖x (b s)‖ * L ^ m s0 ≤ ‖x (b s0)‖ * L ^ m s := fun s => by
    have := hs0 s
    rwa [div_le_div_iff₀ (pow_pos h_step_14704 _) (pow_pos h_step_14704 _)] at this
  have heq : x z * x (b s0) = ∑ s, (Q s0 s).eval T * x (b s) := by
    have := congrArg x (hQ s0)
    simpa [map_sum, map_mul, aux_sym_398] using this
  have h_step_12338 : ∀ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0 ≤
      (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) * L ^ (M + m s0) *
        ‖x (b s0)‖ := fun s => by
    have h_step_33668 : ‖(Q s0 s).eval T‖ ≤
        ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖ * ‖T‖ ^ i := by
      rw [Polynomial.eval_eq_sum_range]
      exact (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]))
    calc ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0
        = ‖(Q s0 s).eval T‖ * (‖x (b s)‖ * L ^ m s0) := by ring
      _ ≤ (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖ * ‖T‖ ^ i) *
            (‖x (b s0)‖ * L ^ m s) :=
          mul_le_mul h_step_33668 (h_step_9400 s) (by positivity) (by positivity)
      _ = ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1),
            ‖(Q s0 s).coeff i‖ * (‖T‖ ^ i * L ^ m s) * ‖x (b s0)‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1),
            ‖(Q s0 s).coeff i‖ * L ^ (M + m s0) * ‖x (b s0)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hc : (Q s0 s).coeff i = 0
          · simp [hc]
          · have hwi := hw s0 s i hc
            have h3 : ‖T‖ ^ i * L ^ m s ≤ L ^ (M + m s0) := by
              rw [← h_step_48636, ← pow_mul, ← pow_add]
              exact pow_le_pow_right₀ aux_sym_9303 hwi
            gcongr
      _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]
  have hsum : ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := by
    calc ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 = ‖∑ s, (Q s0 s).eval T * x (b s)‖ * L ^ m s0 := by
          rw [← heq, norm_mul]
      _ ≤ (∑ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖) * L ^ m s0 := by
          gcongr
          exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => norm_mul _ _))
      _ = ∑ s, ‖(Q s0 s).eval T‖ * ‖x (b s)‖ * L ^ m s0 := by rw [Finset.sum_mul]
      _ ≤ ∑ s, (∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) *
            L ^ (M + m s0) * ‖x (b s0)‖ := Finset.sum_le_sum fun s _ => h_step_12338 s
      _ = (∑ s, ∑ i ∈ Finset.range ((Q s0 s).natDegree + 1), ‖(Q s0 s).coeff i‖) *
            L ^ (M + m s0) * ‖x (b s0)‖ := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := by
          gcongr
          exact Finset.single_le_sum
            (f := fun r => ∑ s, ∑ i ∈ Finset.range ((Q r s).natDegree + 1), ‖(Q r s).coeff i‖)
            (fun r _ => by positivity) (Finset.mem_univ s0)
  have hfin : ‖x z‖ * (‖x (b s0)‖ * L ^ m s0) ≤ K * L ^ M * (‖x (b s0)‖ * L ^ m s0) := by
    calc ‖x z‖ * (‖x (b s0)‖ * L ^ m s0) = ‖x z‖ * ‖x (b s0)‖ * L ^ m s0 := by ring
      _ ≤ K * L ^ (M + m s0) * ‖x (b s0)‖ := hsum
      _ = K * L ^ M * (‖x (b s0)‖ * L ^ m s0) := by rw [pow_add]; ring
  exact le_of_mul_le_mul_right hfin (by positivity)

end

end AuxNs1341

namespace AuxNs1341

theorem aux_decl_21 : AuxNs290 := by
  intro A γ k n φ a hA hk hφ ha hn
  have h_step_51650 : AuxNs5705 φ.1 (-(k : ℤ)) 1 := ⟨hφ.1, hφ.2⟩
  obtain ⟨m, b, ℓ, hb⟩ := complex_ne_zero_of_laurent_subalgebra_lem hA hk
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  set α := a.1.coeff (-(n : ℤ)) with h_step_15877
  have aux_sym_8854 : AuxNs5705 a.1 (-(n : ℤ)) α :=
    ⟨rfl, fun n' hn' => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hn]; exact hn')⟩
  have hα : α ≠ 0 := by
    rw [h_step_15877, ← hn]
    exact fun h => ha0 (HahnSeries.coeff_order_eq_zero.mp h)
  have h_step_26521 : 0 < ‖α‖ := norm_pos_iff.mpr hα
  obtain ⟨aux_sym_5717, h_step_21801, h_step_52409⟩ := aux_decl_293 hA hk φ h_step_51650 m b ℓ hb n a aux_sym_8854.2
  set z : A := a ^ k - algebraMap ℂ A (α ^ k) * φ ^ n with h_step_4499
  obtain ⟨N, hN⟩ : ∃ N, n * k = N := ⟨_, rfl⟩
  have h_step_8231 : AuxNs5705 z.1 (-(N : ℤ)) 0 := by
    have h1 := aux_lem_8604 aux_sym_8854 k
    have h2 := aux_lem_3076 (laurent_alg_hom_lem (α ^ k)) (aux_lem_8604 h_step_51650 n)
    rw [one_pow, mul_one, zero_add] at h2
    have e1 : ((k : ℤ) * -(n : ℤ)) = -(N : ℤ) := by rw [← hN]; push_cast; ring
    have e2 : ((n : ℤ) * -(k : ℤ)) = -(N : ℤ) := by rw [← hN]; push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    have h3 := of_laurent_complex_lem_9 h1 h2
    rw [sub_self] at h3
    simpa only [h_step_4499, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap] using h3
  obtain ⟨aux_sym_3214, h_step_9371, h_step_47719⟩ : ∃ aux_sym_3214 : ℝ, 0 ≤ aux_sym_3214 ∧ ∀ x : A →ₐ[ℂ] ℂ, 1 ≤ ‖x φ‖ →
      ‖x z‖ * ‖x φ‖ ^ ((k : ℝ)⁻¹) ≤ aux_sym_3214 * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · refine ⟨0, le_rfl, fun x _ => ?_⟩
      have h_step_18726 : z = 0 := Subtype.ext (eq_zero_of_laurent_subalgebra_lem_2 hA z.2 (fun i hi => by
        rcases hi.lt_or_eq with hi | hi
        · exact h_step_8231.2 i (by rw [h0]; simpa using hi)
        · rw [hi, ← h_step_8231.1, h0]; simp))
      rw [h_step_18726, map_zero, norm_zero]
      simp
    · obtain ⟨K, hK0, hK⟩ := aux_decl_293 hA hk φ h_step_51650 m b ℓ hb (N - 1) z (fun i hi => by
        rcases (show i < -(N : ℤ) ∨ i = -(N : ℤ) by omega) with h | h
        · exact h_step_8231.2 i h
        · rw [h]; exact h_step_8231.1)
      refine ⟨K, hK0, fun x hx => ?_⟩
      have aux_sym_9303 : 0 ≤ ‖x φ‖ ^ ((k : ℝ)⁻¹) := by positivity
      calc ‖x z‖ * ‖x φ‖ ^ ((k : ℝ)⁻¹)
          ≤ K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ (N - 1) * ‖x φ‖ ^ ((k : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (hK x hx) aux_sym_9303
        _ = K * (‖x φ‖ ^ ((k : ℝ)⁻¹)) ^ N := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h0]
  set c : ℝ := min (1 / (aux_sym_5717 + 1) ^ k) (‖α‖ ^ k / 2) with h_step_47321
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  set h_step_43083 : ℝ := max 1 (2 * aux_sym_3214 / ‖α‖ ^ k) with h_step_29646
  refine ⟨c, hc, h_step_43083 ^ k, fun x hx => ?_⟩
  have h_step_14704 : 1 ≤ h_step_43083 := le_max_left _ _
  have hR : 1 ≤ ‖x φ‖ := le_trans (one_le_pow₀ h_step_14704) hx.le
  set L := ‖x φ‖ ^ ((k : ℝ)⁻¹) with hL
  have h_step_48636 : L ^ k = ‖x φ‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne'
  have h_step_49476 : h_step_43083 < L := by
    by_contra h
    rw [not_lt] at h
    have : L ^ k ≤ h_step_43083 ^ k := pow_le_pow_left₀ (by positivity) h k
    linarith
  have h_step_25146 : 0 < L := by linarith
  have h_step_48407 : L ^ N = ‖x φ‖ ^ n := by rw [← hN, mul_comm, pow_mul, h_step_48636]
  have aux_sym_10764 : ‖x a‖ ^ k ≤ (aux_sym_5717 + 1) ^ k * ‖x φ‖ ^ n := by
    have h2 : ‖x a‖ ≤ (aux_sym_5717 + 1) * L ^ n :=
      (h_step_52409 x hR).trans (by gcongr; linarith)
    calc ‖x a‖ ^ k ≤ ((aux_sym_5717 + 1) * L ^ n) ^ k := pow_le_pow_left₀ (norm_nonneg _) h2 k
      _ = (aux_sym_5717 + 1) ^ k * ‖x φ‖ ^ n := by rw [mul_pow, ← pow_mul, ← h_step_48407, ← hN]
  have hz := h_step_47719 x hR
  have hxz : x z = x a ^ k - α ^ k * x φ ^ n := by simp [h_step_4499]
  rw [hxz, h_step_48407] at hz
  have hz2 : ‖x a ^ k - α ^ k * x φ ^ n‖ ≤ ‖α‖ ^ k / 2 * ‖x φ‖ ^ n := by
    have h_step_33034 : aux_sym_3214 ≤ ‖α‖ ^ k / 2 * L := by
      have h4 : 2 * aux_sym_3214 / ‖α‖ ^ k < L := lt_of_le_of_lt (le_max_right _ _) h_step_49476
      rw [div_lt_iff₀ (by positivity)] at h4
      linarith
    have h5 : ‖x a ^ k - α ^ k * x φ ^ n‖ * L ≤ (‖α‖ ^ k / 2 * ‖x φ‖ ^ n) * L := by
      calc _ ≤ aux_sym_3214 * ‖x φ‖ ^ n := hz
        _ ≤ (‖α‖ ^ k / 2 * L) * ‖x φ‖ ^ n := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 h_step_25146
  have aux_sym_8976 : ‖α‖ ^ k / 2 * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k := by
    have h1 : ‖α ^ k * x φ ^ n‖ ≤ ‖x a ^ k‖ + ‖x a ^ k - α ^ k * x φ ^ n‖ := by
      calc ‖α ^ k * x φ ^ n‖ = ‖x a ^ k - (x a ^ k - α ^ k * x φ ^ n)‖ := by
            congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, norm_pow, norm_pow, norm_pow] at h1
    linarith
  refine ⟨?_, ?_⟩
  · calc c * ‖x φ‖ ^ n ≤ ‖α‖ ^ k / 2 * ‖x φ‖ ^ n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := aux_sym_8976
  · calc c * ‖x a‖ ^ k ≤ 1 / (aux_sym_5717 + 1) ^ k * ((aux_sym_5717 + 1) ^ k * ‖x φ‖ ^ n) :=
          mul_le_mul (min_le_left _ _) aux_sym_10764 (by positivity) (by positivity)
      _ = ‖x φ‖ ^ n := by field_simp

end AuxNs1341

theorem AuxNs1341 : auxDef_6111 := by
  exact fun _ => _root_.aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs1341.aux_decl_21

end aux_sym_5167.aux_sym_7962.aux_sym_3661
