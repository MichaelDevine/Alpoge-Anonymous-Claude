module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurableMeasureExp12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureExpNs11

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_9044 {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (aux_sym_1068 : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu aux_sym_1068

theorem aux_lem_20532 {ω : AuxNs26} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.AuxNs397 Y ζ) (hζ : ζ ≤ ζ') : ω.AuxNs397 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem aux_le_lem_5434 (sc : AuxStruct286) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2

theorem exp_le_lem_131 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem nnreal_le_lem_55 (hS : expNnrealDef_4) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : AuxStruct286, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ AuxNs1240 cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.AuxNs3805 sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := nnreal_le_lem_34 hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_7475 : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_45858 : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_8279 : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_39626 : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_2424 : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have aux_sym_514 : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR h_step_32086 => ?_⟩
  obtain ⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, hlo, hΛ, hfl, h_step_12496, h_step_33477⟩ := hR
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_40926 := aux_le_lem_5434 sc
  have h_step_44954 : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans h_step_40926
  have h_step_40752 : 1 ≤ sc.Y := (one_le_pow₀ h_step_17974).trans h_step_44954
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_29079 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos h_step_33655 _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.log_fld_46
  have h_step_20093 : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ h_step_40752 (by have := sc.aux_sym_1418; omega)).trans h_step_29079
  have h_step_24654 : sc.T ≤ sc.T ^ N := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_44504 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ aux_sym_9572 h_step_7475
  have h_step_13241 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953) _
  have h_step_47583 : sc.T ^ N ≤ sc.G := h_step_44504.trans (h_step_13241.trans h_step_32086)
  have h_step_2320 : 0 < sc.T ^ N := pow_pos aux_sym_4786 N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos h_step_2320 cF)
  have h_step_289 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ h_step_2320 (le_self_pow₀ (one_le_pow₀ aux_sym_9572) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hcM)
  have h_step_14050 : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_45858)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) h_step_14050 4)
  have h_step_46660 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381]
    refine le_trans ?_ sc.fld_1990
    exact pow_le_pow_left₀ (div_nonneg h_step_41509 he0.le) (div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 hee) 20
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46.trans h_step_24654,
      aux_sym_5686 := sc.aux_sym_5686.trans h_step_24654, aux_sym_10381 := h_step_47583, aux_sym_1729 := he0, aux_sym_2272 := h_step_289, aux_sym_3445 := sc.aux_sym_3445,
      fld_2523 := hτ', fld_1990 := h_step_46660 }
  have aux_sym_10464 : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have h_step_3905 : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_52089 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.AuxNs397 ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine aux_lem_20532 h_step_12496 (inv_anti₀ (pow_pos (pow_pos aux_sym_4786 _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ aux_sym_9572 hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, h_step_37521⟩, hK.trans h_step_24654, h_step_27655.trans h_step_24654, ?_, ?_, ?_, hfl, ?_, h_step_33477⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [aux_sym_10464]
      exact (pow_le_pow_right₀ aux_sym_9572 hcM).trans h_step_49283
    · exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hN1 hcM).trans hlo
    · exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hN1 hcM).trans hΛ
    · show sc.ω.AuxNs397 ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [aux_sym_10464, ← pow_one (sc.T ^ (N * cF))]
      exact h_step_52089 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have h_step_28230 : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hN1 h_step_8279).trans h_step_44954
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) h_step_28230 _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ h_step_40752 (by have := sc.aux_sym_1418; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) h_step_29079 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul h_step_29079 hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have h_step_6493 : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) aux_sym_9572) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ h_step_17974 aux_sym_514
        _ ≤ Real.exp sc.T := h_step_44954.trans h_step_20093
    have h_step_8540 := exp_le_lem_131 (by linarith) h_step_6493
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.aux_sym_5686]
    have h_step_4308 : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 h_step_8540 (by linarith) h_step_4308) le_rfl h_step_4308 (mul_nonneg h_step_4308 h_step_4308)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst h_step_41141 hle h_step_18382 h_step_6071
    have hW : aux_sym_4585 cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans h_step_3905, h_step_27655.trans h_step_3905, ?_, ?_, ?_, hfl, ?_, h_step_33477⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ aux_sym_9572 h_step_39626).trans h_step_49283
      · exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hM1 h_step_39626).trans hlo
      · exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hM1 h_step_39626).trans hΛ
      · exact h_step_52089 cH h_step_39626
    have h_step_20148 : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (aux_le_lem_9044 h_step_10953 aux_sym_9572 hM1 h_step_39626).trans h_step_32086
    have h_step_8829 : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have h_step_52904 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
      have h_step_26057 : sc.e / sc.T ≤ sc.e := div_le_self sc.aux_sym_1729.le aux_sym_9572
      have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
        _ ≤ sc.e / sc.T := pow_le_of_le_one h_step_52904 (h_step_26057.trans he1) (by norm_num)
        _ ≤ sc.e := h_step_26057
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_39626)
    have aux_sym_903 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (aux_le_lem_9044 h_step_10953 aux_sym_9572 hM1 h_step_2424).trans (h_step_44954.trans h_step_20093)
      have hx := exp_le_lem_131 (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul h_step_29079 hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := h_step_18382
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine h_step_6071.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.aux_sym_5686]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ aux_sym_9572 hN
    have h_step_23329 : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ aux_sym_9572 hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [aux_sym_10464]
    exact hH w sc' g (sc.T ^ (N * cF)) h_step_23329 hinv hW h_step_20148 h_step_8829 h_step_37521 a Q₂ hst h_step_41141 hle aux_sym_903 hQ

end aux_sym_10207.AuxNs204.MeasureExpNs11
