import Proofs.Scheme.MeasureIntegralScheme3

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace AuxNs2102

theorem aux_lem_421 {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem kaehler_prod_lem {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    InLogLatticeInternal O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end AuxNs2102

theorem aux_lem_21031 : auxDef_684 := by
  intro C h_step_47298 h_step_18265 h_step_5197 h_step_28906 aux_sym_9179 hLog h_step_33213 h_step_29718 hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have aux_sym_9233 : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, h_step_14735⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := h_step_14735 ▸ div_pos hδ hg'
  have h_step_26777 : (g : ℝ) * ε = δ := by rw [h_step_14735]; field_simp
  obtain ⟨aux_sym_8497, h_step_43722, h_step_27782⟩ := h_step_28906 ε hε
  obtain ⟨d, h_step_14440⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [h_step_14440]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, h_step_7547⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [h_step_7547, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, h_step_18648⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * aux_sym_8497) :=
    ⟨_, rfl⟩
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have aux_sym_6640 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have aux_sym_6142 : k ≠ 0 := by rintro rfl; norm_num at aux_sym_6640
  obtain ⟨T, h_step_53689⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have h_step_50299 : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [h_step_53689]; linarith
  set t : ℕ := 2 ^ k with h_step_40009
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, h_step_52168⟩ := hPow K t g ht
  obtain ⟨S, hS, h_step_53826⟩ := h_step_29718 K (2 * (16 * t - 1)) (by omega)
  have h_step_34552 : ∀ w ∉ S, A.algHomDef_122 w := fun w hw =>
    h_step_52168 w fun hm => hS w hw (AuxNs2102.aux_lem_421 w.asIdeal w.isPrime aux_sym_6142 hm)
  obtain ⟨-, m0, -, -⟩ := h_step_18265 K A
  obtain ⟨m, h_step_54988, aux_sym_2239, h_step_43019⟩ := aux_sym_9179 K A.auxDef_212 A.dim t x y
    (fun j => (m0.coord j : A.auxDef_212)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, h_step_49860⟩ : ∃ V : ℝ, V = (2 * (aux_sym_8497 * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have h_step_41314 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (aux_sym_8497 * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos h_step_43722 (Real.rpow_pos_of_pos h_step_41314 _))
  have hV : 0 < V := h_step_49860 ▸ pow_pos hbase _
  have h_step_46993 : (2 * ENNReal.ofReal (aux_sym_8497 * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [h_step_49860, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have h_step_4221 : ∀ s, m.integralRingHomAlgHomDef s ≤ ENNReal.ofReal V := by
    intro s
    rw [← h_step_46993]
    refine (h_step_43019 s).2.trans ?_
    gcongr
    exact h_step_27782 t ht
  have hreg : m.AuxNs315 := fun s =>
    ⟨(h_step_43019 s).1, lt_of_le_of_lt (h_step_4221 s) ENNReal.ofReal_lt_top⟩
  have aux_sym_5417 : ∀ O : ValuationSubring A.auxDef_212,
      InLogLatticeInternal O 1 (m.kaehlerAlgHomCoeffDef K A.auxDef_212) := by
    intro O
    simp only [AuxNs1953.kaehlerAlgHomCoeffDef, Algebra.algebraMap_self_apply, h_step_54988, aux_sym_2239]
    exact AuxNs2102.kaehler_prod_lem O _ _ fun i =>
      hLog K A.auxDef_212 O t (x i) (y i) (hgen.1 i)
  have hab := h_step_33213 K A.auxDef_212 A.dim m V hV h_step_4221 aux_sym_5417
  obtain ⟨h, hh, h_step_212⟩ := h_step_5197 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [h_step_14440]; exact_mod_cast hab
  have aux_sym_8976 : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have aux_sym_8036 : (aux_sym_5639 m).Nonempty := ⟨_, h_step_47298 0 K A S h_step_34552 m hreg⟩
  have hst : h ≤ numberFieldDef_118 m := le_csInf aux_sym_8036 fun H hH => h_step_212 H hH
  refine ⟨A, S, m, hdim, h_step_34552, hreg, ?_⟩
  rw [← h_step_14440, ← h_step_7547]
  rw [← h_step_14440] at h_step_53826
  set aux_sym_4990 := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with h_step_52683
  have h_step_52324 : 0 ≤ aux_sym_4990 := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_step_27978 : Real.log t = T := by
    rw [h_step_53689, h_step_40009, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) h_step_41314.ne', h_step_27978]
  have h_step_27681 : Real.log V = g * (Real.log (2 * aux_sym_8497) + (ε - 1) * T) := by
    rw [h_step_49860, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos h_step_43722
      (Real.rpow_pos_of_pos h_step_41314 _))), Real.log_mul h_step_43722.ne' (Real.rpow_pos_of_pos h_step_41314 _).ne',
      Real.log_rpow h_step_41314, h_step_27978, Real.log_mul two_ne_zero h_step_43722.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * aux_sym_8497) := by
    rw [h_step_27681]
    linear_combination (-T) * h_step_52427 + (-T / 2) * h_step_26777
  have h_step_54353 : 0 ≤ (aux_sym_4990 + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : aux_sym_4990 / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (aux_sym_4990 + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((aux_sym_4990 + D) / d) ≤ a' * ((aux_sym_4990 + D) / d) := mul_le_mul_of_nonneg_right aux_sym_9233 h_step_54353
  have h2 : a' * ((aux_sym_4990 + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * aux_sym_8497) := by
    rw [h_step_18648]; ring
  linarith

end aux_sym_5167.aux_sym_6953.aux_sym_8254
