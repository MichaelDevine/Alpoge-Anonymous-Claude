module

public import Proofs.Measure.MeasurePrimeEventuallyLe6
import Proofs.Measure.MeasureIntegralFilterIff2
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_decl_646 aux_sym_740 IsRat AuxNs6603 aux_eq_lem_4943 aux_lem_11125)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_9460 det_lem_46 eventually_dist_le_lem_6 aux_sym_27 aux_lem_20003 aux_eq_lem_3563)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_19495)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.IsRat
export _root_.aux_sym_4249.aux_sym_1256.IsRat (aux_sym_2728)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.IsRat
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (aux_sym_1530)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020
section Data
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}
def detDef_7 (hc : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) : aux_sym_10033.AuxStruct29 M 3 where
  g v := aux_sym_10033.aux_sym_439 (((aux_sym_1186 v : ℤ) : K) : OnePoint K)
  det _ := det_lem_46 _
  aux_sym_6434 := aux_lem_11125 hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ}
theorem aux_eq_lem_16160 : (detDef_7 hc z ρ h).aux_sym_5734 = 3 * ρ := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_7]
def matrixDef_90 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(aux_sym_1186 v : ℤ); 0, 1]
theorem aux_eq_lem_286 (v : Fin 3) : (detDef_7 hc z ρ h).g v = aux_sym_9362 K (matrixDef_90 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [detDef_7, matrixDef_90, aux_eq_lem_9460, aux_sym_9362]
theorem aux_le_lem_5720 (v : Fin 3) : aux_sym_109 (matrixDef_90 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_90, aux_sym_1186]
theorem aux_ne_zero_lem_476 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem aux_lem_20901 (aux_sym_10106 : ∀ v, ((6 - aux_sym_1186 v : ℤ) : K) ≠ 0) :
    (detDef_7 hc z ρ h).aux_sym_10349 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨aux_ne_zero_lem_476, fun v => by simpa [aux_sym_10033.AuxStruct29.aux_sym_378, detDef_7, aux_eq_lem_9460, sub_eq_add_neg] using aux_sym_10106 v⟩
theorem aux_lem_5951 {y : M.F} (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_740 y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem sum_le_lem_440 [Infinite K] (hM : M.aux_sym_127 = 1) {p : K × K} (hp : p ≠ 0) :
    aux_sym_2804 ((detDef_7 hc z ρ h).aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (z v) := by
  have aux_sym_5521 : aux_sym_10033.AuxNs2652 (0 : M.F) 0 :=
    ⟨fun a => by simp [aux_sym_6440.aux_sym_8603, Int.ceil_le], by simp [aux_sym_6440.aux_sym_8603],
      by simp [aux_sym_6440.aux_sym_8603]⟩
  let D₀ : aux_sym_10033.AuxStruct29 M 3 := { detDef_7 hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => aux_sym_5521 }
  obtain ⟨e, top, bot⟩ : aux_sym_10033.AuxNs2652 (D₀.aux_sym_228.aux_sym_347 p) 0 := by
    simpa [aux_sym_10033.AuxStruct29.aux_sym_5734, D₀] using D₀.aux_lem_3719 hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.aux_sym_228.aux_sym_347 p = 0 := aux_sym_6440.ext <| funext fun a => by
    rw [aux_sym_6440.aux_sym_8603]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.aux_sym_228.aux_sym_347 p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.aux_sym_228.aux_sym_347 p).anti one)
  have aux_sym_10973 := aux_sym_10033.dist_sum_le_lem_20 (detDef_7 hc z ρ h) D₀ rfl p hp
  rw [zero] at aux_sym_10973
  simpa [aux_sym_2804, D₀, detDef_7] using aux_sym_10973
end Data
theorem dist_eq_lem_154 {L : Type*} [aux_sym_7861 L] (hL : aux_sym_127 L = 1) (x : aux_sym_6440 L) :
    dist x.aux_sym_2728 x = |x.aux_sym_181| := by
  have sq := aux_sym_6440.dist_eq_lem_100 hL x.aux_sym_2728 x
  rw [aux_sym_6440.aux_eq_lem_9342 hL, dist_self, aux_sym_6440.aux_eq_zero_lem_991 hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}
theorem aux_eq_lem_12875 (P) (y : A.M.F) : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, (aux_eq_lem_3563 P y).1]; rfl
theorem aux_injective_lem_215 : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [aux_sym_1186] at e
theorem aux_ne_zero_lem_42 (v : Fin 3) : ((6 - aux_sym_1186 v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [aux_sym_1186]
theorem aux_ne_zero_lem_640 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - aux_sym_1186 v : ℤ) : aux_sym_7243 P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7243 P) P.1]
  have pos : (0 : ℤ) < 6 - aux_sym_1186 v := by fin_cases v <;> simp [aux_sym_1186]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def auxDef_7696 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v)) :
    aux_sym_279.AuxNs3693 A 3 :=
  ⟨detDef_7 aux_injective_lem_215 z ρ h, matrixDef_90, aux_eq_lem_286, fun v => by simp [matrixDef_90], fin, 3, aux_le_lem_5720⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v))
theorem aux_eq_lem_12216 : (auxDef_7696 z ρ h fin).aux_sym_5734 = 3 * ρ := aux_eq_lem_16160 (hc := aux_injective_lem_215)
theorem aux_lem_24425 : (auxDef_7696 z ρ h fin).aux_sym_10349 (aux_sym_154 (6, 1)) := aux_lem_20901 (hc := aux_injective_lem_215) aux_ne_zero_lem_42
theorem sum_le_lem_455 : aux_sym_740 ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) (3 * ρ : ℕ) ∧
    ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_181 = ∑ v, (z v).aux_sym_181 ∧
    aux_sym_2804 ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) ≤ ∑ v, aux_sym_2804 (z v) := by
  have off := aux_lem_24425 h fin
  rw [← (auxDef_7696 z ρ h fin).aux_eq_lem_13012 off]
  have range := aux_lem_5951 ((auxDef_7696 z ρ h fin).aux_lem_3719 off.1)
  rw [aux_eq_lem_12216] at range
  exact ⟨range, (auxDef_7696 z ρ h fin).sum_eq_lem_765 off.1, sum_le_lem_440 (hc := aux_injective_lem_215) A.mass off.1⟩
end Exact
theorem sum_le_lem_391 (hA : aux_decl_646 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ)
    (fin : ∀ v, A.AuxNs1526 (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.fld_2069 (auxDef_7696 z ρ h fin) (6, 1) isCoprime_one_right (aux_lem_24425 h fin)
  have H : ((auxDef_7696 z ρ h fin).H : ℝ) = 3 := by simp [auxDef_7696]
  rw [H, aux_eq_lem_12216, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have aux_sym_6523 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have aux_sym_1252 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have aux_sym_9222 := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have aux_sym_9445 : ∑ v, d.D ((auxDef_7696 z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem aux_injective_lem_28 (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((aux_sym_1186 i : ℤ) : aux_sym_7243 P) := fun i j e => by
  have d : ((aux_sym_1186 i - aux_sym_1186 j : ℤ) : aux_sym_7243 P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (aux_sym_7243 P) P.1] at d
  have b : ∀ i, aux_sym_1186 i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective aux_sym_1186) (by omega)
theorem zmod_exists_lem_3 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v)) :
    ∃ E' : aux_sym_10033.AuxStruct29 (A.res P).M 3, (auxDef_7696 z ρ h fin).AuxNs3959 P E' ∧
      E'.aux_sym_10349 ((6 : ℤ), (1 : ℤ)) ∧ E'.aux_sym_347 ((6 : ℤ), (1 : ℤ)) =
        aux_sym_5944 (K := AlgebraicClosure (ZMod P)) P (fun v => (aux_sym_1186 v : ℤ))
          (fun v => A.auxDef_6224 P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := aux_injective_lem_28 P hP
  have int : ∀ v, aux_sym_10033.AuxNs2652 (A.auxDef_6224 P (z v)) ρ := fun v =>
    have r := (aux_lem_19495 P (δ := 0)).1 (aux_lem_5951 (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := aux_lem_20901 (hc := hc) (z := fun v => A.auxDef_6224 P (z v)) (h := int) (aux_ne_zero_lem_640 P hP)
  refine ⟨detDef_7 hc _ ρ int, ⟨aux_eq_lem_286, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ off, Int.cast_one]
  exact (aux_eq_lem_16577 P hc (A.res P).mass (detDef_7 hc _ ρ int) (fun v => rfl) 6).symm
theorem eventually_le_lem_58 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_lem_14 7] with s aux_sym_5952 p
  exact_mod_cast (aux_sym_5952.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem zmod_eventually_le_lem_7 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 6 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [eventually_dist_le_lem_6 hA h₀ (c + 1), eventually_le_lem_58 h₀, eventually_le_lem_19 ((6 + 6 * C) * 12 ^ 3 + 100),
    eventually_le_lem_14 2, eventually_lt_lem_7] with s fib aux_sym_650 hl aux_sym_5952 ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have aux_sym_9593 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have aux_sym_7579 : 0 ≤ R := (hy 0).range.aux_le_lem_111 (aux_eq_lem_4943 A)
  have aux_sym_1450 : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have h_step_27419 : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one aux_sym_7579]
  generalize ⌈R⌉₊ + 2 = ρ at aux_sym_1450 h_step_27419
  choose z aux_sym_403 aux_sym_7331 aux_sym_1382 nz h_step_29560 using fun v => (hy v).aux_decl_82 hA one_pos aux_sym_1450
  have int : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ := fun v =>
    ⟨fun a => by simpa using (aux_sym_7331 v).1 a, (aux_sym_7331 v).2.1, (aux_sym_7331 v).2.2 _ (by linarith)⟩
  obtain ⟨aux_sym_4391, mean, aux_sym_1607⟩ := sum_le_lem_455 int aux_sym_403
  set F := (auxDef_7696 z ρ int aux_sym_403).aux_sym_347 (aux_sym_154 (6, 1)) with hF
  have h_step_10677 : |F.aux_sym_181| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).aux_sym_181 (z 1).aux_sym_181 (z 2).aux_sym_181, h_step_29560 0, h_step_29560 1, h_step_29560 2]
  have h_step_47767 : ∀ v, aux_sym_2804 (z v) ≤ aux_sym_2804 (y v) + 2 := fun v => by
    unfold aux_sym_2804; linarith [nz v, dist_triangle (z v) (y v) 0]
  have h_step_37055 := sum_le_lem_391 hA int aux_sym_403 (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have aux_sym_7269 : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((auxDef_7696 z ρ int aux_sym_403).H : ℝ) = 3 := by simp [auxDef_7696]
  have aux_sym_1167 := fib (auxDef_7696 z ρ int aux_sym_403) (by rw [aux_eq_lem_12216]; push_cast; linarith)
    (by rw [H, aux_eq_lem_12216]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [aux_sym_1382 0, aux_sym_1382 1, aux_sym_1382 2, pow_le_pow_left₀ (by norm_num) aux_sym_5952 3])
  refine ⟨F.aux_sym_2728, (IsRat.aux_sym_2728 hA (aux_sym_279.aux_lem_29929 _ aux_sym_403 _) aux_sym_4391).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at h_step_37055; linarith [aux_sym_1382 0, aux_sym_1382 1, aux_sym_1382 2]), ?_,
    aux_sym_1167.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at aux_sym_1607 ⊢
    linarith [h_step_47767 0, h_step_47767 1, h_step_47767 2, aux_sym_6440.aux_le_lem_2853 (aux_eq_lem_4943 A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := zmod_exists_lem_3 p.1 (aux_sym_650 p) int aux_sym_403
  have aux_sym_3679 : dist (A.auxDef_6224 p.1 F) (E'.aux_sym_347 ((6 : ℤ), (1 : ℤ))) ≤ s.aux_sym_1530 (c + 1) := hp E' red (6, 1) off
  have aux_sym_10973 := dist_sum_le_lem_22 p.1 (aux_injective_lem_28 p.1 (aux_sym_650 p)) (fun v => A.auxDef_6224 p.1 (z v)) yb 6
  have aux_sym_7755 := dist_eq_lem_154 (show aux_sym_127 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.auxDef_6224 p.1 F)
  rw [(aux_eq_lem_3563 p.1 F).1] at aux_sym_7755
  rw [eq] at aux_sym_3679
  have aux_sym_9805 : ∀ v, dist (A.auxDef_6224 p.1 (z v)) (yb v) ≤ dist (A.auxDef_6224 p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.auxDef_6224 p.1 (z v)) (A.auxDef_6224 p.1 (y v)) (yb v), aux_lem_20003 p.1 (z v) (y v),
      nz v]
  have ti1 : s.aux_sym_1530 (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.aux_sym_1530])
  rw [aux_eq_lem_12875, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at aux_sym_10973
  linarith [dist_triangle4 (A.auxDef_6224 p.1 F).aux_sym_2728 (A.auxDef_6224 p.1 F) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (aux_sym_1186 v : ℤ)) (fun v => A.auxDef_6224 p.1 (z v)) 6)
    (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6), aux_sym_9805 0, aux_sym_9805 1, aux_sym_9805 2]
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
