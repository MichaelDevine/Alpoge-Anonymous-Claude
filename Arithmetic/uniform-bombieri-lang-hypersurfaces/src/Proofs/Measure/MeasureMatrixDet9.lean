module

public import Proofs.Measure.MeasurePrimeEventuallyLe
import Proofs.Measure.MeasureIntegralFilterIff
import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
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

variable {hc : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ}
theorem aux_eq_lem_16160 : (detDef_7 hc z ρ h).aux_sym_5734 = 3 * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, detDef_7]
def matrixDef_90 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(aux_sym_1186 v : ℤ); 0, 1]
theorem aux_eq_lem_286 (v : Fin 3) : (detDef_7 hc z ρ h).g v = aux_sym_9362 K (matrixDef_90 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [detDef_7, aux_eq_lem_9460, matrixDef_90]
theorem aux_le_lem_5720 (v : Fin 3) : aux_sym_109 (matrixDef_90 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_90, aux_sym_1186]
theorem aux_ne_zero_lem_476 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem aux_lem_20901 (aux_sym_10106 : ∀ v, ((6 - aux_sym_1186 v : ℤ) : K) ≠ 0) : (detDef_7 hc z ρ h).aux_sym_10349 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨aux_ne_zero_lem_476, fun v => by simpa [aux_sym_10033.AuxStruct29.aux_sym_378, detDef_7, aux_eq_lem_9460, sub_eq_add_neg] using aux_sym_10106 v⟩
theorem aux_lem_5951 {y : M.F} (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_740 y ρ := (aux_iff_lem_984.2 h).2

theorem sum_le_lem_440 [Infinite K] (hM : M.aux_sym_127 = 1) {p : K × K} (hp : p ≠ 0) :
    aux_sym_2804 ((detDef_7 hc z ρ h).aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (z v) := by
  let D₀ := detDef_7 hc (fun _ => (0 : M.F)) 0 fun _ => aux_sym_10033.AuxNs2652.aux_sym_256
  have zero : aux_sym_2804 (D₀.aux_sym_228.aux_sym_347 p) ≤ 0 := by
    have := ((aux_lem_5951 (D₀.aux_lem_3719 hp)).aux_sym_9458 hM).1
    rwa [aux_eq_lem_16160, mul_zero, Nat.cast_zero] at this
  have h4 := aux_sym_10033.dist_sum_le_lem_20 (detDef_7 hc z ρ h) D₀ rfl p hp
  rwa [aux_iff_lem_479.1 (zero.antisymm (aux_sym_6881 _))] at h4
end Data

theorem dist_eq_lem_154 {L : Type*} [aux_sym_7861 L] (hL : aux_sym_127 L = 1) (x : aux_sym_6440 L) : dist x.aux_sym_2728 x = |x.aux_sym_181| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), aux_sym_6440.dist_eq_lem_100 hL, aux_sym_6440.aux_eq_lem_9342 hL, aux_sym_6440.aux_eq_zero_lem_991 hL, sq_abs]
  simp

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

theorem aux_eq_lem_12875 (P) (y : A.M.F) : A.auxDef_6224 P y.aux_sym_2728 = (A.auxDef_6224 P y).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_279.aux_eq_lem_16622, aux_sym_279.aux_eq_lem_3563]

theorem aux_injective_lem_215 : Function.Injective fun i => ((aux_sym_1186 i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_1186]
theorem aux_ne_zero_lem_42 (v : Fin 3) : ((6 - aux_sym_1186 v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [aux_sym_1186]
theorem aux_ne_zero_lem_640 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - aux_sym_1186 v : ℤ) : aux_sym_7243 P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [aux_sym_1186] <;> omega

def auxDef_7696 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v)) : aux_sym_279.AuxNs3693 A 3 :=
  ⟨detDef_7 aux_injective_lem_215 z ρ h, matrixDef_90, aux_eq_lem_286, fun v => by simp [matrixDef_90], fin, 3, aux_le_lem_5720⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v))
theorem aux_eq_lem_12216 : (auxDef_7696 z ρ h fin).aux_sym_5734 = 3 * ρ := aux_eq_lem_16160 (hc := aux_injective_lem_215)
theorem aux_lem_24425 : (auxDef_7696 z ρ h fin).aux_sym_10349 (aux_sym_154 (6, 1)) := aux_lem_20901 (hc := aux_injective_lem_215) aux_ne_zero_lem_42
theorem sum_le_lem_455 : aux_sym_740 ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) (3 * ρ : ℕ) ∧
    ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_181 = ∑ v, (z v).aux_sym_181 ∧
    aux_sym_2804 ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) ≤ ∑ v, aux_sym_2804 (z v) := by
  have off := aux_lem_24425 h fin
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ off, ← aux_eq_lem_12216 h fin]
  exact ⟨aux_lem_5951 (aux_sym_10033.AuxStruct29.aux_lem_3719 _ off.1), aux_sym_10033.AuxStruct29.sum_eq_lem_765 _ off.1,
    sum_le_lem_440 (hc := aux_injective_lem_215) A.mass off.1⟩
end Exact

theorem sum_le_lem_391 (hA : aux_decl_646 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ) (fin : ∀ v, A.AuxNs1526 (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((auxDef_7696 z ρ h fin).aux_sym_347 (aux_sym_154 (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have aux_sym_849 := hA.fld_2069 (auxDef_7696 z ρ h fin) (6, 1) isCoprime_one_right (aux_lem_24425 h fin)
  have hC := hA.nonneg
  have h_step_2560 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [aux_eq_lem_12216] at aux_sym_849
  refine aux_sym_849.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left h_step_2560 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem zmod_exists_lem_3 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ)
    (fin : ∀ v, A.AuxNs1526 (z v)) : ∃ E' : aux_sym_10033.AuxStruct29 (A.res P).M 3, (auxDef_7696 z ρ h fin).AuxNs3959 P E' ∧
      E'.aux_sym_10349 ((6 : ℤ), (1 : ℤ)) ∧ E'.aux_sym_347 ((6 : ℤ), (1 : ℤ)) =
        aux_sym_5944 (K := AlgebraicClosure (ZMod P)) P (fun v => (aux_sym_1186 v : ℤ)) (fun v => A.auxDef_6224 P (z v)) 6 := by
  let E' := detDef_7 (zmod_injective_lem hP) (fun v => A.auxDef_6224 P (z v)) ρ fun v => aux_sym_279.aux_lem_9393 P (h v)
  have off : E'.aux_sym_10349 ((6 : ℤ), (1 : ℤ)) := aux_lem_20901 (aux_ne_zero_lem_640 P hP)
  refine ⟨E', ⟨aux_eq_lem_286, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.aux_eq_lem_13012 off, Int.cast_one]
  exact (aux_eq_lem_16577 P (zmod_injective_lem hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem eventually_le_lem_58 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_lem_14 7] with s aux_sym_5952 p
  exact_mod_cast (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem zmod_eventually_le_lem_7 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 6 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [eventually_dist_le_lem_6 hA h₀ (c + 2), eventually_le_lem_58 h₀, eventually_le_lem_19 18, eventually_le_lem_19 (6 + 6 * C), eventually_le_lem_14 3, eventually_lt_lem_7]
    with s fib aux_sym_650 hl h_step_25284 aux_sym_5952 ⟨_, _, _, anti⟩ y R D hy hR hD
  have aux_sym_7579 : 0 ≤ R := (aux_sym_6881 _).trans ((hy 0).range.aux_sym_9458 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_step_54285 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one aux_sym_7579]
  choose z fin aux_sym_5647 ht aux_sym_3679 mean using fun v => (hy v).aux_decl_82 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, aux_sym_10033.AuxNs2652 (z v) ρ := fun v => aux_iff_lem_984.1 (aux_sym_5647 v)
  obtain ⟨range, h_step_14776, h_step_26110⟩ := sum_le_lem_455 int fin
  have aux_sym_5734 := aux_eq_lem_12216 int fin
  have h_step_475 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_step_46820 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_step_1203 := sum_le_lem_391 hA int fin (one_le_pow₀ (by linarith)) h_step_475
  set E := auxDef_7696 z ρ int fin
  have h_step_47938 : |(E.aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_181| ≤ 6 := by
    rw [h_step_14776]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.aux_sym_2728 hA (aux_sym_279.aux_lem_29929 E.toAuxStruct29 fin (aux_sym_154 (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_step_1203.trans (add_le_add h_step_46820 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass _).trans (h_step_26110.trans ?_)
    have : ∀ v, aux_sym_2804 (z v) ≤ aux_sym_2804 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, aux_sym_3679 v, show aux_sym_2804 (z v) = dist (z v) 0 from rfl,
        show aux_sym_2804 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have aux_sym_3632 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.aux_sym_5734) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [aux_sym_5734, show E.H = 3 from rfl]
      push_cast at h_step_475 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_step_46820.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_5952 3])
    refine (fib E (by rw [aux_sym_5734]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_step_31934, e⟩ := zmod_exists_lem_3 p.1 (aux_sym_650 p) int fin
    have h₁ : dist (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 (6, 1))).aux_sym_2728) (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 (6, 1)))) ≤ 6 :=
      (aux_lem_20003 _ _ _).trans ((dist_eq_lem_154 (L := A.M.Sub Unit) A.mass _).trans_le h_step_47938)
    have h₂ := (hp E' red (6, 1) h_step_31934).trans (anti (Nat.zero_le _))
    have h₃ := dist_sum_le_lem_22 p.1 (zmod_injective_lem (aux_sym_650 p)) (fun v => A.auxDef_6224 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.auxDef_6224 p.1 (z v)) (yb v) ≤ 2 + dist (A.auxDef_6224 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.auxDef_6224 p.1 (y v)) _).trans (by linarith [aux_lem_20003 p.1 (z v) (y v), aux_sym_3679 v])
    rw [e, Sc.aux_sym_1530, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end aux_sym_4249.aux_sym_1256.Lift
