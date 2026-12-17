module

public import Proofs.Matrix.MatrixDetLogNeZero2
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Matrix.MatrixNnreal

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

def matrixDef_118 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def auxDef_6933 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (aux_sym_7243 P) :=
  fun v => ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))

theorem aux_eq_lem_10852 (u : ℤ) : aux_sym_9362 ℚ (matrixDef_118 u) = aux_sym_3825 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_118, aux_sym_3825, aux_sym_9362, Matrix.map_apply]

theorem det_eq_lem_84 (u : ℤ) : (matrixDef_118 u).det = 1 := by
  simp [matrixDef_118, Matrix.det_fin_two]

theorem aux_eq_zero_lem_1010 (P : Nat.Primes) (u : ℤ) :
    aux_sym_4479 (matrixDef_118 u) (aux_sym_10033.aux_sym_283 (((u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))) = 0 := by
  simp [aux_sym_4479, matrixDef_118, aux_sym_10033.aux_sym_283]

theorem aux_le_lem_3363 (u : ℤ) : aux_sym_109 (matrixDef_118 u) ≤ 1 + u.natAbs := by
  unfold aux_sym_109
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrixDef_118]

theorem exp_le_of_log_lem_3 {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem exp_log_le_lem_76 (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def auxDef_14073 {A : aux_sym_279} {k : ℕ} (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 A.M k) (hg : ∀ v, D.g v = aux_sym_3825 (c v))
    (hfin : ∀ v, A.AuxNs1526 (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : aux_sym_279.AuxNs3693 A k where
  toAuxStruct29 := D
  aux_sym_9587 v := matrixDef_118 (c v)
  cast v := by rw [hg v, aux_eq_lem_10852]
  one v := det_eq_lem_84 _
  fin := hfin
  H := H
  bound v := (aux_le_lem_3363 _).trans (hH v)

def matrixDetDef_39 {A : aux_sym_279} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : aux_sym_10033.AuxStruct29 A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = aux_sym_3825 (c v)) (hgl : D'.g (Fin.last k) = aux_sym_9362 ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.AuxNs1526 (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (h_step_47210 : aux_sym_109 g' ≤ H) : aux_sym_279.AuxNs3693 A (k + 1) where
  toAuxStruct29 := D'
  aux_sym_9587 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixDef_118 (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, aux_eq_lem_10852]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [det_eq_lem_84]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using h_step_47210
    · simpa using (aux_le_lem_3363 _).trans (hH v)

theorem le_of_log_sum_lem {A : aux_sym_279} {d : AuxNs273 A} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) {Y : ℝ} (hY : 100 ≤ Y)
    (h_step_10213 : (E.aux_sym_5734 : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (h_step_6656 : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * logSumDef_7 d E ≤ Y ^ 80 := by
  unfold logSumDef_7
  have h_step_33655 : 0 ≤ Y := by linarith
  have h_step_47087 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have aux_sym_5406 : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have h_step_54583 : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg h_step_33655 5]
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg h_step_33655 80]
  · have h_step_12387 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast hpos
    have h_step_45867 : (1 : ℝ) ≤ E.H := by exact_mod_cast h_step_6656
    have hL : Real.log (2 * E.H * E.aux_sym_5734)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.aux_sym_5734 =    (2 * E.aux_sym_5734) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.aux_sym_5734 by positivity)
      nlinarith
    have h_step_14704 : 0 ≤ Real.log (2 * E.H *    E.aux_sym_5734) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.aux_sym_5734 : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ h_step_47087  h_step_10213 2) hL h_step_14704 (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul h_step_10213 a3 a2 h_step_33655
      nlinarith
    have h_step_40752 : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg h_step_33655 4, pow_nonneg h_step_33655 5]

open Classical in
theorem aux_sym_639 (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : aux_sym_10033.AuxStruct29 w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (h_step_19386 : g'.det = 1) (h_step_11068 : (aux_sym_109 g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (aux_sym_7243 P)) (hs' : ∀ P, aux_sym_4479 g' (aux_sym_10033.aux_sym_283 (s' P)) = 0)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (auxDef_6933 P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (h_step_234 : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (h_step_11302 : ∀ v : Fin k, D'.z v.castSucc = D.z v) (h_step_30612 : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = aux_sym_9362 ℚ g') (h_step_24145 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.AuxNs1526 (D'.z (Fin.last k))) (h_step_44293 : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (auxDef_6933 P c) (s' P)) ∧
      (∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V) ∧
      (∀ v, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
        dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_6933 P c v) = w.A.auxDef_6224 P (D.z v)) →
        ∀ s, aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_6933 P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (auxDef_6933 P c) (s' P) v) = w.A.auxDef_6224 P (D'.z v)) → ∀ s,
        aux_sym_2804 (aux_sym_10283 (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (aux_sym_7243 P)) (auxDef_6933 P c) (s' P))) z s) ^ 2
          ≤ aux_sym_2804 (D'.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.aux_sym_3481 (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have h_step_12408 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := aux_sym_10702
    unfold AuxNs26.AuxNs6603 at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => exp_le_of_log_lem_3 (aux_sym_5417 v)
  have h_step_47210 : aux_sym_109 g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor h_step_11068
  have h_step_3141 : ∀ v : Fin k, D'.g v.castSucc = aux_sym_3825 (c v) := fun v => (h_step_234 v).trans (hg v)
  have h_step_30417 : ∀ v, w.A.AuxNs1526 (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [h_step_11302 v]; exact hfin v
  let E := auxDef_14073 c D hg hfin _ hH
  let E' := matrixDetDef_39 c g' D' h_step_3141 hgl h_step_19386 h_step_30417 _ hH h_step_47210
  obtain ⟨aux_sym_10764, -⟩ := finset_ne_zero_lem_10 w.aux_sym_8186 ω E
  obtain ⟨-, h_step_7145⟩ := finset_ne_zero_lem_10 w.aux_sym_8186 ω E'
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← h_step_47949] at hΛ
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have aux_sym_969 : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [h_step_47949]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul aux_sym_969 (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [h_step_47949]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) aux_sym_969
  have h_step_29987 : 2 * logSumDef_7 w.d E' / ω.Λ ≤ 1 / 4 := by
    have h_step_10213 : (E'.aux_sym_5734 : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [h_step_30612 v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg aux_sym_6142 hB, mul_nonneg aux_sym_6142 aux_sym_4786]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [h_step_11302 v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg aux_sym_6142 h_step_12408, mul_nonneg aux_sym_6142 aux_sym_4786]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.aux_sym_3481 (h_step_30417 v)
    have h_step_6656 : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have h_step_6626 : Real.log E'.H ≤ Y ^ 2 := (exp_log_le_lem_76 T).trans (pow_le_pow_left₀ aux_sym_4786 hTY 2)
    have h_step_21241 := le_of_log_sum_lem E' hY h_step_10213 hD0 hDs h_step_6656 h_step_6626
    have h_step_24673 := ω.fld_258
    rw [div_le_iff₀ h_step_24673]
    linarith
  clear hΛ
  have aux_sym_3246 := ((aux_sym_10702.aux_decl_400 ω (ω.mem_of_finset_lem_74 Finset.univ (fun _ => ε) _ fun v _ => aux_sym_9320 v)).aux_decl_400 ω h_step_7145).aux_decl_400 ω
    (ω.aux_lem_2689 aux_sym_1020)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * logSumDef_7 w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, h_step_32744⟩, h_step_43177⟩, h_step_37812⟩ := aux_sym_3246.exists ω hsum
  have hnd : Function.Injective (auxDef_6933 P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have aux_sym_3145 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, h_step_37812, fun v E hE => h_step_32744 v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact aux_sym_10764 P (auxDef_6933 P c) hnd (fun v => aux_eq_zero_lem_1010 P (c v)) z hz s (0, 1) aux_sym_3145
  · intro z hz s
    refine h_step_43177 _ hinj (fun v => ?_) z hz s (0, 1) aux_sym_3145
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show aux_sym_4479 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixDef_118 (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show aux_sym_4479 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixDef_118 (c v)) g' v.castSucc) _ = 0
      simpa [auxDef_6933] using aux_eq_zero_lem_1010 P (c v)

end aux_sym_9833
