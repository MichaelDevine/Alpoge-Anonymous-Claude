module
public import Proofs.Measure.MeasureDetPrimeNe2
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {M : aux_sym_3844.{0} ℚ} {a c : ℕ}

def aux_decl_324 (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, aux_sym_10033.AuxNs2652 (z v) (ρ v)) :
    aux_sym_10033.AuxStruct29 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  aux_sym_6434 v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

private theorem aux_le_lem_6980 (hM : M.aux_sym_127 = 1) {z : M.F} {ρ : ℕ} (h : aux_sym_10033.AuxNs2652 z ρ) : aux_sym_10020.aux_sym_2804 z ≤ ρ :=
  have m := aux_iff_lem_984.2 h
  (sq_le_sq₀ (aux_sym_6881 z) ρ.cast_nonneg).1 <|
    (aux_sym_6440.aux_le_lem_8212 m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem aux_lem_32632 (z : Fin 4 → M.F) (ρ h) : (fun v => (aux_decl_324 ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem aux_lem_13492 (z : Fin 4 → M.F) (ρ h) : (aux_decl_324 ha hac z ρ h).aux_sym_10349 (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [aux_sym_10033.AuxStruct29.aux_sym_378, aux_decl_324]; try linarith)

theorem aux_le_lem_7135 (hM : M.aux_sym_127 = 1) {z₀ z₁ aux_sym_2279 y : M.F} (ρ) (h : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, y] v) (ρ v)) :
    aux_sym_10020.aux_sym_2804 ((aux_decl_324 ha hac _ ρ h).aux_sym_347 (1, -1)) ≤
      aux_sym_10020.aux_sym_2804 (auxDef_205 hM (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y := by
  have h0 : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, aux_sym_10033.AuxNs2652.aux_sym_256.mono (Nat.zero_le _)]
  set E := aux_decl_324 ha hac _ ρ h
  set E₀ := aux_decl_324 ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have aux_sym_10973 : dist (E.aux_sym_228.aux_sym_347 (1, -1)) (E₀.aux_sym_228.aux_sym_347 (1, -1)) ≤ aux_sym_10020.aux_sym_2804 y := by
    refine (aux_sym_10033.dist_sum_le_lem_20 E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, aux_decl_324, aux_sym_10020.aux_sym_2804]
  obtain ⟨D, hg, hz, -⟩ := aux_lem_22550 (aux_injective_lem_281 (K := ℚ)) (z := ![z₀, z₁, aux_sym_2279])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.aux_sym_228.aux_sym_347 (1, -1) = D.aux_sym_228.aux_sym_347 (1, -1) := by
    have := aux_sym_10033.sum_eq_lem_482 D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [aux_sym_6440.aux_eq_lem_6083] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, aux_decl_324, aux_sym_10033.aux_sym_439, aux_sym_5246]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, aux_decl_324, aux_sym_10033.aux_sym_439, aux_sym_5246]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, aux_decl_324, aux_sym_10033.aux_sym_439, aux_sym_5246]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, aux_decl_324, aux_sym_6440.aux_eq_lem_6083]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have aux_sym_7906 : ∀ v, ∃ r, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have aux_sym_5930 : ∀ {s : ℚ × ℚ}, s ≠ 0 → auxDef_205 hM (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] s = D.aux_sym_228.aux_sym_347 s := fun hs => by
    rw [← hz]
    exact aux_eq_lem_6417 hM D (aux_sym_5246 ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have aux_sym_1626 := aux_eq_lem_5957 hM aux_injective_lem_281 aux_sym_7906 hp (s' := (0, 1)) (by simp)
  rw [aux_sym_5930 hp] at aux_sym_1626
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_13492 ha hac _ ρ h), ← aux_sym_1626, ← drop]
  linarith [dist_triangle (E.aux_sym_228.aux_sym_347 (1, -1)) (E₀.aux_sym_228.aux_sym_347 (1, -1)) 0,
    show aux_sym_10020.aux_sym_2804 (E.aux_sym_228.aux_sym_347 (1, -1)) = dist (E.aux_sym_228.aux_sym_347 (1, -1)) 0 from rfl,
    show aux_sym_10020.aux_sym_2804 (E₀.aux_sym_228.aux_sym_347 (1, -1)) = dist (E₀.aux_sym_228.aux_sym_347 (1, -1)) 0 from rfl]

theorem sum_lem_55 (z : Fin 4 → M.F) (ρ h) :
    aux_sym_10033.AuxNs2652 ((aux_decl_324 ha hac z ρ h).aux_sym_347 (1, -1)) (∑ v, ρ v) := by
  rw [← aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_13492 ha hac z ρ h)]
  exact aux_sym_10033.AuxStruct29.aux_lem_3719 _ (by simp)

theorem log_le_of_coprime_lem {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} (aux_sym_1520 : d.coprimeLogDef_2 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ aux_sym_2279 y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_step_8417 : 1 ≤ ρ₀) (h_step_44265 : 1 ≤ ρ₁)
    (fin : ∀ v, A.AuxNs1526 (![z₀, z₁, aux_sym_2279, y] v)) (int : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : aux_sym_279.AuxNs3 A) : ∃ h' : A.M.F, A.AuxNs1526 h' ∧ aux_sym_10033.AuxNs2652 h' (3 * ρ₀ + ρ₁) ∧
      aux_sym_10020.aux_sym_2804 h'.aux_sym_2728 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.aux_sym_7532 ν y + A.aux_sym_5421 a y z₀ + A.aux_sym_5421 b y z₁ + A.aux_sym_5421 c y aux_sym_2279 + d.aux_sym_8246 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * (aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y) +
          9 * ρ₁ ^ 2) + (d.aux_sym_7532 ν z₀ + d.aux_sym_7532 ν z₁ + d.aux_sym_7532 ν aux_sym_2279) - d.aux_sym_7532 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := aux_decl_324 ha hac _ _ int
  set h' := E.aux_sym_347 (1, -1)
  have h_step_10213 : E.aux_sym_5734 = 3 * ρ₀ + ρ₁ := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_5734, E, aux_decl_324, Fin.sum_univ_four]
    ring
  have aux_sym_5829 : aux_sym_10033.AuxNs2652 h' (3 * ρ₀ + ρ₁) := by
    have := sum_lem_55 ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have h_step_1331 : aux_sym_10020.aux_sym_2804 h' ≤ aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y :=
    aux_le_lem_7135 ha hac A.mass _ int
  have aux_sym_1638 : aux_sym_10020.aux_sym_2804 h'.aux_sym_2728 ≤ aux_sym_10020.aux_sym_2804 h' := aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass _
  refine ⟨h', aux_sym_279.aux_lem_29929 E fin _, aux_sym_5829, aux_sym_1638.trans (aux_le_lem_6980 A.mass aux_sym_5829), fun hν => ?_⟩
  have key : -d.aux_sym_7532 ν y + A.aux_sym_5421 a y z₀ + A.aux_sym_5421 b y z₁ + A.aux_sym_5421 c y aux_sym_2279 + d.aux_sym_8246 y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * aux_sym_10020.aux_sym_2804 h'.aux_sym_2728 + 9 * ρ₁ ^ 2 * Real.log c +
        (d.aux_sym_7532 ν z₀ + d.aux_sym_7532 ν z₁ + d.aux_sym_7532 ν aux_sym_2279) - d.aux_sym_7532 ν h' + C * E.aux_sym_5734 ^ 3 * Real.log (2 * E.aux_sym_5734) :=
    aux_sym_1520 a b c E ρ₀ ρ₁ ν ha hab hsum hcop h_step_8417 h_step_44265 fin rfl (aux_lem_32632 ha hac _ _ _) hν
  rw [h_step_10213] at key
  have aux_sym_6938 : Real.log c * aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * aux_sym_10020.aux_sym_2804 h'.aux_sym_2728 ≤
      Real.log c *
        (aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * (aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (aux_sym_1638.trans h_step_1331) (aux_sym_6881 _))
      (Real.log_natCast_nonneg c)
  linarith

end aux_sym_4249.AuxNs1028
