module

public import Proofs.Measure.MeasureDetPrimeNe
public import Proofs.General.AuxModule39
import Proofs.Measure.MeasurePolyMatrixEq3
import Proofs.Measure.MeasureIntegrableIntegralLe2
import Proofs.Measure.MeasurePolyFilter
import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

variable {M : aux_sym_3844.{0} ℚ} {a c : ℕ}

private theorem aux_le_lem_6980 (hM : M.aux_sym_127 = 1) {z : M.F} {ρ : ℕ} (h : aux_sym_10033.AuxNs2652 z ρ) : aux_sym_10020.aux_sym_2804 z ≤ ρ := by
  obtain ⟨-, low, high⟩ := aux_iff_lem_984.2 h
  have sq := aux_sym_6440.aux_le_lem_8212 low high
  rw [show aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (aux_sym_6881 z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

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

theorem aux_lem_32632 (z : Fin 4 → M.F) (ρ h) : (fun v => (aux_decl_324 ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem aux_lem_13492 (z : Fin 4 → M.F) (ρ h) : (aux_decl_324 ha hac z ρ h).aux_sym_10349 (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [aux_sym_10033.AuxStruct29.aux_sym_378, aux_decl_324, this.ne']

theorem aux_le_lem_7135 (hM : M.aux_sym_127 = 1) {z₀ z₁ aux_sym_2279 y : M.F} (ρ) (h : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, y] v) (ρ v)) :
    aux_sym_10020.aux_sym_2804 ((aux_decl_324 ha hac _ ρ h).aux_sym_347 (1, -1)) ≤
      aux_sym_10020.aux_sym_2804 (auxDef_205 hM (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have aux_sym_8160 : ∀ v : Fin 3, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have aux_sym_5521 : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, aux_sym_10033.AuxNs2652.aux_sym_256.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := aux_lem_22550 (aux_injective_lem_281 (K := ℚ)) aux_sym_8160
  have drop : (aux_decl_324 ha hac _ ρ aux_sym_5521).aux_sym_228.aux_sym_347 (1, -1) = D.aux_sym_228.aux_sym_347 (1, -1) := by
    have e := aux_sym_10033.sum_eq_lem_482 D (aux_decl_324 ha hac _ ρ aux_sym_5521) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [aux_decl_324, aux_sym_5246, aux_sym_10033.aux_sym_439]
    · rw [hz]
      fin_cases v <;> simp [aux_decl_324]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : aux_sym_10020.aux_sym_2804 (D.aux_sym_228.aux_sym_347 (1, -1)) = aux_sym_10020.aux_sym_2804 (auxDef_205 hM (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) := by
    have e : auxDef_205 hM (aux_sym_5246 ℚ) D.z (1, -1) = D.aux_sym_228.aux_sym_347 (1, -1) := aux_eq_lem_6417 hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact aux_eq_lem_5957 hM aux_injective_lem_281 (fun v => ⟨_, aux_sym_8160 v⟩) p0 (by simp)
  have aux_sym_10973 := aux_sym_10033.dist_sum_le_lem_20 (aux_decl_324 ha hac _ ρ h) (aux_decl_324 ha hac _ ρ aux_sym_5521) rfl (1, -1) p0
  rw [drop, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_13492 ha hac _ ρ h)] at aux_sym_10973
  have sum : ∑ v, dist (![z₀, z₁, aux_sym_2279, y] v) (![z₀, z₁, aux_sym_2279, 0] v) = aux_sym_10020.aux_sym_2804 y := by
    simp [Fin.sum_univ_four, aux_sym_10020.aux_sym_2804]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left aux_sym_10973 _)

theorem sum_lem_55 (z : Fin 4 → M.F) (ρ h) :
    aux_sym_10033.AuxNs2652 ((aux_decl_324 ha hac z ρ h).aux_sym_347 (1, -1)) (∑ v, ρ v) :=
  aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ (aux_lem_13492 ha hac z ρ h) ▸ (aux_decl_324 ha hac z ρ h).aux_lem_3719 (by simp)

theorem log_le_of_coprime_lem {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} (aux_sym_1520 : d.coprimeLogDef_2 C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ aux_sym_2279 y : A.M.F} {ρ₀ ρ₁ : ℕ} (h_step_8417 : 1 ≤ ρ₀) (h_step_44265 : 1 ≤ ρ₁)
    (fin : ∀ v, A.AuxNs1526 (![z₀, z₁, aux_sym_2279, y] v)) (int : ∀ v, aux_sym_10033.AuxNs2652 (![z₀, z₁, aux_sym_2279, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : aux_sym_279.AuxNs3 A) : ∃ h' : A.M.F, A.AuxNs1526 h' ∧ aux_sym_10033.AuxNs2652 h' (3 * ρ₀ + ρ₁) ∧
      aux_sym_10020.aux_sym_2804 h'.aux_sym_2728 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.aux_sym_7532 ν y + A.aux_sym_5421 a y z₀ + A.aux_sym_5421 b y z₁ + A.aux_sym_5421 c y aux_sym_2279 + d.aux_sym_8246 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * (aux_sym_10020.aux_sym_2804 (auxDef_205 A.mass (aux_sym_5246 ℚ) ![z₀, z₁, aux_sym_2279] (0, 1)) + aux_sym_10020.aux_sym_2804 y) +
          9 * ρ₁ ^ 2) + (d.aux_sym_7532 ν z₀ + d.aux_sym_7532 ν z₁ + d.aux_sym_7532 ν aux_sym_2279) - d.aux_sym_7532 ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, aux_sym_1175⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have aux_sym_5829 := range ▸ sum_lem_55 ha hac _ _ int
  have aux_sym_2728 := aux_sym_6440.aux_le_lem_2853 (L := A.M.Sub Unit) A.mass ((aux_decl_324 ha hac _ _ int).aux_sym_347 (1, -1))
  refine ⟨_, aux_sym_279.aux_lem_29929 _ fin _, aux_sym_5829, aux_sym_2728.trans (aux_le_lem_6980 A.mass aux_sym_5829), fun hν => ?_⟩
  have ub := aux_sym_1520 a b c (aux_decl_324 ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc aux_sym_1175 h_step_8417 h_step_44265 fin rfl (aux_lem_32632 ha hac _ _ int) hν
  rw [show (aux_decl_324 ha hac _ _ int).aux_sym_5734 = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (aux_sym_2728.trans (aux_le_lem_7135 ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (aux_sym_6881 y.aux_sym_2728))
  refine ub.trans ?_
  change _ * aux_sym_10020.aux_sym_2804 y.aux_sym_2728 * _ + _ + (d.aux_sym_7532 ν z₀ + d.aux_sym_7532 ν z₁ + d.aux_sym_7532 ν aux_sym_2279) - _ + _ ≤ _
  linarith

end aux_sym_4249.AuxNs1028
