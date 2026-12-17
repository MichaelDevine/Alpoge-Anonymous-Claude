import Proofs.Topology.ZmodPrimeFilter12
import Proofs.Measure.MeasureFilterNnrealLe2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem aux_injective_lem_4 {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem dist_le_lem_8 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (auxDef_3367 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (auxDef_3367 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [aux_sym_2792, one, one_smul, auxDef_3367]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        dist_lem_19 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : AuxStruct14 W n l η) (hj : j < n)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
include hj hE

private theorem aux_eq_zero_lem_1124 (hl : 0 ≤ lo η l) (σ : ℤ) :
    aux_sym_2804 (aux_sym_215 T j E₁ E₂ σ) = aux_decl_890 η l j ∧ (aux_sym_215 T j E₁ E₂ σ).aux_sym_181 = 0 := by
  have hL := AuxNs284.aux_lem_31063 hE σ
  have h₂ := (aux_sym_3104.1 hE).2.1
  have sq := aux_sym_5838.aux_lem_27662 (T.aux_sym_10068 (j + 1) hj) (T.aux_sym_10068 j hj.le).eqv hE σ
  rw [(T.fld_2418 (j + 1) hj E₁ (aux_sym_3104.1 hE).1).1, (T.fld_2418 j hj.le E₂ h₂).1] at sq
  have hsq : aux_sym_2804 (T.G (j + 1) (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * aux_sym_197 η) := by
    rw [show (2 * j + 1) * aux_sym_197 η = ((j + 1 : ℕ) : ℝ) * aux_sym_197 η + j * aux_sym_197 η by push_cast; ring, ← sq,
      Real.sqrt_sq (aux_sym_6881 _)]
  have aux_sym_9320 : aux_sym_215 T j E₁ E₂ σ = aux_sym_2232 η l • (T.G (j + 1) (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [aux_sym_215, AuxNs284.aux_sym_5829, AuxNs284.aux_eq_lem_15336]
  refine ⟨by rw [aux_sym_9320, aux_eq_lem_14871, aux_sym_2232, Real.coe_toNNReal _ hl, hsq, aux_decl_890], ?_⟩
  rw [aux_sym_9320, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_eq_lem_2289, aux_eq_zero_lem_1856 ((T.aux_sym_10068 (j + 1) hj).aux_sym_3123 _ hL),
    aux_eq_zero_lem_1856 ((T.aux_sym_10068 j hj.le).aux_sym_3123 _ h₂), add_zero, mul_zero]

private theorem aux_sym_104 (aux_sym_7415 : AuxNs1240 p n t η l) : distNnrealDef_5 W t η l (aux_decl_890 η l j) (aux_sym_215 T j E₁ E₂) := by
  have hw := AuxNs284.aux_sym_3054 aux_sym_7415.par.aux_sym_5940 aux_sym_7415.par.aux_sym_2271 (by linarith [aux_sym_7415.par.aux_sym_1247])
  have aux_sym_3434 : 0 < lo η l := by linarith [hw.aux_sym_4805, aux_sym_7415.par.aux_sym_1247]
  have t1 : 1 ≤ t := by linarith [aux_sym_7415.aux_sym_7269]
  have aux_sym_2187 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [aux_sym_7415.pow, aux_sym_7415.aux_sym_7269]
  have aux_sym_3657 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := aux_sym_2187.trans (Nat.le_ceil l)
    exact_mod_cast this
  have aux_sym_4428 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [aux_sym_7415.par.lp, aux_sym_7415.par.aux_sym_1247])
  have aux_sym_5270 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_step_38410, h_step_24659⟩ := aux_eq_zero_lem_1124 T hj hE aux_sym_3434.le σ
  refine ⟨h_step_38410, h_step_24659, fun g hg => ?_⟩
  have hα : 2 * Real.exp (aux_sym_197 η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one aux_sym_5270]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast aux_sym_3657
    linarith [hw.aux_sym_4968, hw.small]
  obtain ⟨norm, aux_sym_3679⟩ := T.aux_sym_10021 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ aux_sym_3657
    (aux_injective_lem_4 (ZMod p) aux_sym_4428) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * aux_sym_2804 (aux_sym_215 T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - aux_sym_2804 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (aux_sym_231 η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * aux_sym_2232 η l)⁻¹ • g)
      (T.aux_sym_10526 j (1 - 1 / ⌈l⌉₊) (aux_decl_292 E₁ E₂ σ) ⊞₂ T.aux_sym_10526 j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * aux_sym_197 η) / ⌈l⌉₊ := by
    subst hg
    exact aux_sym_3679
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(aux_eq_zero_lem_1124 T hj hE aux_sym_3434.le _).1] at this
    rw [auxDef_6913]
    linarith
  have hL := AuxNs284.aux_lem_31063 hE σ
  have h_step_26162 := (aux_sym_3104.1 hE).2.1
  have aux_sym_8819 : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one aux_sym_5270).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have h_step_36211 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [aux_sym_8819.2], by linarith [aux_sym_8819.1]⟩
  have d₁ : dist (T.aux_sym_10526 j (1 - 1 / ⌈l⌉₊) (aux_decl_292 E₁ E₂ σ)) (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(aux_sym_197 η) := by
    rw [AuxNs284.aux_eq_lem_15336, AuxNs284.dist_eq_lem_83 T hj h_step_36211 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(aux_sym_197 η) := by
    have := AuxNs284.dist_eq_lem_83 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_step_26162
    rwa [show T.aux_sym_10526 j 0 E₂ = T.G j E₂ by simp [AuxStruct14.aux_sym_10526, auxDef_3367], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.aux_sym_10526 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(aux_sym_197 η) :=
    (dist_le_lem_8 aux_sym_8819 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * aux_sym_2232 η l with hc
  have aux_sym_7896 : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ aux_sym_3434.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [aux_sym_7896, NNReal.coe_zero] at this
    exact (mul_pos aux_sym_5270 aux_sym_3434).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • aux_sym_215 T j E₁ E₂ σ = c • (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [aux_sym_215, AuxNs284.aux_sym_5829, smul_smul]
  have aux_sym_3399 : dist (c⁻¹ • g) (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * aux_sym_197 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(aux_sym_197 η) + 1 / ⌈l⌉₊ * √(aux_sym_197 η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_lem_19 _ _ _ _).trans (add_le_add d₁.le d₂)))
  have aux_sym_2220 : √(aux_sym_197 η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← aux_sym_7415.width]
    exact Real.sqrt_le_sqrt hw.aux_sym_5122
  have h_step_6698 : 0 ≤ √(aux_sym_197 η) := Real.sqrt_nonneg _
  have r2 : √(2 * aux_sym_197 η) = √2 * √(aux_sym_197 η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • aux_sym_215 T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ) ⊞₂ T.G j E₂) := aux_sym_10020.dist_eq_of_nnreal_lem _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * aux_sym_197 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(aux_sym_197 η) + 1 / ⌈l⌉₊ * √(aux_sym_197 η))) := by
        rw [← aux_sym_7896]
        exact mul_le_mul_of_nonneg_left aux_sym_3399 c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(aux_sym_197 η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_step_6698)
          (by linarith [aux_sym_7415.par.aux_sym_1247])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem aux_sym_51 : auxDef_12235 := by
  intro p _ _ aux_sym_1473 n j t η l S E₁ E₂ aux_sym_7415 hj hE
  have aux_sym_425 := aux_sym_104 S.T hj hE aux_sym_7415
  refine ⟨aux_sym_425, fun σ => ?_⟩
  obtain ⟨h_step_38410, h_step_24659, aux_sym_5632⟩ := aux_sym_425 σ
  refine ⟨by rw [(S.aux_eq_lem_14053 _).2, h_step_38410], by rw [(S.aux_eq_lem_14053 _).1, h_step_24659], fun g hg => ?_⟩
  have aux_sym_4428 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [aux_sym_7415.par.lp, aux_sym_7415.par.aux_sym_1247])
  obtain ⟨aux_sym_7269, aux_sym_3679⟩ := aux_sym_5632 _ rfl
  rw [hg, ← S.eq_of_zmod_lem_85 (aux_injective_lem_4 _ aux_sym_4428), (S.aux_eq_lem_14053 _).2, ← S.eq_of_nnreal_lem_250, S.dist_eq_lem_118]
  exact ⟨aux_sym_7269, aux_sym_3679⟩

end aux_sym_5167.E.AuxNs6720
