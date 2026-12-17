import Proofs.Topology.ZmodPrimeFilter15
import Proofs.Measure.MeasureMatrixDet6
import Proofs.Measure.MeasureZmodPrime45

section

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
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [aux_sym_2792, one, one_smul, auxDef_3367]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        dist_lem_19 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : AuxStruct14 W n l η) (hj : j < n)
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

private theorem aux_sym_104 (aux_sym_7415 : AuxNs1240 p n t η l) :
    distNnrealDef_5 W t η l (aux_decl_890 η l j) (aux_sym_215 T j E₁ E₂) := by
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
  have h_step_36211 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [aux_sym_8819.2], by linarith [aux_sym_8819.1]⟩
  have d₁ : dist (T.aux_sym_10526 j (1 - 1 / ⌈l⌉₊) (aux_decl_292 E₁ E₂ σ)) (T.aux_sym_10526 j 1 (aux_decl_292 E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(aux_sym_197 η) := by
    rw [AuxNs284.aux_eq_lem_15336, AuxNs284.dist_eq_lem_83 T hj h_step_36211 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(aux_sym_197 η) := by
    have := AuxNs284.dist_eq_lem_83 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_step_26162
    rwa [show T.aux_sym_10526 j 0 E₂ = T.G j E₂ by simp [AuxStruct14.aux_sym_10526, auxDef_3367], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.aux_sym_10526 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(aux_sym_197 η) :=
    (dist_le_lem_8 aux_sym_8819 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * aux_sym_2232 η l with hc
  have aux_sym_7896 : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ aux_sym_3434.le]; rfl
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

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.AuxNs4037

namespace AuxNs162
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {η l : ℝ}

theorem aux_sym_302 (h : aux_sym_5591 p η l) (L : AuxNs896 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ AuxStruct273 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := AuxNs5555.Lift.box (O := O) h hG hG' (O.aux_lem_27726 h hG)
  exact ⟨(O.aux_lem_27726 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.aux_sym_2841,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end AuxNs162

theorem aux_lem_5643 : AuxNs162 := by
  intro p _ _ aux_sym_1473 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, aux_sym_2841, flat⟩ := AuxNs162.aux_sym_302 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (aux_lem_7278 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨aux_lem_32471 hj' le, ?_, ?_⟩
  · exact aux_lem_33210 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' aux_sym_2841
  · exact aux_lem_32471 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end aux_sym_5167.E.AuxNs6720

end

end

noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256

private theorem aux_le_lem_393 {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem aux_le_lem_3365 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have aux_sym_10106 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have h_step_42554 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem aux_le_lem_930 {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_step_43627 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_step_43627]; linarith
  have h4 := mul_le_mul_of_nonneg_left (aux_le_lem_3365 hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem aux_le_lem_2199 {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have h_step_16111 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_step_16111 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem aux_le_lem_5014 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (h_step_5294 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ h_step_5294]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have aux_sym_10106 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem aux_le_lem_7163 {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (aux_sym_7269 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_step_36369 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right aux_sym_7269 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem aux_le_lem_3002 {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (h_step_31800 : L * u ^ 2 / 2 ≤ ν)
    (h_step_38248 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have aux_sym_7269 := aux_le_lem_393 hu0 hu hL
  have h_step_43083 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    aux_sym_7269.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_step_43083)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have h_step_15049 := lower 9 (by norm_num)
  have h_step_6081 := lower 10 (by norm_num)
  have h_step_49693 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_step_5113 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_step_5113 s1
  have aux_sym_7858 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have h_step_33384 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have aux_sym_3999 : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le h_step_33384
  have aux_sym_5185 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_step_31800 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_step_49931 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := aux_le_lem_930 hu0 hu h_step_33384 hD0 hD (by linarith) ratio
  have termB := aux_le_lem_2199 hu0 hu h_step_43083 aux_sym_5185 he0 aux_sym_7858 M0
  have termC := aux_le_lem_5014 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 aux_sym_7858 M0
  have termD := aux_le_lem_7163 (X := ν + e + 14) hu0 hu h_step_43083 aux_sym_5185 hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem aux_le_lem_6350 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    aux_sym_197 η * (1 + η / 2) ∧ aux_sym_197 η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have aux_sym_3389 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 aux_sym_3389
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ aux_sym_3389]; nlinarith
    unfold aux_sym_197
    linarith

private theorem aux_le_lem_68 {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    auxDef_6913 η l ≤ (1 + η) * (lo η l ^ 2 * aux_sym_197 η) := by
  have aux_sym_3389 : 0 < 1 - η / 4 := by linarith
  have hw := (aux_le_lem_6350 h0 h1).1
  refine le_of_mul_le_mul_right ?_ aux_sym_3389
  have h_step_43083 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * aux_sym_197 η * (η / 4 - η ^ 2 / 4) := by
    have aux_sym_6643 : 0 ≤ aux_sym_197 η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc auxDef_6913 η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold auxDef_6913 lo aux_sym_231; ring
    _ ≤ lo η l ^ 2 * (aux_sym_197 η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * aux_sym_197 η) * (1 - η / 4) := by nlinarith

theorem aux_decl_798 : auxDef_5060 := by
  intro p n j t η l ε aux_sym_7415 hj ε0 h_step_49238
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) aux_sym_7415.aux_sym_7269
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have h_step_14107 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [aux_sym_7415.aux_sym_7269]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_step_27953 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left h_step_14107 u0.le]
  have hη : η = u ^ 4 := by rw [aux_sym_7415.width, ← s2, hu]; ring
  have aux_sym_5940 := aux_sym_7415.par.aux_sym_5940
  have h_step_17050 := aux_sym_7415.par.aux_sym_2271
  have hl : 0 ≤ l := by linarith [aux_sym_7415.par.aux_sym_1247]
  have h_step_43083 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have aux_sym_7758 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right aux_sym_7415.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, aux_sym_5848⟩ := aux_le_lem_6350 aux_sym_5940 h_step_17050
  have hw : u ^ 4 / 2 ≤ aux_sym_197 η := by rw [← hη]; nlinarith
  have hD := aux_le_lem_68 aux_sym_5940 h_step_17050 hl
  have aux_sym_755 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [aux_sym_755] at hD
  have hD0 : 0 ≤ auxDef_6913 η l := by
    have e : auxDef_6913 η l = lo η l * (l * (3 * η / 4)) := by unfold auxDef_6913 lo aux_sym_231; ring
    rw [e]
    positivity
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := le_trans (by positivity) hw
  have aux_sym_5035 : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [aux_sym_7415.order]
  have aux_sym_7262 : u ^ 2 / 2 ≤ √((2 * j + 1) * aux_sym_197 η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : aux_sym_197 η ≤ (2 * j + 1) * aux_sym_197 η := le_mul_of_one_le_left aux_sym_6643 (by linarith)
    nlinarith
  have aux_sym_1318 : √((2 * j + 1) * aux_sym_197 η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * aux_sym_197 η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) aux_sym_5848 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_step_31800 : lo η l * u ^ 2 / 2 ≤ aux_decl_890 η l j := by
    unfold aux_decl_890; nlinarith [mul_le_mul_of_nonneg_left aux_sym_7262 h_step_43083]
  have h_step_38248 : aux_decl_890 η l j ≤ 2 * lo η l * u := by
    unfold aux_decl_890; nlinarith [mul_le_mul_of_nonneg_left aux_sym_1318 h_step_43083]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_step_49238; rw [hu]; convert h_step_49238 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε h_step_43083]
  have hK : (aux_sym_1709 t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (aux_sym_1709 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_step_27953.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := aux_le_lem_3002 u0 h_step_27953 hL hw hD0 hD h_step_31800 h_step_38248 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have aux_sym_5277 : 0 < aux_decl_890 η l j - 1 := by linarith [key.1]
  have aux_sym_3759 : 0 ≤ auxDef_6913 η l / (aux_decl_890 η l j - 1) + 4 * (lo η l * ε + 6) +
      (aux_sym_1709 t : ℝ) * (lo η l * ε + 6) ^ 2 / aux_decl_890 η l j + 9 * ((aux_sym_1709 t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 aux_sym_5277.le
    have h2 : 0 ≤ (aux_sym_1709 t : ℝ) * (lo η l * ε + 6) ^ 2 / aux_decl_890 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (aux_sym_1709 t : ℝ) := by positivity
    linarith
  unfold auxDef_1071
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_3759) key.2.2

end aux_sym_5167.E.AuxNs6720

end

noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_31662 : auxDef_4877 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ aux_sym_5167.aux_sym_2357.aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans ok.1
  have aux_sym_3877 : aux_sym_5167.aux_sym_2357.aux_decl_268 s ≤ s.lam := by
    simpa using ok.aux_le_lem_3895 (a := 1) (by have := w.exponent; omega)
  have h_step_17263 : s.lam ≤ s.J := by simpa using ok.aux_sym_501 (a := 1) (by have := K.fld_299; omega)
  have aux_sym_5952 : 2 ≤ s.J := by linarith
  have h_step_45018 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < aux_sym_5167.aux_sym_2357.aux_decl_268 s := by linarith
  refine ⟨⟨?_, by rw [aux_sym_5167.aux_sym_2357.aux_sym_36]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)).trans ok.1, ok.aux_le_lem_3895 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [aux_sym_5167.aux_sym_2357.aux_sym_36, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end aux_sym_5167.E.AuxNs6720

end
