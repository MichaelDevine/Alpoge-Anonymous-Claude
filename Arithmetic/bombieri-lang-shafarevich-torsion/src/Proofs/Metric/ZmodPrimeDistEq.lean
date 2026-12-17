module

public import Proofs.ZMod.AlgHomZmodPrime
import Proofs.Finset.SubgroupNnrealFinset
import Proofs.Measure.MeasureZmodPrime33

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_5838
open aux_sym_10020 AuxNs6234
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ} {η l : ℝ}

theorem eq_of_zmod_lem_228 (x y : aux_sym_6687 W n) {α : ℝ} (hα : 0 ≤ α) (E : aux_sym_1797 → ZMod (p ^ n)) :
    auxDef_3367 α (x E) (y E) = aux_sym_4646 x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [auxDef_3367, aux_sym_4646, Real.toNNReal_coe]
  rfl
theorem aux_eq_lem_4154 (x y : aux_sym_6687 W n) : aux_sym_4646 x y 1 = y := funext fun E => by simp [aux_sym_4646]

theorem aux_lem_5438 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : ∃ E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (aux_sym_352 E E') :=
  let ⟨E', u, ind⟩ := aux_lem_9289 (ZMod (p ^ n)) hE.1
  ⟨E', aux_sym_3104.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : AuxNs413 W}
theorem aux_lem_24218 (D : AuxNs413 W) (hp : 3 ≤ p) : AuxNs3858 (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (Empty → ZMod p) ∅
  simpa [aux_sym_4518] using D.aux_sym_11003 hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem aux_lem_27662 {x y : aux_sym_6687 W n} (hx : AuxStruct273 x) (hy : Eqv y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (s : ℤ) : aux_sym_2804 (x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = aux_sym_2804 (x E₁) ^ 2 + aux_sym_2804 (y E₂) ^ 2 := by
  obtain ⟨u₁, aux_sym_2424, ind⟩ := aux_sym_3104.1 (aux_lem_31063 hE s)
  rw [aux_eq_lem_15214, aux_eq_zero_lem_338 ind (hx.aux_sym_3123 _ u₁) (hx.eqv.aux_sym_35 u₁) (hy.aux_sym_35 aux_sym_2424),
    aux_eq_lem_16245 hx.eqv u₁ (aux_sym_3104.1 hE).1, mul_zero, add_zero]

variable (T : AuxNs218 D n η l) {j : ℕ}

theorem of_zmod_lem_108 (hp : 3 ≤ p) (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3858 (T.G j E) := by
  obtain _ | j := j
  · exact T.aux_sym_478 E ▸ aux_lem_24218 D hp
  · obtain ⟨E', h_step_42058⟩ := aux_lem_5438 hE
    exact aux_eq_lem_4154 (T.G j) (T.G (j + 1)) ▸ (T.aux_sym_11003 j hj 1 le_rfl E E' h_step_42058).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem aux_sym_8891 (h : aux_sym_5591 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs3858 (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) ∧ aux_sym_2804 (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * aux_sym_197 η ∧
      dist (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * aux_sym_197 η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  obtain ⟨E', h_step_42058⟩ := aux_lem_5438 hE
  have self := T.aux_sym_8949 j hj _ le _ le E hE
  have top := T.aux_sym_8949 j hj _ le 1 le_rfl E hE
  rw [aux_sym_2604, Real.coe_toNNReal _ hα.1] at self
  rw [aux_eq_lem_4154, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [eq_of_zmod_lem_228 _ _ hα.1, dist_lem, self, top, (T.aux_sym_3703 (j + 1) hj E hE).2]
  refine ⟨(T.aux_sym_11003 j hj _ le E E' h_step_42058).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
include hE

omit [W.IsDense] in
theorem aux_sym_10704 (hp : 7 ≤ p) {r : aux_sym_6687 W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6
    AuxNs3846 u ∧ aux_sym_23 W (nnrealDef_214 η l) u = T.q j (aux_decl_292 E₁ E₂ 6) ⊞₂ aux_sym_11024 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : aux_sym_1797 → Δ) (y : Fin 3 → W.M.F), Indep (aux_sym_352 E₁ E₂) Z → (∀ v, aux_sym_34 Z (y v)) →
      aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6 := by
  intro x u
  have shift : AuxNs2008 r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.aux_sym_2203 j hj, T.aux_sym_3470 j hj]
  have label : ∀ v, aux_sym_5829 (aux_sym_6687.mul l.toNNReal r) (aux_sym_6687.mul l.toNNReal (T.G j)) E₁ E₂ (aux_sym_118 p (aux_sym_1186 v)) = x v := fun v =>
    (shift.smul l.toNNReal).eq_of_zmod_lem_144 hE _
  have aux_sym_843 : aux_sym_118 p 6 = (6 : ZMod p) := by simp [aux_sym_118]
  obtain ⟨split, aux_sym_3123, cut⟩ := T.aux_sym_9155 j hj r hr E₁ E₂ hE
  have hu := eq_of_zmod_lem_11 label 6
  refine ⟨?_, ?_, fun Z y aux_sym_5944 hy => ?_⟩
  · rwa [← aux_eq_lem_3067, ← aux_sym_843, ← hu] at aux_sym_3123
  · rwa [← aux_eq_lem_3067, ← aux_sym_843, ← hu, AuxNs2008.eq_of_zmod_lem_144 (T.fld_2596 j hj) hE] at cut
  · have ext := (aux_injective_lem_112 (zmod_injective_lem_8 hp)).extend_apply y fun _ => 0
    rw [eq_of_zmod_lem_11 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), eq_of_zmod_lem_11 ext]
    refine (split Z _ _ _ aux_sym_5944 fun v aux_sym_6589 => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, aux_sym_118 p (aux_sym_1186 i) = v := by simpa [aux_decl_114] using aux_sym_6589
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem aux_sym_10021 (h : aux_sym_5591 p η l) {α : ℝ} (hα : 2 * Real.exp (aux_sym_197 η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      aux_sym_2232 η l • (auxDef_3367 α (T.G j (aux_decl_292 E₁ E₂ (c v))) (T.G (j + 1) (aux_decl_292 E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * aux_sym_2804 (x v)) ^ 2 - aux_sym_2804 (aux_sym_5944 p c x s) ^ 2 ≤ 2 * k * lo η l * (aux_sym_231 η l - lo η l)) ∧
    dist (((k : ℝ≥0) * aux_sym_2232 η l)⁻¹ • aux_sym_5944 p c x s)
      (auxDef_3367 (α - 1 / k) (T.G j (aux_decl_292 E₁ E₂ s)) (T.G (j + 1) (aux_decl_292 E₁ E₂ s)) ⊞₂
        auxDef_3367 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * aux_sym_197 η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have h_step_47293 : 0 ≤ lo η l := mul_nonneg (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_2271])
  have h_step_13119 : lo η l ≤ aux_sym_231 η l := by rw [lo, aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_sym_1247]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ aux_sym_197 η by linarith [h.aux_sym_5122.1, h.aux_sym_5940])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨aux_sym_2841, -, -⟩ := T.aux_sym_2680 j hj α le
  have low := T.aux_sym_10068 j hj.le
  have label : ∀ t, aux_sym_5829 (aux_sym_4646 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (aux_sym_118 p t) =
      aux_sym_4646 (T.G j) (T.G (j + 1)) α (aux_decl_292 E₁ E₂ t) ⊞₂ T.G j E₂ := AuxNs2008.eq_of_zmod_lem_144 (T.aux_sym_8709 j hj α le) hE
  have hx : ∀ v, x v = aux_sym_2232 η l • (aux_sym_4646 (T.G j) (T.G (j + 1)) α (aux_decl_292 E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, eq_of_zmod_lem_228 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, aux_sym_3679⟩ := T.aux_sym_4599 j hj α le (aux_decl_114 p c) E₁ E₂ (aux_sym_118 p s) hE
    (by rw [card_eq_lem_126 hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← eq_of_zmod_lem_11 (z := x) fun v => by rw [hx, label]; rfl, card_eq_lem_126 hc] at norm aux_sym_3679
  refine ⟨fun v => ?_, ?_⟩
  · have aux_sym_1626 : aux_sym_2804 (x v) ^ 2 = aux_sym_2804 ((lo η l).toNNReal •
        aux_sym_5829 (aux_sym_4646 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (aux_sym_118 p s)) ^ 2 := by
      rw [hx, label, aux_eq_lem_14871, aux_eq_lem_14871, mul_pow, mul_pow, aux_lem_27662 aux_sym_2841 low.eqv hE, aux_lem_27662 aux_sym_2841 low.eqv hE, aux_sym_2232]
    have aux_sym_10411 : 0 ≤ 2 * k * lo η l * (aux_sym_231 η l - lo η l) := by have := sub_nonneg.2 h_step_13119; positivity
    rw [mul_pow, aux_sym_1626, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ aux_sym_10411, pow_le_pow_left₀ h_step_47293 h_step_13119 2]
  · obtain ⟨h_step_22975, -, -⟩ := T.aux_sym_2680 j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨h_step_39826, -, above⟩ := T.aux_sym_2680 j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := AuxNs2008.trans (T.aux_sym_8709 j hj _ (tsub_le_self.trans le)) h_step_22975.eqv low h_step_39826.eqv above
    rw [shift.eq_of_zmod_lem_144 hE] at aux_sym_3679
    rwa [coe_inv, ← NNReal.coe_sub inv', eq_of_zmod_lem_228 _ _ (NNReal.coe_nonneg _), eq_of_zmod_lem_228 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem aux_sym_10245 (s : ℤ) : dist (aux_sym_5944 p c (fun v => T.q j (aux_decl_292 E₁ E₂ (c v)) ⊞₂ aux_sym_11024 η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η l • T.G j E₂)) ≤ 7 * l * √(aux_sym_197 η) := by
  have label := AuxNs2008.eq_of_zmod_lem_144 (y := aux_sym_6687.mul (aux_sym_5292 η l) (T.G j)) (T.fld_2596 j hj) hE
  have aux_sym_3679 := T.aux_sym_2384 j hj (aux_decl_114 p c) E₁ E₂ (aux_sym_118 p s) hE ((card_eq_lem_126 hc).symm ▸ hk)
  dsimp only at aux_sym_3679
  rwa [← eq_of_zmod_lem_11 fun v => label (c v), card_eq_lem_126 hc, label] at aux_sym_3679

end aux_sym_4249.aux_sym_1256.aux_sym_5838
