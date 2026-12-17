module

public import Proofs.ZMod.AlgHomZmodPrime3
import Proofs.Finset.NnrealFinset20
import Proofs.Measure.MeasureZmodPrime109

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_5838
open aux_sym_10020 AuxNs6234
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ} {η l : ℝ}

theorem eq_of_zmod_lem_228 (x y : aux_sym_6687 W n) {α : ℝ} (hα : 0 ≤ α) (E : aux_sym_1797 → ZMod (p ^ n)) :
    auxDef_3367 α (x E) (y E) = aux_sym_4646 x y α.toNNReal E := by
  rw [auxDef_3367, aux_sym_4646, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem aux_eq_lem_4154 (x y : aux_sym_6687 W n) : aux_sym_4646 x y 1 = y := funext fun E => by simp [aux_sym_4646]

theorem aux_lem_5438 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    ∃ E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (aux_sym_352 E E') := by
  obtain ⟨E', h_step_42058, hind⟩ := aux_lem_9289 (ZMod (p ^ n)) hE.1
  exact ⟨E', aux_sym_3104.2 ⟨hE, h_step_42058, hind.symm⟩⟩

variable [W.IsDense] {D : AuxNs413 W}

theorem aux_lem_24218 (D : AuxNs413 W) (hp : 3 ≤ p) : AuxNs3858 (0 : W.M.F) := by
  simpa using D.aux_sym_11003 hp
    (aux_lem_25377 (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem aux_lem_27662 {x y : aux_sym_6687 W n} (hx : AuxStruct273 x) (hy : Eqv y) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) :
    aux_sym_2804 (x (aux_decl_292 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = aux_sym_2804 (x E₁) ^ 2 + aux_sym_2804 (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := aux_sym_3104.1 (aux_lem_31063 hE s)
  have key := (dist_eq_lem_155 hind (hx.aux_sym_3123 _ hL) (fun q _ => (aux_eq_zero_lem_1076 q).le)
    (by simpa using hx.aux_sym_3123 _ hL) (hx.eqv.aux_sym_35 hL) (aux_lem_5172 _).1.zero (hy.aux_sym_35 h₂)
    (aux_lem_5172 _).1.zero).1
  have e := aux_eq_lem_16245 hx.eqv hL (aux_sym_3104.1 hE).1
  simp only [aux_sym_4274, aux_sym_2804] at key e ⊢; rw [key, e]

variable (T : AuxNs218 D n η l) {j : ℕ}

theorem of_zmod_lem_108 (hp : 3 ≤ p) (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs3858 (T.G j E) := by
  obtain ⟨E', h_step_42058⟩ := aux_lem_5438 hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [aux_sym_4646] using (T.aux_sym_11003 j h 0 zero_le_one E E' h_step_42058).1
  · cases j with
    | zero => rw [T.aux_sym_478]; exact aux_lem_24218 D hp
    | succ m => simpa [aux_eq_lem_4154] using (T.aux_sym_11003 m m.lt_succ_self 1 le_rfl E E' h_step_42058).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem aux_sym_8891 (h : aux_sym_5591 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 E) : AuxNs3858 (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) ∧
      aux_sym_2804 (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * aux_sym_197 η ∧
      dist (auxDef_3367 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * aux_sym_197 η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.aux_sym_8949 j hj _ ha _ ha E hE
  have m1 := T.aux_sym_8949 j hj _ ha 1 le_rfl E hE
  have o := T.aux_sym_8949 j hj 1 le_rfl 1 le_rfl E hE
  rw [aux_eq_lem_4154] at m1 o
  rw [eq_of_zmod_lem_228 _ _ hα.1, dist_lem, ← aux_sym_2604, ← aux_sym_2604, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.aux_sym_11003 j hj _ ha E _ (aux_lem_5438 hE).choose_spec).1, ?_, by push_cast; ring⟩
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) aux_sym_6643, mul_nonneg (sub_nonneg.2 hα.2) aux_sym_6643]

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
  have aux_sym_843 : aux_sym_118 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [aux_sym_118]
  have aux_sym_6009 : AuxNs2008 r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.aux_sym_2203 j hj, T.aux_sym_3470 j hj]
  have h_step_3749 := (aux_sym_6009.smul l.toNNReal).eq_of_zmod_lem_144 hE
  have hu : u = aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 (aux_sym_6687.mul l.toNNReal r) (aux_sym_6687.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← aux_sym_843, ← aux_eq_lem_3067]; exact eq_of_zmod_lem_11 (fun i => h_step_3749 _) 6
  obtain ⟨split, aux_sym_3123, h_step_26491⟩ := T.aux_sym_9155 j hj r hr E₁ E₂ hE
  have h_step_24714 := (show AuxNs2008 (T.q j) (aux_sym_6687.mul (aux_sym_5292 η l) (T.G j)) from T.fld_2596 j hj).eq_of_zmod_lem_144 hE 6
  rw [aux_sym_843] at h_step_24714
  refine ⟨hu ▸ aux_sym_3123, by rw [hu]; exact h_step_26491.trans h_step_24714, fun {Δ} Z y aux_sym_5944 hy => ?_⟩
  have inj := aux_injective_lem_112 (zmod_injective_lem_8 (p := p) hp)
  let w := Function.extend (fun i => aux_sym_118 p (aux_sym_1186 i : ℤ)) y 0
  have fix : ∀ t ∈ aux_sym_1150 p, aux_sym_34 Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (aux_lem_5172 Z).1.zero]
  rw [eq_of_zmod_lem_11 (w := fun t => aux_sym_5829 (aux_sym_6687.mul l.toNNReal r) (aux_sym_6687.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (h_step_3749 _) (inj.extend_apply y 0 i)),
    eq_of_zmod_lem_11 (w := w) (fun i => inj.extend_apply y 0 i), aux_eq_lem_3067, aux_sym_843, split Z w _ _ aux_sym_5944 fix, hu]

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
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_40811 : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (aux_sym_197 η), h.aux_sym_5122.1, h.aux_sym_5940])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans h_step_40811
  have h_step_53354 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := card_eq_lem_126 hc
  obtain ⟨n1, -, d1⟩ := T.aux_sym_4599 j hj _ ha (aux_decl_114 p c) E₁ E₂ (aux_sym_118 p s) hE
    (by rw [card, h_step_53354]; exact (div_le_iff₀' kpos).1 hα)
  have sh : AuxNs2008 (aux_sym_4646 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.aux_sym_8709 j hj _ ha
  have aux_sym_1878 : ∀ i, aux_sym_2232 η l • aux_sym_5829 (aux_sym_4646 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (aux_sym_118 p (c i)) =
      x i := fun i => by rw [sh.eq_of_zmod_lem_144 hE, ← eq_of_zmod_lem_228 _ _ α0]
  have m1 := (T.aux_sym_2680 j hj _ ha).1
  have h_step_44506 := T.aux_sym_10068 j hj.le
  rw [eq_of_zmod_lem_11
    (w := fun t => aux_sym_2232 η l • aux_sym_5829 (aux_sym_4646 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) aux_sym_1878]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [aux_sym_2232] at *
    rw [n1, ← aux_sym_1878 v, aux_eq_lem_14871, aux_eq_lem_14871, mul_pow, mul_pow, mul_pow, sh.eq_of_zmod_lem_144 hE, sh.eq_of_zmod_lem_144 hE,
      aux_lem_27662 m1 h_step_44506.eqv hE, aux_lem_27662 m1 h_step_44506.eqv hE, h_step_53354]
    have b : 0 ≤ lo η l ∧ lo η l ≤ aux_sym_231 η l := by
      unfold lo aux_sym_231; constructor <;> nlinarith [h.aux_decl_269, h.aux_sym_5940, h.aux_sym_2271]
    have : 0 ≤ lo η l * (aux_sym_231 η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, h_step_53354, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have aux_sym_1112 := T.aux_sym_2680 j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have aux_sym_8936 := AuxNs2008.trans (fun L L' => T.aux_sym_8709 j hj _ hsub L L')
      (T.aux_sym_2680 j hj _ hsub).1.eqv h_step_44506 aux_sym_1112.1.eqv aux_sym_1112.2.2
    rwa [aux_sym_8936.eq_of_zmod_lem_144 hE, sub, inv, ← eq_of_zmod_lem_228 _ _ (sub_nonneg.2 h_step_40811),
      ← eq_of_zmod_lem_228 _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem aux_sym_10245 (s : ℤ) :
    dist (aux_sym_5944 p c (fun v => T.q j (aux_decl_292 E₁ E₂ (c v)) ⊞₂ aux_sym_11024 η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η l • T.G j E₂)) ≤ 7 * l * √(aux_sym_197 η) := by
  have sh : AuxNs2008 (T.q j) (aux_sym_6687.mul (aux_sym_5292 η l) (T.G j)) := T.fld_2596 j hj
  have card := card_eq_lem_126 hc
  have key := T.aux_sym_2384 j hj (aux_decl_114 p c) E₁ E₂ (aux_sym_118 p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.eq_of_zmod_lem_144 hE] at key
  rwa [eq_of_zmod_lem_11 (w := aux_sym_5829 (T.q j) (aux_sym_6687.mul (aux_sym_5292 η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (aux_decl_292 E₁ E₂ (c v)) ⊞₂ aux_sym_11024 η l • T.G j E₂) (fun i => sh.eq_of_zmod_lem_144 hE (c i)) s]

end aux_sym_4249.aux_sym_1256.aux_sym_5838
