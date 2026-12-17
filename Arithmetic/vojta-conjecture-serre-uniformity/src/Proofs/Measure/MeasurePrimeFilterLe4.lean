module

public import Proofs.Measure.MeasurePrimeEventuallyLe
public import Proofs.Measure.MeasureZmodFilterLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ : Type}

theorem dist_le_lem_191 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_lem_19 x y x y'
theorem dist_lem_17 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_lem_19 x y x' y
theorem aux_le_lem_3726 (x y : W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by simpa [aux_sym_2804] using dist_lem_19 x y 0 0
theorem aux_lem_29839 (Z : aux_sym_1797 → Γ) : AuxNs355.AuxNs2133 {y : W.M.F | aux_sym_34 Z y} := (aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2
theorem dist_le_lem_83 (Z : aux_sym_1797 → Γ) (u u' : W.M.F) : dist (aux_decl_921 Z u) (aux_decl_921 Z u') ≤ dist u u' := by
  simpa [aux_decl_921] using (AuxNs355.aux_lem_19695 (aux_lem_29839 Z)).dist_le_mul u u'
theorem aux_lem_12094 (Z : aux_sym_1797 → Γ) (u : W.M.F) : aux_sym_34 Z (aux_decl_921 Z u) := AuxNs355.aux_sym_5184 (aux_lem_29839 Z) u
theorem aux_eq_lem_14152 {Z : aux_sym_1797 → Γ} {u : W.M.F} (h : aux_sym_34 Z u) : aux_decl_921 Z u = u := AuxNs355.aux_eq_lem_16652 (aux_lem_29839 Z) h
theorem dist_le_lem_187 (Z : aux_sym_1797 → Γ) (u : W.M.F) : dist u (aux_decl_921 Z u) ≤ aux_sym_2804 u :=
  AuxNs355.dist_le_lem_261 (aux_lem_29839 Z) u (aux_lem_5172 Z).1.zero
theorem aux_le_lem_2125 (u u' : W.M.F) : aux_sym_2804 (aux_sym_10645 u) ≤ aux_sym_2804 (aux_sym_10645 u') + dist u u' := by
  have aux_sym_10973 : dist (aux_sym_10645 u) (aux_sym_10645 u') ≤ dist u u' := by
    simpa [aux_sym_10645] using (AuxNs355.aux_lem_19695 (aux_lem_2902.1.aux_sym_571 aux_lem_2902.2)).dist_le_mul u u'
  have := dist_triangle (aux_sym_10645 u) (aux_sym_10645 u') 0
  unfold aux_sym_2804
  linarith
theorem aux_sym_459 {Z : aux_sym_1797 → Γ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) :=
  (aux_lem_5172 Z).1.box x hx y hy
theorem of_nnreal_lem_478 {Z : aux_sym_1797 → Γ} {x : W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) := (aux_lem_5172 Z).1.smul c x hx
theorem of_nnreal_lem_320 [Fintype Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (h : Eqv x) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : auxDef_10189 E Z) (c : ℝ≥0) : aux_sym_34 Z (c • x E) := of_nnreal_lem_478 ((h.aux_sym_35 hE).mono aux_sym_5944) c
theorem of_nnreal_lem_157 [Fintype Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem aux_lem_29449 [Fintype Γ] [AddCommGroup Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (h : Le x (aux_sym_9505 W)) :
    distDef_23 0 x fun E => (1 : ℝ≥0) • aux_sym_9505 W E := by simpa only [one_smul] using aux_sym_85.1 h

theorem aux_eq_lem_3573 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : Indep B A) (hE : auxDef_10189 E A) {u : W.M.F}
    (hu : aux_sym_34 (aux_sym_352 B E) u) : aux_decl_921 A u = aux_decl_921 E u := aux_sym_1126 (aux_lem_20895 h hE) hE hu

def aux_sym_10288 (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem aux_le_lem_2907 (s : Sc) : 0 ≤ aux_sym_10288 s := Real.sqrt_nonneg _
theorem aux_le_lem_4685 {s : Sc} (aux_sym_5952 : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem dist_le_of_log_lem {s : Sc} (aux_sym_5952 : 2 ≤ s.J) {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : aux_sym_297 (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (aux_sym_9505 W Z) (aux_sym_9505 W Z') ≤ 2 * aux_sym_10288 s := by
  have aux_sym_8482 := aux_le_lem_4685 aux_sym_5952
  have aux_sym_2300 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ aux_sym_10288 s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (aux_sym_352 Z Z') ≤ H (aux_sym_352 Z' Z) := aux_le_lem_9674 (h'.aux_sym_352 h) (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have e₁ := (Real.sqrt_le_sqrt (log_le_lem_851 h h' hN)).trans (aux_sym_2300 _ (aux_sym_9130 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (log_le_lem_851 h' h hN'))).trans
    (aux_sym_2300 _ (aux_sym_9130 _) (aux_ne_lem_248 Z Z' ▸ hpr))
  linarith [dist_le_lem_249 (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (aux_sym_5952 : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
include aux_sym_5952 hl hx h
theorem aux_sym_3679 {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') (hpr : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * aux_sym_10288 s := by
  refine (dist_log_le_of_nnreal_lem_4 hx h hE h_step_42058 hpr (aux_le_lem_4685 aux_sym_5952)).trans ?_
  have : 0 < s.J := by linarith
  unfold aux_sym_10288
  gcongr
theorem dist_le_lem_357 {E f : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (hV : Loc V) (hf : auxDef_10189 f V) {τ : ℝ}
    (hpr : aux_sym_297 (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (aux_decl_921 V (x E)) ≤ 2 * δ + 4 * ϱ * aux_sym_10288 s := by
  refine dist_le_lem_79 V (x E) fun g hg => ?_
  have aux_sym_864 : aux_sym_297 (fun ω => aux_decl_574 g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.aux_sym_352 (hV.aux_decl_1006 hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((aux_eq_lem_7317 g loc).trans_le hpr)
    exact aux_eq_lem_4678 fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine aux_sym_3679 aux_sym_5952 hl hx h (hE.aux_decl_574 g) hE ((aux_le_lem_2945 aux_sym_864 hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem aux_eq_lem_14527 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : AuxNs3846 a) (ha : aux_sym_34 Z a)
    (hy : aux_sym_34 Z' y) (hb : aux_sym_34 Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [aux_sym_7494 y b, (dist_eq_lem_62 h hN ha hb hy).2, aux_sym_7494]
theorem dist_le_lem_344 {Γ' : Type} {Z₁ : aux_sym_1797 → Γ'} {Z₂ : aux_sym_1797 → Θ} (h : Indep Z₁ Z₂) {Z : aux_sym_1797 → Γ} {E : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z₁)
    (hE : auxDef_10189 E Z₂) {x y : W.M.F} (hx : aux_sym_34 Z₁ x) (hy : aux_sym_34 Z₂ y) (hN : AuxNs3846 x) (hN₀ : AuxNs3846 (aux_decl_921 Z x)) {D ν : ℝ}
    (hD : aux_sym_2804 x ≤ D) (hν : aux_sym_2804 (aux_sym_10645 (aux_decl_921 E y)) ≤ ν) :
    dist (aux_decl_921 (aux_sym_352 Z E) (x ⊞₂ y)) (aux_decl_921 Z x ⊞₂ aux_decl_921 E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((dist_le_lem_52 h aux_sym_5944 hE hx hy hN hN₀).trans ?_)
  have := (dist_le_lem_187 Z x).trans hD
  have := (aux_sym_6881 x).trans hD
  have := aux_sym_6881 (aux_sym_10645 (aux_decl_921 E y))
  gcongr

end aux_sym_4249.aux_sym_1256.AuxNs1721
