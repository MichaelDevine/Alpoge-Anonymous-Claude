module

public import Proofs.Measure.MeasureFilterDist21
public import Proofs.Measure.MeasureZmodFilterLe30

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs1721
variable {Γ Δ Θ Λ : Type}
theorem dist_le_lem_79 {K : Type} [Field K] {W : AuxStruct53 K} (Z : aux_sym_1797 → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : auxDef_4947, aux_decl_574 g Z = Z → dist (g • x) x ≤ δ) :
    dist x (aux_decl_921 Z x) ≤ δ := by
  let S := aux_sym_472 (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := aux_lem_31132 (G := S) x δ fun g => h g.1 (aux_iff_lem_827.2 g.2)
  have cc := (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2
  exact (dist_le_lem_261 cc x fun g hg => hp ⟨g, aux_iff_lem_827.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace AuxNs5947
theorem aux_eq_lem_16666 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} (h : aux_decl_574 g Z = Z) (hV : auxDef_10189 V Z) :
    aux_decl_574 g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem aux_eq_lem_14362 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z :=
  aux_sym_1069.aux_eq_lem_2021 g Z
theorem aux_eq_lem_908 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  simpa only [inv_inv] using aux_eq_lem_14362 g⁻¹ Z
theorem aux_eq_lem_12612 [Fintype Γ] [AddCommGroup Γ] {E f : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E)
    (h : Indep E Z) (hf : auxDef_10189 f Z) :
    ∃ g : auxDef_4947, aux_decl_574 g E = (fun ω => E ω + f ω) ∧ aux_decl_574 g Z = Z := by
  obtain ⟨κ, hκ⟩ := aux_lem_16945 hf
  obtain ⟨g, hg, keep⟩ := aux_lem_23983 hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem aux_eq_lem_11780 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (h : Indep (aux_sym_352 E₁ E₂) Z) (h₁ : auxDef_10189 f₁ Z) (h₂ : auxDef_10189 f₂ Z) :
    ∃ g : auxDef_4947, aux_decl_574 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ aux_decl_574 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      aux_decl_574 g Z = Z := by
  obtain ⟨g, hg, keep⟩ := aux_eq_lem_12612 hE h (aux_lem_27302 h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem aux_lem_28708 [Fintype Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 E) (h' : AuxNs2909 E') :
    ∃ g : auxDef_4947, aux_decl_574 g E = E' := conj' h.1 h'.1 (aux_lem_22646 h h')
theorem aux_lem_3356 [Fintype Γ] [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := aux_sym_3104.1 h
  simpa only [add_comm] using (shift u' i.symm (aux_lem_22342 E)).1
theorem aux_lem_14674 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hAB : Indep A B)
    (h : Indep (aux_sym_352 A B) Z) : Indep A (aux_sym_352 B Z) :=
  (h.symm.aux_lem_58 hAB).2.mono (aux_lem_22342 A) (aux_lem_27302 (aux_sym_2975 Z B) (aux_sym_10186 Z B))

variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem of_nnreal_lem_157 [Fintype Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem aux_sym_459 {Z : aux_sym_1797 → Γ} {x y : W.M.F} (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z y) : aux_sym_34 Z (x ⊞₂ y) :=
  (aux_lem_5172 Z).1.box _ hx _ hy
theorem of_nnreal_lem_478 {Z : aux_sym_1797 → Γ} {x : W.M.F} (hx : aux_sym_34 Z x) (c : ℝ≥0) : aux_sym_34 Z (c • x) :=
  (aux_lem_5172 Z).1.smul c _ hx
theorem aux_lem_12094 (Z : aux_sym_1797 → Γ) (u : W.M.F) : aux_sym_34 Z (aux_decl_921 Z u) :=
  aux_sym_5184 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) u
theorem dist_le_lem_83 (Z : aux_sym_1797 → Γ) (u u' : W.M.F) : dist (aux_decl_921 Z u) (aux_decl_921 Z u') ≤ dist u u' := by
  have := (aux_lem_19695 ((aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem aux_le_lem_2125 (u u' : W.M.F) : aux_sym_2804 (aux_sym_10645 u) ≤ aux_sym_2804 (aux_sym_10645 u') + dist u u' := by
  have aux_sym_10973 := (aux_lem_19695 ((aux_lem_2902 (X := W.M.F)).1.aux_sym_571 aux_lem_2902.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at aux_sym_10973
  have aux_sym_9805 := dist_triangle (aux_sym_10645 u) (aux_sym_10645 u') 0
  change aux_sym_2804 (aux_sym_10645 u) ≤ dist (aux_sym_10645 u) (aux_sym_10645 u') + aux_sym_2804 (aux_sym_10645 u') at aux_sym_9805
  change dist (aux_sym_10645 u) (aux_sym_10645 u') ≤ _ at aux_sym_10973
  linarith
theorem dist_le_lem_191 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_lem_19 x y x' y
theorem dist_lem_17 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_lem_19 x y x y'
theorem aux_le_lem_3726 (x y : W.M.F) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have := dist_lem_19 x y 0 0
  rwa [aux_sym_4274] at this
theorem dist_le_lem_115 {g : auxDef_4947} {Z : aux_sym_1797 → Γ} (h : auxDef_10189 (aux_decl_574 g Z) Z) (h' : auxDef_10189 Z (aux_decl_574 g Z))
    (u : W.M.F) : dist (g • aux_decl_921 Z u) (aux_decl_921 Z u) ≤ dist (g • u) u := by
  rw [aux_eq_lem_10587, aux_eq_lem_9214 h h']; exact dist_le_lem_83 Z _ _
theorem aux_eq_lem_8637 {Z : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : Indep V Z) (hE : auxDef_10189 E Z)
    {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 V E) u) : aux_decl_921 Z u = aux_decl_921 E u := aux_sym_1126 (aux_lem_20895 h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eq_lem_71 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := aux_lem_28708 hE h_step_42058
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem of_dist_lem_5 {δ : ℝ} {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 (aux_sym_352 E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : distDef_23 δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := aux_lem_28708 hE hF
  obtain ⟨u, u', -⟩ := aux_sym_3104.1 hE
  have e₁ : F = aux_decl_574 g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = aux_decl_574 g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => aux_decl_574 g E ω + aux_decl_574 g E' ω) = aux_decl_574 g fun ω => E ω + E' ω from rfl,
    ← hx g _ (aux_lem_3356 hE), ← hx g E u, ← hy g E' u', ← aux_sym_5795, ← aux_sym_5795, _root_.dist_smul]
theorem aux_lem_21220 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {Z : aux_sym_1797 → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : AuxNs1023 δ x Z f y) (g : auxDef_4947) : AuxNs1023 δ x (aux_decl_574 g Z) f (g • y) := by
  intro E hE hi
  have u := hE.aux_decl_574 g⁻¹
  have i := hi.aux_decl_574 g⁻¹
  rw [aux_eq_lem_908] at i
  have e : aux_decl_574 g (fun ω => aux_decl_574 g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (aux_decl_574 g Z ω) :=
    funext fun ω => congrArg (· + f (aux_decl_574 g Z ω)) (congrFun (aux_eq_lem_14362 g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, aux_sym_5795, aux_sym_5795, hx g _ u,
    hx g (fun ω => aux_decl_574 g⁻¹ E ω + f (Z ω)) s, e, aux_eq_lem_14362] at this
variable [W.IsDense]
theorem dist_log_le_of_nnreal_lem_6 {δ τ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E')
    (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have aux_sym_2300 := log_card_le_lem_33 ((hE.1.aux_sym_352 h_step_42058.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have aux_sym_1626 : (aux_sym_297 fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ aux_sym_352 E E') ω ≠ 0) =
      aux_sym_297 fun ω => E ω ≠ E' ω := aux_eq_lem_4678 fun ω => sub_ne_zero
  rw [aux_sym_1626] at aux_sym_2300
  have p0 := aux_sym_1069.aux_sym_9130 fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (aux_sym_2300.trans (by nlinarith))
  have := AuxNs462 hx h hE h_step_42058
  nlinarith [ϱ.2]
theorem log_card_le_lem_110 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (h : Le x (aux_sym_9505 W)) {E : aux_sym_1797 → Γ}
    (hE : AuxNs2909 E) : aux_sym_2804 (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := aux_le_lem_7037 hx.eqv (aux_lem_8376 (W := W)) (aux_sym_85.1 h) hE
  rw [(aux_iff_lem_2107 (x E)).1 (hx.aux_sym_3123 E hE), aux_eq_zero_lem_2150, add_zero, add_zero] at this
  rwa [← hE.H, ← aux_eq_lem_12804 (W := W) hE.1, Real.sqrt_sq (aux_sym_6881 _)]
end Order
def AuxNs4543 (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem AuxNs4543.aux_sym_3679 [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : AuxNs4543 Γ τ κ)
    {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
    {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [dist_log_le_of_nnreal_lem_6 hx h hE h_step_42058 hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem AuxNs4543.aux_sym_8290 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : AuxNs4543 Γ τ κ)
    {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E)
    {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (h_step_42058 : AuxNs2909 E') (hτ : aux_sym_297 (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.aux_sym_3679 hx (aux_sym_85.1 h) hE h_step_42058 hτ

theorem aux_eq_lem_14527 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (hAB : Indep A B)
    (h : Indep (aux_sym_352 A B) Z) {a b c d : W.M.F} (aux_sym_2268 : AuxNs3846 a) (fa : aux_sym_34 A a) (nb : AuxNs3846 b)
    (fb : aux_sym_34 B b) (aux_sym_3081 : aux_sym_34 Z c) (fd : aux_sym_34 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := aux_lem_14674 hAB h
  have gb := fb.mono (aux_sym_10186 B Z)
  have gc := aux_sym_3081.mono (aux_sym_2975 B Z)
  have aux_sym_1573 := fd.mono (aux_sym_2975 B Z)
  rw [← (dist_eq_lem_62 iA aux_sym_2268 fa gb (aux_sym_459 gc aux_sym_1573)).2, aux_sym_7494 (b ⊞₂ d),
    ← (dist_eq_lem_62 iA aux_sym_2268 fa gc (aux_sym_459 gb aux_sym_1573)).2, aux_sym_7494 c d,
    (dist_eq_lem_62 (aux_lem_28188 h (aux_sym_2975 A B)) nb fb fd aux_sym_3081).2, aux_sym_7494 _ c]
theorem aux_eq_lem_10843 {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} {C : aux_sym_1797 → Λ}
    (hAB : Indep A B) (h : Indep (aux_sym_352 A B) Z) (hC : auxDef_10189 C Z) {a b u : W.M.F} (aux_sym_2268 : AuxNs3846 a)
    (fa : aux_sym_34 A a) (nb : AuxNs3846 b) (fb : aux_sym_34 B b) (hu : aux_sym_34 Z u) :
    aux_decl_921 (aux_sym_352 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ aux_decl_921 C u := by
  have iA := aux_lem_14674 hAB h
  rw [← (dist_eq_lem_62 iA aux_sym_2268 fa (fb.mono (aux_sym_10186 B Z)) (hu.mono (aux_sym_2975 B Z))).2]
  exact aux_eq_lem_3106 iA (aux_lem_28188 h (aux_sym_2975 A B)) hC aux_sym_2268 fa nb fb hu
end AuxNs5947
end aux_sym_4249.aux_sym_1256
