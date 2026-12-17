module

public import Proofs.Measure.MeasureFilterDistEqZero
import Proofs.Topology.SubgroupFilterContinuousLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs6234
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ Δ Θ Γ' Δ' : Type}

def AuxNs1023 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (aux_sym_1797 → Γ) → W.M.F) (Z : aux_sym_1797 → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, AuxNs2909 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def distDef_23 [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (aux_sym_1797 → Γ) → W.M.F) : Prop :=
  ∀ E E', AuxNs2909 (aux_sym_352 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (aux_sym_1797 → Γ) → W.M.F) : Prop :=
  ∀ E E', AuxNs2909 (aux_sym_352 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure AuxStruct273 [Fintype Γ] (x : (aux_sym_1797 → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  aux_sym_3123 : ∀ E, AuxNs2909 E → AuxNs3846 (x E)

variable [W.IsDense]
private theorem aux_eq_lem_5489 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 Z x)
    (hy : aux_sym_34 Z' y) (hu : aux_sym_34 Z' u) : aux_sym_6129 (x ⊞₂ y) u = aux_sym_6129 y u := by
  have zero : AuxNs3846 (0 : W.M.F) := fun p _ => (aux_eq_zero_lem_1076 p).le
  simpa using (dist_eq_lem_155 h hN zero ((aux_sym_4274 x).symm ▸ hN) hx (aux_lem_5172 Z).1.zero hy hu).2.1

private theorem dist_le_of_finset_lem_4 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (hZ' : DependsOn Z' (I' : Set aux_sym_247)) {x y u : W.M.F} (hx : AuxNs6681 I x)
    (hy : AuxNs6681 I' y) (hN : AuxNs3846 x) (hu : aux_sym_34 (aux_sym_352 Z Z') u) :
    dist x (aux_decl_921 Z x) - aux_sym_2804 (aux_sym_10645 y) ≤ dist (x ⊞₂ y) u := by
  have cc := (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2
  have aux_sym_10973 := (aux_lem_19695 ((of_finset_lem_31 (X := W.M.F) I).1.aux_sym_571 (of_finset_lem_31 I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (finsetDef_238 I _) (finsetDef_238 I _) ≤ _ at aux_sym_10973
  rw [aux_eq_lem_12863 hd hN hx hy, eq_of_finset_lem_78 hd aux_sym_5944 hZ' hu, NNReal.coe_one, one_mul] at aux_sym_10973
  have aux_sym_3679 : dist x (aux_decl_921 Z x) ≤ dist x (aux_decl_921 Z u) := dist_le_lem_261 cc x (aux_sym_5184 cc u)
  have aux_sym_9805 := dist_triangle x (x ⊞₂ aux_sym_10645 y) (aux_decl_921 Z u)
  rw [dist_eq_lem_127] at aux_sym_9805
  linarith

theorem dist_le_of_finset_lem_10 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247))
    (hZ' : DependsOn Z' (I' : Set aux_sym_247)) {x y : W.M.F} (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y) (hN : AuxNs3846 x)
    (hN₀ : AuxNs3846 (aux_decl_921 Z x)) : dist (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) (aux_decl_921 Z x ⊞₂ aux_decl_921 Z' y) ^ 2 ≤
      2 * dist x (aux_decl_921 Z x) * aux_sym_2804 (aux_sym_10645 (aux_decl_921 Z' y)) := by
  obtain ⟨cone, closed⟩ := aux_lem_5172 (X := W.M.F) (aux_sym_352 Z Z')
  obtain ⟨fx, aux_sym_10903, -⟩ := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 x
  obtain ⟨aux_sym_10730, aux_sym_4960, -⟩ := dist_le_lem_121 (aux_lem_5172 Z').1 (aux_lem_5172 Z').2 y
  have aux_sym_3843 := dist_eq_lem_30 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 x
  change aux_sym_34 Z (aux_decl_921 Z x) at fx
  change aux_sym_34 Z' (aux_decl_921 Z' y) at aux_sym_10730
  change aux_sym_6129 x (aux_decl_921 Z x) = aux_sym_2804 (aux_decl_921 Z x) ^ 2 at aux_sym_10903
  change aux_sym_6129 y (aux_decl_921 Z' y) = aux_sym_2804 (aux_decl_921 Z' y) ^ 2 at aux_sym_4960
  change _ = aux_sym_2804 (aux_decl_921 Z x) ^ 2 + dist x (aux_decl_921 Z x) ^ 2 at aux_sym_3843
  generalize hx₀ : aux_decl_921 Z x = x₀ at *
  generalize hy₀ : aux_decl_921 Z' y = y₀ at *
  have h_step_29330 := fx.aux_sym_7447 aux_sym_5944
  have aux_sym_2173 := aux_sym_10730.aux_sym_7447 hZ'
  have step₁ : aux_sym_2804 (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) ≤ aux_sym_2804 (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y₀)) :=
    aux_le_lem_3648 cone closed fun u hu => hy₀ ▸ le_of_finset_lem_148 hd hZ' hN hx hy fun g J hg r aux_sym_5952 =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.eq_of_finset_lem_117 r aux_sym_5952 aux_sym_5944) ω) (congrFun hg ω))
  have aux_sym_3399 := dist_le_of_finset_lem_4 hd aux_sym_5944 hZ' hx aux_sym_2173 hN (aux_sym_5184 (cone.aux_sym_571 closed) (x ⊞₂ y₀))
  have aux_sym_10818 := dist_eq_lem_30 cone closed (x ⊞₂ y₀)
  rw [hx₀] at aux_sym_3399
  rw [aux_eq_lem_15214, eq_zero_of_finset_lem_24 hd hN hx aux_sym_2173] at aux_sym_10818
  have step₂ : aux_sym_2804 (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      aux_sym_2804 x₀ ^ 2 + aux_sym_2804 y₀ ^ 2 + 2 * dist x x₀ * aux_sym_2804 (aux_sym_10645 y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := aux_sym_6881 (aux_sym_10645 y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | aux_sym_34 (aux_sym_352 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [aux_decl_921]
    rcases le_total (dist x x₀) (aux_sym_2804 (aux_sym_10645 y₀)) with h | h <;> nlinarith
  have h_step_24877 : aux_sym_2804 x₀ ^ 2 + aux_sym_2804 y₀ ^ 2 ≤ aux_sym_6129 (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := aux_lem_27896 (x ⊞₂ y) x₀ y₀
    have h₂ := aux_lem_27896 x₀ x y
    have h₃ := aux_lem_27896 y₀ x y
    rw [eq_zero_of_finset_lem_24 hd hN₀ h_step_29330 hy, aux_sym_876 x₀, aux_sym_876 x₀] at h₂
    rw [aux_sym_876 y₀, aux_sym_876 y₀, aux_sym_876 y₀, eq_zero_of_finset_lem_24 hd hN hx aux_sym_2173] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | aux_sym_34 (aux_sym_352 Z Z') v} :=
    cone.box _ (fx.mono (aux_sym_10186 Z Z')) _ (aux_sym_10730.mono (aux_sym_2975 Z Z'))
  have aux_sym_3679 := (dist_le_lem_121 cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [aux_eq_lem_15214, eq_zero_of_finset_lem_24 hd hN₀ h_step_29330 aux_sym_2173, dist_comm] at aux_sym_3679
  have sq := pow_le_pow_left₀ (aux_sym_6881 _) step₁ 2
  rw [aux_decl_921] at sq ⊢
  linarith
theorem dist_le_lem_52 {Z₁ : aux_sym_1797 → Γ'} {Z₂ : aux_sym_1797 → Δ'} (h : Indep Z₁ Z₂) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z₁)
    (hZ' : auxDef_10189 Z' Z₂) {x y : W.M.F} (hx : aux_sym_34 Z₁ x) (hy : aux_sym_34 Z₂ y) (hN : AuxNs3846 x) (hN₀ : AuxNs3846 (aux_decl_921 Z x)) :
    dist (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) (aux_decl_921 Z x ⊞₂ aux_decl_921 Z' y) ^ 2 ≤
      2 * dist x (aux_decl_921 Z x) * aux_sym_2804 (aux_sym_10645 (aux_decl_921 Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := aux_lem_24768 h
  have := dist_le_of_finset_lem_10 hd (aux_lem_20517 h₁ (aux_lem_9686 aux_sym_5944 g)) (aux_lem_20517 h₂ (aux_lem_9686 hZ' g))
    ((hx.smul g).aux_sym_7447 h₁) ((hy.smul g).aux_sym_7447 h₂) (hN.g g) (aux_eq_lem_10587 g Z x ▸ hN₀.g g)
  rwa [← aux_sym_5795, ← aux_eq_lem_10587, ← aux_eq_lem_10587, ← aux_sym_5795, (aux_eq_lem_6955 g _).1, _root_.dist_smul g,
    show aux_sym_352 (aux_decl_574 g Z) (aux_decl_574 g Z') = aux_decl_574 g (aux_sym_352 Z Z') from rfl, ← aux_eq_lem_10587, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem aux_eq_lem_14152 {Z : aux_sym_1797 → Γ} {x : W.M.F} (h : aux_sym_34 Z x) : aux_decl_921 Z x = x :=
  aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) h
theorem aux_eq_lem_11515 {Z₁ : aux_sym_1797 → Γ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'} (h : Indep Z₁ Z₃) (aux_sym_5944 : auxDef_10189 Z Z₃) {x₁ u : W.M.F}
    (n₁ : AuxNs3846 x₁) (f₁ : aux_sym_34 Z₁ x₁) (hu : aux_sym_34 Z₃ u) : aux_decl_921 (aux_sym_352 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ aux_decl_921 Z u := by
  have := dist_le_lem_52 h (aux_lem_22342 Z₁) aux_sym_5944 f₁ hu n₁ ((aux_eq_lem_14152 f₁).symm ▸ n₁)
  rw [aux_eq_lem_14152 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem aux_eq_lem_2134 {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'} (h : Indep Z₂ Z₃) (aux_sym_5944 : auxDef_10189 Z Z₃) {x₂ u : W.M.F}
    (n₂ : AuxNs3846 x₂) (f₂ : aux_sym_34 Z₂ x₂) (hu : aux_sym_34 Z₃ u) : aux_decl_921 Z (x₂ ⊞₂ u) = aux_decl_921 Z u :=
  aux_eq_lem_6754 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 fun _ aux_sym_6589 => aux_eq_lem_5489 h n₂ f₂ hu (aux_sym_34.mono aux_sym_6589 aux_sym_5944)
theorem aux_eq_lem_3106 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'} (h₁ : Indep Z₁ (aux_sym_352 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (aux_sym_5944 : auxDef_10189 Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : AuxNs3846 x₁) (f₁ : aux_sym_34 Z₁ x₁) (n₂ : AuxNs3846 x₂) (f₂ : aux_sym_34 Z₂ x₂)
    (hu : aux_sym_34 Z₃ u) : aux_decl_921 (aux_sym_352 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ aux_decl_921 Z u := by
  rw [aux_eq_lem_11515 h₁ (fun _ _ e => aux_sym_5944 _ _ (congrArg Prod.snd e)) n₁ f₁
    ((aux_lem_5172 _).1.box _ (f₂.mono (aux_sym_10186 Z₂ Z₃)) _ (hu.mono (aux_sym_2975 Z₂ Z₃))), aux_eq_lem_2134 h₂ aux_sym_5944 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem aux_sym_85 {x y : (aux_sym_1797 → Γ) → W.M.F} : Le x y ↔ distDef_23 0 x y := by simp only [Le, distDef_23, dist_le_zero]
omit [W.IsDense] in
theorem aux_iff_lem_910 {δ : ℝ} {x y : (aux_sym_1797 → Γ) → W.M.F} : distDef_23 δ x y ↔ ∀ E', AuxNs2909 E' → AuxNs1023 δ x E' id (y E') :=
  ⟨fun h E' h_step_42058 E hE hi => h E E' (aux_sym_3104.2 ⟨hE, h_step_42058, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := aux_sym_3104.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem of_dist_lem_10 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {Z : aux_sym_1797 → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : aux_sym_34 Z y) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : AuxNs1023 δ x Z f y := by
  intro E' h_step_42058 hi'
  obtain ⟨g, rfl, keep⟩ := AuxNs6234.aux_lem_28708 hE h_step_42058 hi hi'
  rw [← _root_.dist_smul g, aux_sym_5795, aux_sym_5795, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have aux_sym_864 : aux_decl_574 g (fun ω => E ω + f (Z ω)) = fun ω => aux_decl_574 g E ω + f (aux_decl_574 g Z ω) := rfl
  rwa [aux_sym_864, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (aux_sym_1797 → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← aux_sym_7451, ← aux_sym_7451, h E E' hE]
omit [W.IsDense] in
theorem aux_lem_10197 : Le (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) (aux_sym_9505 W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := aux_sym_3104.1 hE
  rw [← (aux_sym_9780 ind).1, ← (aux_sym_9780 (shift u ind fun c => c).2).1]
  exact aux_eq_lem_12077 (aux_lem_24822 (fun p : Γ × Γ => (p.1 + p.2, p.2)) (aux_sym_352 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem aux_lem_8376 : AuxStruct273 (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) := ⟨aux_lem_13833, fun _ hE => aux_lem_13361 hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.aux_lem_143 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 (aux_sym_352 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, aux_sym_6283⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (aux_sym_3104.2 ⟨v, u', aux_sym_6283⟩)).trans ih
theorem AuxNs1023.box {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) {Z : aux_sym_1797 → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') (h : AuxNs1023 δ x Z f y) : AuxNs1023 δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(dist_eq_lem_62 hi (hx.aux_sym_3123 E hE) (hx.eqv.aux_sym_35 hE) hy hy').2,
    (dist_eq_lem_62 ind (hx.aux_sym_3123 _ v) (hx.eqv.aux_sym_35 v) hy hy').2]
  exact (dist_lem_19 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.of_nnreal_lem_47 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ h_step_25787 : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E) (h_step_2350 : ϱ ≤ h_step_25787) :
    Le x fun E => h_step_25787 • aux_sym_9505 W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le h_step_2350
  rw [← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262, h E E' hE]
theorem aux_le_lem_4315 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (hf : Le x x) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {u : W.M.F}
    (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := aux_lem_9289 Γ (hE.1.aux_sym_352 (of_finset_lem_335 I).1)
  obtain ⟨v, aux_sym_6283⟩ := shift hD ind Prod.fst
  have aux_sym_4002 := hI.mono (aux_sym_2975 E (aux_sym_9859 I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (aux_sym_3104.2 ⟨hE, hD, (aux_lem_16236 ind).symm⟩)
  have low := aux_lem_27896 u (x fun ω => D ω + E ω) (x D)
  rw [aux_sym_876 u, aux_sym_876 u, aux_sym_876 u, aux_eq_zero_lem_338 aux_sym_6283 (hx.aux_sym_3123 _ v) (hx.eqv.aux_sym_35 v) aux_sym_4002,
    aux_eq_zero_lem_338 ind (hx.aux_sym_3123 _ hD) (hx.eqv.aux_sym_35 hD) aux_sym_4002, sum, flat, aux_sym_7494,
    aux_eq_lem_5489 ind (hx.aux_sym_3123 _ hD) (hx.eqv.aux_sym_35 hD) ((hx.eqv.aux_sym_35 hE).mono (aux_sym_10186 E _)) aux_sym_4002] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem of_nnreal_lem_124 {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (ϱ : ℝ≥0) : aux_sym_34 Z (ϱ • aux_sym_9505 W Z) :=
  (aux_lem_5172 Z).1.smul ϱ _ (aux_sym_9660 aux_sym_5944)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem eq_of_nnreal_lem_41 {D : aux_sym_1797 → Γ} {T : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Δ} (h : Indep D T) (aux_sym_5944 : auxDef_10189 Z T) {a : W.M.F}
    (ha : aux_sym_34 T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • aux_sym_9505 W (aux_sym_352 D Z) = (a ⊞₂ ϱ • aux_sym_9505 W D) ⊞₂ ϱ • aux_sym_9505 W Z ∧
      a ⊞₂ ϱ • aux_sym_9505 W (aux_sym_352 D Z) = ϱ • aux_sym_9505 W D ⊞₂ (a ⊞₂ ϱ • aux_sym_9505 W Z) := by
  have n := (aux_lem_13361 (W := W) h.1).smul ϱ
  have aux_sym_403 := (of_nnreal_lem_124 (W := W) (h.2.1.aux_decl_1006 aux_sym_5944) ϱ).mono aux_sym_5944
  have e₁ := (dist_eq_lem_62 h n (of_nnreal_lem_124 h.1 ϱ) ha aux_sym_403).2
  have e₂ := (dist_eq_lem_62 h n (of_nnreal_lem_124 h.1 ϱ) aux_sym_403 ha).2
  rw [← aux_sym_7451, ← (aux_sym_9780 (h.mono (aux_lem_22342 D) aux_sym_5944)).1, aux_sym_7494 _ a, aux_sym_7494 _ a] at e₂
  exact ⟨by rw [← e₂, e₁, aux_sym_7494 _ a], e₂.symm⟩
private theorem dist_le_of_nnreal_lem_19 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (t : aux_sym_311 A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • aux_sym_9505 W (aux_sym_352 D Z)) (x A ⊞₂ ϱ • aux_sym_9505 W (aux_sym_352 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(eq_of_nnreal_lem_41 t.aux_lem_21756 (aux_sym_2975 _ Z) ((hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 _ Z)) ϱ).1,
    (eq_of_nnreal_lem_41 t'.aux_lem_21756 (aux_sym_2975 _ Z) ((hx.aux_sym_35 t'.fld_1142).mono (aux_sym_10186 _ Z)) ϱ).1]
  exact (dist_lem_19 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.aux_sym_4795)
theorem of_nnreal_lem_15 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (κ : Δ → Γ) : AuxNs1023 (2 * δ) x Z κ (ϱ • aux_sym_9505 W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := aux_lem_15347 hE hi
  have h_step_44268 := dist_le_of_nnreal_lem_19 hx h t
  have move₂ := dist_le_of_nnreal_lem_19 hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 (fun ω => D ω + -κ (Z ω)) Z) = aux_sym_9505 W (aux_sym_352 D Z) :=
    aux_eq_lem_12077 (aux_lem_24822 (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (aux_sym_352 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [aux_sym_1626, sum] at move₂
  have f₁ : aux_sym_34 (aux_sym_352 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.aux_sym_35 (shift hE hi κ).1).mono (aux_lem_24822 (fun p : Γ × Δ => p.1 + κ p.2) (aux_sym_352 E Z))
  have f₂ : aux_sym_34 (aux_sym_352 E Z) (x E) := (hx.aux_sym_35 hE).mono (aux_sym_10186 E Z)
  have aux_sym_403 := (of_nnreal_lem_124 (W := W) aux_sym_5944 ϱ).mono (aux_sym_2975 E Z)
  rw [← (dist_eq_lem_62 t.aux_lem_21756 ((aux_lem_13361 t.fld_2846.1).smul ϱ) (of_nnreal_lem_124 t.fld_2846.1 ϱ)
      ((aux_lem_5172 _).1.box _ f₁ _ aux_sym_403) ((aux_lem_5172 _).1.box _ f₂ _ aux_sym_403)).1,
    ← (eq_of_nnreal_lem_41 t.aux_lem_21756 (aux_sym_2975 E Z) f₁ ϱ).2, ← (eq_of_nnreal_lem_41 t.aux_lem_21756 (aux_sym_2975 E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem eq_of_nnreal_lem_301 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E) {E : aux_sym_1797 → Γ}
    {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • aux_sym_9505 W Z = x E ⊞₂ ϱ • aux_sym_9505 W Z :=
  dist_le_zero.1 ((of_nnreal_lem_15 hx (aux_sym_85.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem aux_eq_lem_421 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {z : W.M.F} (hz : aux_sym_34 Z z) (t : aux_sym_311 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 A Z)
  have aux_sym_403 := hz.mono (aux_sym_2975 A Z)
  have n := hy.aux_sym_3123 D t.fld_2846
  have aux_sym_10730 := hy.eqv.aux_sym_35 t.fld_2846
  exact ⟨by rw [(dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 fx aux_sym_403).2, aux_sym_7494 (y D)],
    by rw [aux_sym_7494 (x A), (dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 aux_sym_403 fx).2]⟩
set_option linter.unusedVariables false in
theorem aux_sym_1065 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) (h : Le x y) {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : aux_sym_34 Z z) (h' : AuxNs1023 0 y Z f z) : AuxNs1023 0 x Z f z := by
  have h_step_44268 : ∀ {A D : aux_sym_1797 → Γ}, aux_sym_311 A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(aux_eq_lem_421 hx hy hz t).1, (aux_eq_lem_421 hx hy hz (t.left Prod.fst)).1, h _ _ t.aux_sym_4795]
  have move₂ : ∀ {A D : aux_sym_1797 → Γ}, aux_sym_311 A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(aux_eq_lem_421 hx hy hz t).2, (aux_eq_lem_421 hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.fld_2846 t.aux_sym_2109)]
  intro E hE hi
  obtain ⟨D, t⟩ := aux_lem_15347 hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← h_step_44268 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      h_step_44268 (t.right f), move₂ t]
  have f₁ : aux_sym_34 (aux_sym_352 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aux_sym_35 (shift hE hi f).1).mono (aux_lem_24822 (fun p : Γ × Δ => p.1 + f p.2) (aux_sym_352 E Z))
  have aux_sym_403 := hz.mono (aux_sym_2975 E Z)
  rw [← (dist_eq_lem_62 t.aux_lem_21756 (hy.aux_sym_3123 D t.fld_2846) (hy.eqv.aux_sym_35 t.fld_2846) ((aux_lem_5172 _).1.box _ f₁ _ aux_sym_403)
    ((aux_lem_5172 _).1.box _ ((hx.aux_sym_35 hE).mono (aux_sym_10186 E Z)) _ aux_sym_403)).1, comm, dist_self]
theorem Le.trans {x y z : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := aux_sym_85.2 (aux_iff_lem_910.2 fun E hE => aux_sym_1065 hx hy h hE.1 (hz.aux_sym_35 hE) (aux_iff_lem_910.1 (aux_sym_85.1 h') E hE))

omit [W.IsDense] in
private theorem dist_le_lem_254 {D V : aux_sym_1797 → Γ} (hD : AuxNs2909 D) (hV : Loc V) (hD' : AuxNs2909 fun ω => D ω + V ω) :
    dist (aux_sym_9505 W fun ω => D ω + V ω) (aux_sym_9505 W D) ≤ 2 * √(H V) := by
  have aux_sym_9001 : H (aux_sym_352 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (aux_le_lem_9674 (hD.1.aux_sym_352 hV) (aux_lem_24822 (fun p : Γ × Γ => (p.1 + p.2, p.1)) (aux_sym_352 D V))).trans (aux_le_lem_268 hD.1 hV)
  have aux_sym_1626 : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (aux_sym_352 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_le_lem_249 (W := W) hD'.1 hD.1
  rw [aux_sym_1626] at this
  linarith
theorem AuxNs462 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
    {E₁ E₂ : aux_sym_1797 → Γ} (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := aux_lem_9289 Γ (h₁.1.aux_sym_352 h₂.1)
  obtain ⟨hD', aux_sym_6283⟩ := shift hD ind fun p => p.1 - p.2
  have aux_sym_3679 := dist_le_lem_254 (W := W) hD ((h₁.1.aux_sym_352 h₂.1).comp fun p => p.1 - p.2) hD'
  have h_step_44268 := h E₁ D (aux_sym_3104.2 ⟨h₁, hD, (aux_lem_16236 ind).symm⟩)
  have move₂ := h E₂ _ (aux_sym_3104.2 ⟨h₂, hD', (aux_lem_2828 aux_sym_6283).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • aux_sym_9505 W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • aux_sym_9505 W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (dist_lem_19 _ _ _ _).trans (by
      rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left aux_sym_3679 ϱ.2)
  have cancel := (dist_eq_lem_62 ind ((aux_lem_13361 (W := W) hD.1).smul ϱ) (of_nnreal_lem_124 hD.1 ϱ)
    ((hx.aux_sym_35 h₁).mono (aux_sym_10186 E₁ E₂)) ((hx.aux_sym_35 h₂).mono (aux_sym_2975 E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, aux_sym_7494 _ (x E₁), aux_sym_7494 _ (x E₂)]
  have h_step_29640 := dist_triangle_left (x E₁ ⊞₂ ϱ • aux_sym_9505 W D) (x E₂ ⊞₂ ϱ • aux_sym_9505 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • aux_sym_9505 W D)
  have h_step_2306 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • aux_sym_9505 W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • aux_sym_9505 W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • aux_sym_9505 W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • aux_sym_9505 W D)
  have h_step_43853 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem le_of_nnreal_lem_94 {δ : ℝ} {q : (aux_sym_1797 → Γ) → W.M.F} (hq : AuxStruct273 q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • aux_sym_9505 W E) {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) {f : Δ → Γ} (hf : AuxNs2909 (f ∘ Z)) {y : W.M.F} (hy : aux_sym_34 Z y) (h' : AuxNs1023 δ q Z f y) :
    aux_sym_2804 (q (f ∘ Z)) ^ 2 - δ * aux_sym_2804 (q (f ∘ Z)) ≤ aux_sym_6129 (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := aux_lem_9289 Γ aux_sym_5944
  obtain ⟨hS, aux_sym_6283⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.aux_lem_17258 ind
  have aux_sym_8277 : aux_sym_34 Z (q (f ∘ Z)) := (hq.eqv.aux_sym_35 hf).mono (aux_lem_24822 f Z)
  have flat := h (f ∘ Z) E (aux_sym_3104.2 ⟨hf, hE, (ind.mono (aux_lem_22342 E) (aux_lem_24822 f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : aux_sym_2804 s = aux_sym_2804 (q (f ∘ Z)) := hs ▸ aux_eq_lem_16245 hq.eqv hS hf
  have low := aux_lem_27896 s s y
  have aux_sym_8686 : aux_sym_6129 s y = 0 := hs ▸ aux_eq_zero_lem_338 aux_sym_6283 (hq.aux_sym_3123 _ hS) (hq.eqv.aux_sym_35 hS) hy
  have aux_sym_10973 := (dist_le_lem_5 s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (aux_sym_6881 s))
  rw [aux_sym_2604, aux_sym_8686, norm] at low
  rw [norm] at aux_sym_10973
  have up := aux_lem_27896 (q E ⊞₂ y) s (ϱ • aux_sym_9505 W E)
  have off : ∀ v : W.M.F, aux_sym_34 Z v → aux_sym_5591 (B.top W) (B.aux_sym_191 W) v := fun v aux_sym_6589 =>
    (B.aux_sym_2786.aux_sym_6701 v).1 (aux_sym_788.aux_lem_1993 (aux_sym_6589.aux_sym_90 hB'))
  have aux_sym_4773 : aux_sym_5591 (B.top W) (B.aux_sym_191 W) (q E ⊞₂ y) :=
    aux_sym_5591.box B.aux_sym_2786 ((B.aux_sym_2786.aux_sym_6701 _).1 (aux_sym_788.aux_lem_21342 ((hq.eqv.aux_sym_35 hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, aux_sym_5591.aux_lem_27896 (aux_lem_20007 B.aux_sym_2786 ϱ) ((off _ aux_sym_8277).aux_lem_238 ϱ) (aux_sym_4773.aux_lem_238 ϱ),
    aux_eq_lem_5489 ind (hq.aux_sym_3123 E hE) (hq.eqv.aux_sym_35 hE) hy aux_sym_8277, aux_sym_876 _ s, aux_sym_876 y] at up
  linarith
theorem aux_le_lem_7037 {δ : ℝ} {y q : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (hq : AuxStruct273 q) (h : distDef_23 δ y q) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) :
    aux_sym_2804 (y E) ≤ aux_sym_2804 (q E) + aux_sym_2804 (aux_sym_10645 (y E)) + δ := by
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 Γ hE.1
  obtain ⟨hS, aux_sym_8740⟩ := shift hE ind.symm fun c => c
  have h_step_50042 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift h_step_42058 ind fun c => c).2.symm
  have n := hq.aux_sym_3123 E' h_step_42058
  have aux_sym_8277 := hq.eqv.aux_sym_35 h_step_42058
  have aux_sym_1126 : ∀ v : W.M.F, aux_sym_34 (fun ω => E ω + E' ω) v → aux_sym_6945 (aux_decl_921 E v) := fun v aux_sym_6589 => by
    rw [aux_eq_lem_13788 h_step_50042 aux_sym_6589]
    exact fun g => (aux_eq_lem_6955 g v).2
  have key := aux_sym_105 aux_lem_2902.1 aux_lem_2902.2 (aux_lem_5172 E).1 (aux_lem_5172 E).2 (aux_lem_5172 fun ω => E ω + E' ω).1
    (aux_lem_5172 _).2 aux_sym_1126 (q E' ⊞₂ y E)
  change aux_sym_2804 (aux_decl_921 E _) ^ 2 + aux_sym_2804 (aux_decl_921 _ _) ^ 2 ≤ _ + aux_sym_2804 (aux_sym_10645 _) ^ 2 at key
  rw [aux_eq_lem_2134 ind (aux_lem_22342 E) n aux_sym_8277 (hy.aux_sym_35 hE), aux_eq_lem_14152 (hy.aux_sym_35 hE), (aux_eq_lem_716 ind n aux_sym_8277 (hy.aux_sym_35 hE)).1,
    aux_eq_lem_15214, aux_eq_zero_lem_338 ind n aux_sym_8277 (hy.aux_sym_35 hE), aux_eq_lem_16245 hq.eqv h_step_42058 hE] at key
  have aux_sym_10973 := (aux_lem_19695 ((aux_lem_5172 (X := W.M.F) fun ω => E ω + E' ω).1.aux_sym_571 (aux_lem_5172 _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (aux_decl_921 _ _) (aux_decl_921 _ _) ≤ _ at aux_sym_10973
  have aux_sym_3679 := h E E' (aux_sym_3104.2 ⟨hE, h_step_42058, ind.symm⟩)
  rw [aux_sym_7494 _ (q E'), aux_sym_7494 _ (q E')] at aux_sym_3679
  rw [aux_eq_lem_2134 aux_sym_8740.symm (aux_lem_22342 _) n aux_sym_8277 (hy.aux_sym_35 hS), aux_eq_lem_14152 (hy.aux_sym_35 hS), NNReal.coe_one, one_mul] at aux_sym_10973
  have aux_sym_9805 := dist_triangle (y fun ω => E ω + E' ω) (aux_decl_921 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have aux_sym_1626 := aux_eq_lem_16245 hy hS hE
  have short : aux_sym_2804 (aux_decl_921 (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ aux_sym_2804 (q E) + aux_sym_2804 (aux_sym_10645 (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (aux_sym_6881 (q E)) (aux_sym_6881 (aux_sym_10645 (y E)))])
      (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) |>.2
  change aux_sym_2804 _ ≤ _ + aux_sym_2804 _ at aux_sym_9805
  linarith

end aux_sym_4249.aux_sym_1256
