module

public import Proofs.Measure.MeasureFilterDistEqZero3

import Proofs.Topology.SubgroupFilterDistLe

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

private theorem aux_le_lem_7908 (x y x' y' : W.M.F) :
    aux_sym_6129 x x' + aux_sym_6129 x y' + (aux_sym_6129 y x' + aux_sym_6129 y y') ≤ aux_sym_6129 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := aux_lem_27896 (x ⊞₂ y) x' y'
  have h2 := aux_lem_27896 x' x y
  have h3 := aux_lem_27896 y' x y
  rw [aux_sym_876 (x ⊞₂ y) x', aux_sym_876 (x ⊞₂ y) y'] at h1
  linarith [aux_sym_876 x' x, aux_sym_876 x' y, aux_sym_876 y' x, aux_sym_876 y' y]

private theorem aux_lem_22798 : AuxNs3846 (0 : W.M.F) := fun p _ => by simp [aux_sym_6129, aux_sym_2804, dist_comm]

private theorem eq_of_finset_lem_292 {Γ : Type} {Z : aux_sym_1797 → Γ} {I I' : Finset aux_sym_247} {g : auxDef_4947}
    (aux_sym_5944 : DependsOn Z ↑I) (hg : Renaming (↑g) I') (h_step_336 : Disjoint I I') : aux_decl_574 g Z = Z := by
  funext ω
  refine aux_sym_5944 fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm aux_sym_1797).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp h_step_336 hi⟩).symm

private theorem dist_eq_lem_89 {Γ : Type} (Z : aux_sym_1797 → Γ) (y : W.M.F) : aux_sym_34 Z (aux_decl_921 Z y) ∧ aux_sym_6129 y
    (aux_decl_921 Z y) = aux_sym_2804 (aux_decl_921 Z y) ^ 2 ∧ aux_sym_2804 y ^ 2 = aux_sym_2804 (aux_decl_921 Z y) ^ 2 + dist y (aux_decl_921 Z y) ^ 2 :=
  have h := dist_le_lem_121 (aux_lem_5172 (X := W.M.F) Z).1 (aux_lem_5172 Z).2 y
  ⟨h.1, h.2.1, AuxNs6234.dist_eq_lem_30 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 y⟩

private theorem aux_lem_29839 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs355.AuxNs2133 {p : W.M.F | aux_sym_34 Z p} :=
  AuxNs5943.aux_sym_571 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2

private theorem aux_lem_22673 {α β : Type} {X : aux_sym_1797 → α} {Y : aux_sym_1797 → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : auxDef_10189 X Y := fun ω ω' e => by rw [h, h, e]

private theorem aux_eq_lem_5825 [W.IsDense] [Fintype Γ] {x y : (aux_sym_1797 → Γ) → W.M.F}
    (hx : Eqv x) (hy : AuxStruct273 y)
    {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h : AuxNs6234.aux_sym_311 A D Z) {z : W.M.F} (hz : aux_sym_34 Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.aux_lem_58 h.indA h.aux_sym_2109).2
  have hxA := aux_sym_34.mono (Eqv.aux_sym_35 hx h.fld_1142) (AuxNs6234.aux_sym_10186 A Z)
  have h_step_19002 := aux_sym_34.mono hz (AuxNs6234.aux_sym_2975 A Z)
  have c := fun {u v : W.M.F} (hu : aux_sym_34 (aux_sym_352 A Z) u) (aux_sym_6589 : aux_sym_34 (aux_sym_352 A Z) v) =>
    (dist_eq_lem_62 hind (hy.aux_sym_3123 D h.fld_2846) (Eqv.aux_sym_35 hy.eqv h.fld_2846) hu aux_sym_6589).2
  exact ⟨by rw [c hxA h_step_19002, aux_sym_7494 (y D)], by rw [aux_sym_7494 (x A) z, c h_step_19002 hxA, aux_sym_7494 _ (x A)]⟩

private theorem aux_lem_22336 [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) (hxy : distDef_23 a x y) {Z : aux_sym_1797 → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : aux_sym_34 Z z) (hyz : AuxNs1023 b y Z f z) : AuxNs1023 (2 * a + 2 * b) x Z f z := by
  intro E hE h_step_26938
  obtain ⟨D, hD⟩ := AuxNs6234.aux_lem_15347 hE h_step_26938
  have h_step_27721 := hyz D hD.fld_2846 hD.aux_sym_2109
  have hm := AuxNs6234.aux_sym_311.left hD fun p => -p.1
  have hp := AuxNs6234.aux_sym_311.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := AuxNs6234.aux_sym_311.right hm f
  have hp' := AuxNs6234.aux_sym_311.right hp f
  have s1 := hxy _ D (AuxNs6234.aux_sym_311.aux_sym_4795 hm)
  have aux_sym_7098 := hxy _ _ (AuxNs6234.aux_sym_311.aux_sym_4795 hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 aux_sym_7098
  set aux_sym_9407 : aux_sym_1797 → Γ := fun ω => E ω + -D ω
  set AuxNs6840 : aux_sym_1797 → Γ := fun ω => E ω + f (Z ω)
  set D' : aux_sym_1797 → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : AuxNs6234.aux_sym_311 A D'' Z) => aux_eq_lem_5825 hx hy h hz
  have d1 := dist_lem_19 (x AuxNs6840) (y D ⊞₂ z) (x AuxNs6840) (y D' ⊞₂ z)
  have d2 := dist_lem_19 (x AuxNs6840 ⊞₂ y D') z (x aux_sym_9407 ⊞₂ y D') z
  have d3 := dist_lem_19 (x aux_sym_9407) (y D' ⊞₂ z) (x aux_sym_9407) (y D ⊞₂ z)
  have aux_sym_5663 := dist_lem_19 (x aux_sym_9407 ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at aux_sym_5663
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 aux_sym_5663
  have h_step_18620 := aux_sym_34.mono hz (AuxNs6234.aux_sym_2975 E Z)
  have hxE := aux_sym_34.mono (Eqv.aux_sym_35 hx hE) (AuxNs6234.aux_sym_10186 E Z)
  have hxF := aux_sym_34.mono (Eqv.aux_sym_35 hx hp.fld_1142)
    (AuxNs6234.aux_lem_24822 (fun p : Γ × Δ => p.1 + f p.2) (aux_sym_352 E Z))
  rw [← (dist_eq_lem_62 (Indep.aux_lem_58 hD.indA hD.aux_sym_2109).2 (hy.aux_sym_3123 D hD.fld_2846)
    (Eqv.aux_sym_35 hy.eqv hD.fld_2846) (fun g hg => by rw [aux_sym_5795, hxF g hg, h_step_18620 g hg])
    (fun g hg => by rw [aux_sym_5795, hxE g hg, h_step_18620 g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x AuxNs6840 ⊞₂ z)) (y D' ⊞₂ (x aux_sym_9407 ⊞₂ z)) (y D ⊞₂ (x aux_sym_9407 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x AuxNs6840 ⊞₂ z)) (y D' ⊞₂ (x AuxNs6840 ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x aux_sym_9407 ⊞₂ y D) (x E ⊞₂ y D)]

private theorem of_nnreal_lem_343 [Fintype Γ] (ϱ : NNReal) : AuxStruct273 fun E : aux_sym_1797 → Γ => ϱ • aux_sym_9505 W E :=
  ⟨fun g E hE => by rw [smul_comm, aux_lem_13833 g E hE], fun E hE p hp => by
    rw [aux_sym_1725]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (aux_lem_13361 hE.1 p hp)⟩

private theorem of_nnreal_lem_349 [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : aux_sym_1797 → Δ} (κ : Δ → Γ) :
    AuxNs1023 0 (fun E : aux_sym_1797 → Γ => ϱ • aux_sym_9505 W E) Z κ (ϱ • aux_sym_9505 W Z) := by
  intro D hD aux_sym_8274
  have h_step_55675 := AuxNs6234.aux_lem_24822 (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (aux_sym_352 D Z)
  have h_step_21865 := AuxNs6234.aux_lem_24822 (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (aux_sym_352 (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at h_step_55675 h_step_21865
  rw [← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451, ← (aux_sym_9780 (AuxNs6234.shift hD aux_sym_8274 κ).2).1,
    ← (aux_sym_9780 aux_sym_8274).1, aux_eq_lem_12077 (W := W) h_step_55675 h_step_21865, dist_self]

variable [W.IsDense]

theorem dist_le_of_finset_lem_10 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (hZ' : DependsOn Z' (I' : Set aux_sym_247)) {x y : W.M.F}
    (hx : AuxNs6681 I x) (hy : AuxNs6681 I' y) (hN : AuxNs3846 x) (hN₀ : AuxNs3846 (aux_decl_921 Z x)) :
    dist (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) (aux_decl_921 Z x ⊞₂ aux_decl_921 Z' y) ^ 2 ≤
      2 * dist x (aux_decl_921 Z x) * aux_sym_2804 (aux_sym_10645 (aux_decl_921 Z' y)) := by
  obtain ⟨hxF, h_step_19163, hxn⟩ := dist_eq_lem_89 Z x
  obtain ⟨aux_sym_8175, h_step_15541, -⟩ := dist_eq_lem_89 Z' y
  set x₀ := aux_decl_921 Z x
  set y₀ := aux_decl_921 Z' y
  set p := aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y₀)
  have h_step_5216 : AuxNs6681 I x₀ := of_finset_lem_159 aux_sym_5944 x
  have h_step_30493 : AuxNs6681 I' y₀ := of_finset_lem_159 hZ' y
  have e1 : aux_sym_6129 x y₀ = 0 := eq_zero_of_finset_lem_24 hd hN hx h_step_30493
  have e2 : aux_sym_6129 x₀ y₀ = 0 := eq_zero_of_finset_lem_24 hd hN₀ h_step_5216 h_step_30493
  have aux_sym_7858 : aux_sym_6129 y x₀ = 0 := by rw [aux_sym_876]; exact eq_zero_of_finset_lem_24 hd hN₀ h_step_5216 hy
  obtain ⟨hc, aux_sym_446⟩ := aux_lem_5172 (X := W.M.F) (aux_sym_352 Z Z')
  have hu : aux_sym_34 (aux_sym_352 Z Z') (x₀ ⊞₂ y₀) := hc.box _ (aux_sym_34.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (aux_sym_34.mono aux_sym_8175 fun _ _ h => congrArg Prod.snd h)
  have hA : aux_sym_2804 (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) ≤ aux_sym_2804 p :=
    AuxNs6234.aux_le_lem_3648 hc aux_sym_446 fun v aux_sym_6589 => AuxNs6234.le_of_finset_lem_148 hd hZ' hN hx hy
      fun g J hg' hg aux_sym_5952 => aux_sym_6589 g (by
        show (fun ω => (aux_decl_574 g Z ω, aux_decl_574 g Z' ω)) = aux_sym_352 Z Z'
        rw [eq_of_finset_lem_292 aux_sym_5944 hg aux_sym_5952.symm, hg'])
  have hC : dist x x₀ - aux_sym_2804 (aux_sym_10645 y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨h_step_51065, h_step_36640⟩ := of_finset_lem_31 (X := W.M.F) I
    have h1 : dist (finsetDef_238 I (x ⊞₂ y₀)) (finsetDef_238 I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [finsetDef_238] using (AuxNs355.aux_lem_19695 (AuxNs5943.aux_sym_571 h_step_51065 h_step_36640)).dist_le_mul _ p
    have h_step_38071 : aux_sym_34 (aux_sym_352 Z Z') p := (dist_le_lem_121 hc aux_sym_446 _).1
    rw [AuxNs6234.aux_eq_lem_12863 hd hN hx h_step_30493, eq_of_finset_lem_78 hd aux_sym_5944 hZ' h_step_38071] at h1
    obtain ⟨h_step_12891, h_step_53557⟩ := aux_lem_5172 (X := W.M.F) Z
    have aux_sym_2099 : dist x x₀ ^ 2 + dist x₀ (aux_decl_921 Z p) ^ 2 ≤ dist x (aux_decl_921 Z p) ^ 2 :=
      (AuxNs355.aux_lem_5750 (AuxNs5943.aux_sym_571 h_step_12891 h_step_53557) x).2 _ (dist_eq_lem_89 Z p).1
    have h_step_35581 := dist_triangle x (x ⊞₂ aux_sym_10645 y₀) (aux_decl_921 Z p)
    rw [aux_sym_10020.dist_eq_lem_127] at h_step_35581
    nlinarith [sq_nonneg (dist x₀ (aux_decl_921 Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := aux_decl_921 Z p)]
  have hB : aux_sym_2804 p ^ 2 ≤ aux_sym_2804 x₀ ^ 2 + aux_sym_2804 y₀ ^ 2 + 2 * dist x x₀ * aux_sym_2804 (aux_sym_10645 y₀) := by
    have hw : aux_sym_2804 (x ⊞₂ y₀) ^ 2 = aux_sym_2804 p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      AuxNs6234.dist_eq_lem_30 hc aux_sym_446 _
    rw [aux_eq_lem_15214, e1, hxn] at hw
    rcases le_total (dist x x₀) (aux_sym_2804 (aux_sym_10645 y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), aux_sym_6881 (aux_sym_10645 y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) ^ 2 ≤ aux_sym_2804 (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * aux_sym_6129 (x ⊞₂ y) (x₀ ⊞₂ y₀) - aux_sym_2804 (x₀ ⊞₂ y₀) ^ 2) :=
    (dist_le_lem_121 hc aux_sym_446 (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := aux_le_lem_7908 x y x₀ y₀
  rw [h_step_19163, e1, aux_sym_7858, h_step_15541] at hip
  have h_step_51652 : aux_sym_2804 (x₀ ⊞₂ y₀) ^ 2 = aux_sym_2804 x₀ ^ 2 + aux_sym_2804 y₀ ^ 2 := by rw [aux_eq_lem_15214, e2]; ring
  have hA2 := pow_le_pow_left₀ (aux_sym_6881 _) hA 2
  rw [dist_comm]
  nlinarith

theorem dist_le_lem_52 {Z₁ : aux_sym_1797 → Γ'} {Z₂ : aux_sym_1797 → Δ'} (h : Indep Z₁ Z₂) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (aux_sym_5944 : auxDef_10189 Z Z₁) (hZ' : auxDef_10189 Z' Z₂) {x y : W.M.F} (hx : aux_sym_34 Z₁ x) (hy : aux_sym_34 Z₂ y) (hN : AuxNs3846 x)
    (hN₀ : AuxNs3846 (aux_decl_921 Z x)) : dist (aux_decl_921 (aux_sym_352 Z Z') (x ⊞₂ y)) (aux_decl_921 Z x ⊞₂ aux_decl_921 Z' y) ^ 2 ≤ 2 * dist x
    (aux_decl_921 Z x) * aux_sym_2804 (aux_sym_10645 (aux_decl_921 Z' y)) := by
  obtain ⟨g, I, I', h_step_336, hI, hI'⟩ := AuxNs6234.aux_lem_24768 h
  have e : ∀ {Γ : Type} (Z : aux_sym_1797 → Γ) (u : W.M.F), aux_decl_921 (aux_decl_574 g Z) (g • u) = g • aux_decl_921 Z u :=
    fun Z u => (aux_eq_lem_10587 g Z u).symm
  have h := dist_le_of_finset_lem_10 (Z := aux_decl_574 g Z) (Z' := aux_decl_574 g Z') h_step_336
    (AuxNs6234.aux_lem_20517 hI fun _ _ h => aux_sym_5944 _ _ h)
    (AuxNs6234.aux_lem_20517 hI' fun _ _ h => hZ' _ _ h)
    ((aux_sym_34.smul hx g).aux_sym_7447 hI) ((aux_sym_34.smul hy g).aux_sym_7447 hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← aux_sym_5795, show aux_sym_352 (aux_decl_574 g Z) (aux_decl_574 g Z') = aux_decl_574 g (aux_sym_352 Z Z') from rfl, e, e, e, ← aux_sym_5795,
    (aux_eq_lem_6955 _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem aux_eq_lem_11515 {Z₁ : aux_sym_1797 → Γ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'} (h : Indep Z₁ Z₃)
    (aux_sym_5944 : auxDef_10189 Z Z₃) {x₁ u : W.M.F}
    (n₁ : AuxNs3846 x₁) (f₁ : aux_sym_34 Z₁ x₁) (hu : aux_sym_34 Z₃ u) : aux_decl_921 (aux_sym_352 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ aux_decl_921 Z u := by
  have aux_sym_6294 : aux_decl_921 Z₁ x₁ = x₁ := AuxNs355.aux_eq_lem_16652
      (AuxNs5943.aux_sym_571 (aux_lem_5172 Z₁).1 (aux_lem_5172 Z₁).2) f₁
  have h := dist_le_lem_52 h (fun _ _ h => h) aux_sym_5944 f₁ hu n₁ (by rw [aux_sym_6294]; exact n₁)
  rw [aux_sym_6294, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem aux_eq_lem_2134 {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'} (h : Indep Z₂ Z₃) (aux_sym_5944 : auxDef_10189 Z Z₃)
    {x₂ u : W.M.F} (n₂ : AuxNs3846 x₂) (f₂ : aux_sym_34 Z₂ x₂) (hu : aux_sym_34 Z₃ u) : aux_decl_921 Z (x₂ ⊞₂ u) = aux_decl_921 Z u := by
  refine aux_eq_lem_6754 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 fun v aux_sym_6589 => ?_
  have h' := (dist_eq_lem_155 h n₂ aux_lem_22798 (by rw [aux_sym_4274]; exact n₂) f₂ (fun g _ => aux_sym_9332 g) hu
    (aux_sym_34.mono aux_sym_6589 aux_sym_5944)).2.1
  rwa [aux_sym_3680, show aux_sym_6129 x₂ (0 : W.M.F) = 0 by simp [aux_sym_6129, aux_sym_2804], zero_add] at h'

theorem aux_eq_lem_3106 {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Θ} {Z : aux_sym_1797 → Γ'}
    (h₁ : Indep Z₁ (aux_sym_352 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (aux_sym_5944 : auxDef_10189 Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : AuxNs3846 x₁) (f₁ : aux_sym_34 Z₁ x₁) (n₂ : AuxNs3846 x₂) (f₂ : aux_sym_34 Z₂ x₂) (hu : aux_sym_34 Z₃ u) : aux_decl_921 (aux_sym_352 Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ aux_decl_921 Z u := by
  have hfix : aux_sym_34 (aux_sym_352 Z₂ Z₃) (x₂ ⊞₂ u) :=
    (aux_lem_5172 (aux_sym_352 Z₂ Z₃)).1.box _ (aux_sym_34.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (aux_sym_34.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [aux_eq_lem_11515 h₁ (fun _ _ h => aux_sym_5944 _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    aux_eq_lem_2134 h₂ aux_sym_5944 n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem aux_sym_85 {x y : (aux_sym_1797 → Γ) → W.M.F} : Le x y ↔ distDef_23 0 x y := by
  unfold Le distDef_23; simp only [dist_le_zero]

omit [W.IsDense] in
theorem aux_iff_lem_910 {δ : ℝ} {x y : (aux_sym_1797 → Γ) → W.M.F} : distDef_23 δ x y ↔ ∀ E', AuxNs2909 E' → AuxNs1023 δ x E'
    id (y E') := by
  exact ⟨fun h E' h_step_42058 E hE hind => h E E' (aux_sym_3104.2 ⟨hE, h_step_42058, hind⟩), fun h E E' h_step_266 =>
    have ⟨hE, h_step_42058, hind⟩ := aux_sym_3104.1 h_step_266
    h E' h_step_42058 E hE hind⟩

omit [W.IsDense] in
theorem of_dist_lem_10 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {Z : aux_sym_1797 → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : aux_sym_34 Z y) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : AuxNs1023 δ x Z f y := by
  intro E' h_step_42058 h_step_43620
  obtain ⟨g, rfl, h_step_25692⟩ := AuxNs6234.aux_lem_28708 hE h_step_42058 hi h_step_43620
  have aux_sym_6589 : aux_decl_574 g (fun ω => E ω + f (Z ω)) = fun ω => aux_decl_574 g E ω + f (Z ω) := by
    conv_rhs => rw [← h_step_25692]
    rfl
  rwa [← aux_sym_6589, ← hx g _ (AuxNs6234.shift hE hi f).1, ← hx g E hE, ← hy g h_step_25692,
    ← aux_sym_5795, ← aux_sym_5795, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (aux_sym_1797 → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451, h E E' hu]

omit [W.IsDense] in
theorem aux_lem_10197 : Le (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) (aux_sym_9505 W) := by
  intro E E' hu
  obtain ⟨hE, -, h_step_40091⟩ := aux_sym_3104.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (AuxNs6234.shift hE h_step_40091 id).2
  rw [← (aux_sym_9780 hs).1, ← (aux_sym_9780 h_step_40091).1]
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem aux_lem_8376 : AuxStruct273 (aux_sym_9505 W : (aux_sym_1797 → Γ) → W.M.F) := by
  exact ⟨aux_lem_13833, fun _ hE => aux_lem_13361 hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.aux_lem_143 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 (aux_sym_352 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, h_step_42058, h_step_40091⟩ := aux_sym_3104.1 hE
    have hs := AuxNs6234.shift hE h_step_40091 fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (aux_sym_3104.2 ⟨hs.1, h_step_42058, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem AuxNs1023.box {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) {Z : aux_sym_1797 → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') (h : AuxNs1023 δ x Z f y) : AuxNs1023 δ x Z f (y ⊞₂ y') := by
  intro E hE h_step_26938
  have hs := AuxNs6234.shift hE h_step_26938 f
  rw [(dist_eq_lem_62 hs.2 (hx.aux_sym_3123 _ hs.1) (Eqv.aux_sym_35 hx.eqv hs.1) hy hy').2,
    (dist_eq_lem_62 h_step_26938 (hx.aux_sym_3123 E hE) (Eqv.aux_sym_35 hx.eqv hE) hy hy').2]
  exact (aux_sym_10020.dist_lem_19 _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE h_step_26938)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.of_nnreal_lem_47 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ h_step_25787 : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E)
    (h_step_2350 : ϱ ≤ h_step_25787) : Le x fun E => h_step_25787 • aux_sym_9505 W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, h_step_25787 = ϱ + t := ⟨h_step_25787 - ϱ, (add_tsub_cancel_of_le h_step_2350).symm⟩
  rw [← eq_of_nnreal_lem_262, ← eq_of_nnreal_lem_262]
  exact congrArg (· ⊞₂ (t • aux_sym_9505 W E')) (h E E' hu)

theorem aux_le_lem_4315 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (hf : Le x x) {E : aux_sym_1797 → Γ}
    (hE : AuxNs2909 E) {u : W.M.F} (hu : AuxNs3134 u) : 0 ≤ aux_sym_6129 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, h_step_44711⟩ := aux_lem_9289 Γ (Loc.aux_sym_352 hE.1 (aux_sym_1069.of_finset_lem_390 I))
  have hs := AuxNs6234.shift hD h_step_44711 fun p => p.1
  have hle := hf E D (aux_sym_3104.2 ⟨hE, hD, Indep.symm (AuxNs6234.aux_lem_16236 h_step_44711)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have aux_sym_8976 := aux_sym_10020.aux_lem_27896 u (x fun ω => D ω + E ω) (x D)
  rw [aux_sym_10020.aux_sym_876 u, aux_sym_10020.aux_sym_876 u, aux_eq_zero_lem_338 (AuxNs6234.aux_lem_2828 hs.2)
      (hx.aux_sym_3123 _ hs.1) (Eqv.aux_sym_35 hx.eqv hs.1) hI, aux_eq_zero_lem_338
      (AuxNs6234.aux_lem_2828 h_step_44711) (hx.aux_sym_3123 D hD) (Eqv.aux_sym_35 hx.eqv hD) hI, hle,
    aux_sym_10020.aux_sym_7494] at aux_sym_8976
  have aux_sym_8200 := (dist_eq_lem_155 h_step_44711 (hx.aux_sym_3123 D hD) aux_lem_22798
    (by rw [aux_sym_10020.aux_sym_4274]; exact hx.aux_sym_3123 D hD) (Eqv.aux_sym_35 hx.eqv hD)
    (fun g _ => aux_sym_9332 g)
    (aux_sym_34.mono (Eqv.aux_sym_35 hx.eqv hE) (AuxNs6234.aux_sym_10186 E (aux_sym_9859 I)))
    (aux_sym_34.mono hI (AuxNs6234.aux_sym_2975 E (aux_sym_9859 I)))).2.1
  rw [aux_sym_10020.aux_sym_3680, aux_sym_10020.aux_eq_zero_lem_235, zero_add, aux_sym_10020.aux_sym_876] at aux_sym_8200
  linarith [aux_sym_10020.aux_sym_876 ((x D) ⊞₂ (x E)) u]

theorem of_nnreal_lem_15 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (κ : Δ → Γ) : AuxNs1023 (2 * δ) x Z κ (ϱ • aux_sym_9505 W Z) := by
  simpa using aux_lem_22336 hx (of_nnreal_lem_343 ϱ) h
    (fun g hg => by rw [smul_comm, aux_sym_9660 aux_sym_5944 g hg]) (of_nnreal_lem_349 ϱ κ)

theorem eq_of_nnreal_lem_301 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E)
    {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • aux_sym_9505 W Z = x E ⊞₂ ϱ • aux_sym_9505 W Z := by
  simpa using of_nnreal_lem_15 hx (aux_sym_85.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem aux_sym_1065 {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) (h : Le x y) {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : aux_sym_34 Z z) (h' : AuxNs1023 0 y Z f z) : AuxNs1023 0 x Z f z := by
  simpa using aux_lem_22336 hx hy (aux_sym_85.1 h) hz h'

theorem Le.trans {x y z : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine aux_sym_85.2 (aux_iff_lem_910.2 fun E hE => ?_)
  simpa using aux_lem_22336 hx hy (aux_sym_85.1 h) (Eqv.aux_sym_35 hz hE) (aux_iff_lem_910.1 (aux_sym_85.1 h') E hE)

theorem AuxNs462 {δ : ℝ} {x : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : distDef_23 δ x fun E => ϱ • aux_sym_9505 W E)
    {E₁ E₂ : aux_sym_1797 → Γ} (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (aux_sym_352 E₁ E₂) := Loc.aux_sym_352 h₁.1 h₂.1
  obtain ⟨A, hA, h_step_14678⟩ := aux_lem_9289 Γ hPl
  have h_step_29594 := Indep.aux_sym_4519 hA h_step_14678 fun p => Equiv.subLeft p.1
  have h_step_41229 : AuxNs2909 fun ω => E₁ ω - A ω := h_step_29594.1
  have h_step_1551 : AuxNs2909 fun ω => E₂ ω - A ω := (Indep.aux_sym_4519 hA h_step_14678 fun p => Equiv.subLeft p.2).1
  have aux_sym_5024 : ∀ {E : aux_sym_1797 → Γ}, AuxNs2909 E → Indep A E →
      dist (x E ⊞₂ ϱ • aux_sym_9505 W fun ω => E ω - A ω) (x A ⊞₂ ϱ • aux_sym_9505 W fun ω => E ω - A ω) ≤ δ := by
    intro E hE h_step_6701
    have h := h A (fun ω => E ω - A ω) <| AuxNs2909.comp (aux_sym_3104.2
      ⟨hA, hE, h_step_6701⟩) (aux_lem_18682 ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • aux_sym_9505 W fun ω => E₁ ω - A ω
  set c₂ := ϱ • aux_sym_9505 W fun ω => E₂ ω - A ω
  have h_step_36715 : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [aux_sym_7494 (x E₁), aux_sym_7494 (x E₂)]
    exact (dist_eq_lem_62 h_step_29594.2 ((of_nnreal_lem_343 ϱ).aux_sym_3123 _ h_step_41229)
      (fun g hg => by rw [smul_comm, aux_sym_9660 h_step_41229.1 g hg]) (aux_sym_34.mono (Eqv.aux_sym_35 hx h₁)
      (AuxNs6234.aux_sym_10186 E₁ E₂)) (aux_sym_34.mono (Eqv.aux_sym_35 hx h₂) (AuxNs6234.aux_sym_2975 E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : aux_sym_1797 → Γ}, Loc Y →
      auxDef_10189 (aux_sym_352 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (aux_sym_352 Y fun ω => E₁ ω - E₂ ω) →
      H (aux_sym_352 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (aux_le_lem_9674 (Loc.aux_sym_352 hY hVl) hf).trans (aux_le_lem_268 hY hVl)
  have hb₁ := hbound h_step_1551.1 <| aux_lem_22673 (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound h_step_41229.1 <| aux_lem_22673 (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [aux_sym_9889]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [dist_le_lem_249 (W := W) h_step_41229.1 h_step_1551.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, dist_lem_19 (x A) c₁ (x A) c₂, dist_lem_19 (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), aux_sym_5024 h₁ (AuxNs6234.aux_lem_16236 h_step_14678),
    aux_sym_5024 h₂ (AuxNs6234.aux_lem_2828 h_step_14678)]

theorem le_of_nnreal_lem_94 {δ : ℝ} {q : (aux_sym_1797 → Γ) → W.M.F} (hq : AuxStruct273 q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • aux_sym_9505 W E) {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) {f : Δ → Γ} (hf : AuxNs2909 (f ∘ Z))
    {y : W.M.F} (hy : aux_sym_34 Z y) (h' : AuxNs1023 δ q Z f y) : aux_sym_2804 (q (f ∘ Z)) ^ 2 - δ * aux_sym_2804
    (q (f ∘ Z)) ≤ aux_sym_6129 (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := aux_sym_5944
  obtain ⟨E, J, hIJ, hE, hB⟩ := aux_lem_31689 Γ I
  have h_step_43513 := aux_sym_1069.aux_sym_10659 hB
  have h_step_26938 : Indep E Z := of_finset_lem_76 h_step_43513 hI hIJ.symm
  have hS := AuxNs6234.shift hE h_step_26938 f
  have hqV := aux_sym_34.mono (Eqv.aux_sym_35 hq.eqv hf) (AuxNs6234.aux_lem_24822 f Z)
  have h₁ := (dist_le_lem_5 (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE h_step_26938) (aux_sym_6881 _))
  have h₂ := aux_lem_27896 (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [aux_sym_2604, aux_eq_zero_lem_338 hS.2 (hq.aux_sym_3123 _ hS.1) (Eqv.aux_sym_35 hq.eqv hS.1) hy, add_zero] at h₂
  have h_step_33882 : Indep (f ∘ Z) E := Indep.symm (Indep.mono h_step_26938
    (AuxNs6234.aux_lem_22342 E) (AuxNs6234.aux_lem_24822 f Z))
  have hshift := h (f ∘ Z) E (aux_sym_3104.2 ⟨hf, hE, h_step_33882⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := aux_sym_788.aux_sym_2786 (W := W) (aux_sym_788.aux_decl_51 J)
  have h_step_29358 := aux_sym_788.aux_lem_21342 (W := W) (B := aux_sym_788.aux_decl_51 J) (show AuxNs6681 J ((1 : auxDef_4947)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.aux_sym_35 hq.eqv hE).aux_sym_7447 h_step_43513)
  have h_step_49717 : ∀ {w : W.M.F}, aux_sym_34 Z w → (aux_sym_788.top W (aux_sym_788.aux_decl_51 J)).AuxNs5301
      (aux_sym_788.aux_sym_191 W (aux_sym_788.aux_decl_51 J)) w :=
    fun hw => aux_sym_788.aux_lem_1993 (show AuxNs1285 W J ((1 : auxDef_4947)⁻¹ • _) by
      rw [inv_one, one_smul]; exact AuxNs6681.aux_sym_90 (hw.aux_sym_7447 hI) hIJ.symm)
  have aux_sym_1264 := (hO.smul ϱ).aux_lem_27896
    ((hO.smul ϱ).aux_iff_lem_232.2 ((hO.aux_iff_lem_232.1 (h_step_49717 hqV)).aux_lem_238 ϱ))
    ((hO.smul ϱ).aux_iff_lem_232.2 ((hO.aux_iff_lem_232.1
        (hO.aux_lem_29127 h_step_29358 (h_step_49717 hy))).aux_lem_238 ϱ))
  rw [aux_sym_788.Is.top hB] at aux_sym_1264
  have h₃ := aux_lem_27896 (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • aux_sym_9505 W E)
  rw [hshift, aux_sym_1264] at h₃
  have aux_sym_8200 := (dist_eq_lem_155 h_step_26938 (hq.aux_sym_3123 E hE) (fun p _ => by simp [aux_sym_6129, aux_sym_2804, dist_comm])
    (by rw [aux_sym_4274]; exact hq.aux_sym_3123 E hE) (Eqv.aux_sym_35 hq.eqv hE)
    (aux_eq_lem_13789 (X := W.M.F) {g | aux_decl_574 g E = E}).1.zero hy hqV).2.1
  rw [aux_sym_3680, show aux_sym_6129 (q E) (0 : W.M.F) = 0 by simp [aux_sym_6129, aux_sym_2804]] at aux_sym_8200
  rw [AuxNs6234.aux_eq_lem_16245 hq.eqv hS.1 hf, aux_sym_876 _ (q E ⊞₂ y)] at *
  rw [aux_sym_876 (q (f ∘ Z))]
  linarith

theorem aux_le_lem_7037 {δ : ℝ} {y q : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (hq : AuxStruct273 q) (h : distDef_23 δ y q)
    {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) : aux_sym_2804 (y E) ≤ aux_sym_2804 (q E) + aux_sym_2804 (aux_sym_10645 (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', h_step_42058, h_step_5807⟩ := aux_lem_9289 Γ hE.1
  have h_step_40091 := Indep.symm h_step_5807
  have hS := AuxNs6234.shift hE h_step_40091 fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (AuxNs6234.shift h_step_42058 h_step_5807 fun c => c).2
  have hd := h E E' (aux_sym_3104.2 ⟨hE, h_step_42058, h_step_40091⟩)
  set F : aux_sym_1797 → Γ := fun ω => E ω + E' ω
  have h_step_23624 := hq.aux_sym_3123 E' h_step_42058
  have h_step_37999 := Eqv.aux_sym_35 hq.eqv h_step_42058
  have h_step_31071 : ∀ {G : aux_sym_1797 → Γ}, Indep E' G → aux_sym_34 G (y G) → aux_decl_921 G (y G ⊞₂ q E') = y G :=
    fun hG h_step_55440 => by
      rw [aux_sym_7494, aux_eq_lem_2134 hG (AuxNs6234.aux_lem_22342 _) h_step_23624 h_step_37999 h_step_55440]
      exact AuxNs355.aux_eq_lem_16652 (aux_lem_29839 _) h_step_55440
  have hK₀ : AuxNs5943 {p : W.M.F | aux_sym_6945 p} ∧ IsClosed {p : W.M.F | aux_sym_6945 p} := by
    simpa [aux_sym_6945] using aux_eq_lem_13789 (X := W.M.F) Set.univ
  have hK₁ := aux_eq_lem_13789 (X := W.M.F) {g | aux_decl_574 g E = E}
  have hK₂ := aux_eq_lem_13789 (X := W.M.F) {g | aux_decl_574 g F = F}
  have h_step_18168 := aux_sym_105 hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v aux_sym_6589 => by
      change aux_decl_921 E v ∈ {p : W.M.F | aux_sym_6945 p}
      rw [aux_eq_lem_13788 (Z' := F) (Indep.symm hS') aux_sym_6589]
      exact AuxNs355.aux_sym_5184 (AuxNs5943.aux_sym_571 hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change aux_sym_2804 (aux_decl_921 E (y E ⊞₂ q E')) ^ 2 + aux_sym_2804 (aux_decl_921 F (y E ⊞₂ q E')) ^ 2 ≤
    aux_sym_2804 (y E ⊞₂ q E') ^ 2 + aux_sym_2804 (aux_sym_10645 (y E ⊞₂ q E')) ^ 2 at h_step_18168
  have hp₀ : aux_sym_10645 (y E ⊞₂ q E') = aux_sym_10645 (y E) := by
    rw [aux_sym_7494]; exact (aux_eq_lem_716 h_step_5807 h_step_23624 h_step_37999 (Eqv.aux_sym_35 hy hE)).1
  have hn : aux_sym_2804 (y E ⊞₂ q E') ^ 2 = aux_sym_2804 (y E) ^ 2 + aux_sym_2804 (q E') ^ 2 := by
    rw [aux_eq_lem_15214, aux_sym_876, aux_eq_zero_lem_338 h_step_5807 h_step_23624 h_step_37999 (Eqv.aux_sym_35 hy hE)]; ring
  rw [h_step_31071 h_step_5807 (Eqv.aux_sym_35 hy hE), hp₀, hn, AuxNs6234.aux_eq_lem_16245 hq.eqv h_step_42058 hE] at h_step_18168
  have hlip := (AuxNs355.aux_lem_19695 (aux_lem_29839 (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (aux_decl_921 F (y F ⊞₂ q E')) (aux_decl_921 F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, h_step_31071 (Indep.symm hS.2) (Eqv.aux_sym_35 hy hS.1)] at hlip
  have h_step_35581 : aux_sym_2804 (y F) ≤ aux_sym_2804 (aux_decl_921 F (y E ⊞₂ q E')) + δ := by
    unfold aux_sym_2804; linarith [dist_triangle (y F) (aux_decl_921 F (y E ⊞₂ q E')) 0]
  rw [AuxNs6234.aux_eq_lem_16245 hy hS.1 hE] at h_step_35581
  nlinarith [aux_sym_6881 (aux_decl_921 F (y E ⊞₂ q E')), aux_sym_6881 (q E), aux_sym_6881 (aux_sym_10645 (y E)),
    mul_nonneg (aux_sym_6881 (q E)) (aux_sym_6881 (aux_sym_10645 (y E)))]

end aux_sym_4249.aux_sym_1256
