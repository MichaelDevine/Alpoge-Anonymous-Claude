module

public import Proofs.General.AuxModule58

import Proofs.Topology.TendstoNhdsFilterMem4

import Proofs.Finset.FinsetIUnionIInter

import Proofs.Finset.FinsetExists5

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section Cone

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

structure AuxNs5943 (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def aux_sym_5842 (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => aux_sym_5842 u i ⊞₂ u i

def aux_sym_1581 (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • aux_sym_5842 u N

def aux_sym_4518 {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def aux_sym_2528 (u : ℕ → X) (N : ℕ) : X := finsetDef_384 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def aux_sym_5807 (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem AuxNs5943.aux_sym_571 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) : AuxNs2133 𝒦 :=
  ⟨hc, aux_sym_10020.of_nnreal_lem_23 h.smul h.box, ⟨0, h.zero⟩⟩

theorem AuxNs5943.aux_sym_354 {𝒦 : Set X} (h : AuxNs5943 𝒦) : AuxNs5943 (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (aux_sym_10020.continuous_lem_7.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => aux_sym_10020.box a b)
    (aux_sym_10020.continuous_lem_69.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem aux_le_lem_1637 (u : X) : AuxNs5943 {x | 0 ≤ aux_sym_6129 u x} ∧ IsClosed {x | 0 ≤ aux_sym_6129 u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (aux_sym_10020.continuous_lem_125.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, aux_sym_10020.eq_of_nnreal_lem_359] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [aux_sym_10020.aux_lem_27896 u x y]

theorem dist_le_lem_121 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ aux_sym_6129 z (proj 𝒦 z) = aux_sym_2804 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, aux_sym_6129 z u ≤ aux_sym_6129 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, aux_sym_6129 z u - aux_sym_2804 u ^ 2 / 2 ≤ aux_sym_2804 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ aux_sym_2804 (proj 𝒦 z) ^ 2 - (2 * aux_sym_6129 z u - aux_sym_2804 u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := aux_sym_10020.le_of_nnreal_lem_60 (AuxNs5943.aux_sym_571 h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (AuxNs355.proj 𝒦 z) ^ 2 ≤
      aux_sym_10020.aux_sym_2804 (AuxNs355.proj 𝒦 z) ^ 2 - (2 * aux_sym_10020.aux_sym_6129 z u - aux_sym_10020.aux_sym_2804 u ^ 2) := fun u hu => by
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_sym_876]; linarith [h₂ u hu]
  exact ⟨AuxNs355.aux_sym_5184 (AuxNs5943.aux_sym_571 h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (AuxNs355.proj 𝒦 z))], hd⟩

private theorem dist_eq_zero_lem (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (aux_sym_5842 u N) (aux_sym_5842 u' N) ≤ N * δ
  | 0, _ => by simp [show aux_sym_5842 u 0 = 0 from rfl, show aux_sym_5842 u' 0 = 0 from rfl]
  | N + 1, h => (aux_sym_10020.dist_lem_19 (aux_sym_5842 u N) (u N) (aux_sym_5842 u' N) (u' N)).trans <| by
      push_cast
      linarith [dist_eq_zero_lem u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem dist_sum_le_lem_4 {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr aux_sym_10020.box 0) ((l.map u').foldr aux_sym_10020.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add le_rfl (dist_sum_le_lem_4 u u' l))

private theorem AuxNs6234.aux_eq_lem_5884 {𝒦 : Set X} (hK : AuxNs5943 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, aux_sym_6129 z v ≤ aux_sym_6129 u v) (hn : aux_sym_2804 u ^ 2 ≤ aux_sym_6129 z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := dist_le_lem_121 hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [aux_sym_10020.dist_lem]; linarith [hle _ hp, h₂ u hu, aux_sym_10020.aux_sym_876 (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem AuxNs6234.dist_eq_lem_30 {𝒦 : Set X} (hK : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    aux_sym_2804 z ^ 2 = aux_sym_2804 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [aux_sym_10020.dist_lem]; linarith [(dist_le_lem_121 hK hc z).2.1]

theorem aux_eq_lem_6754 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, aux_sym_6129 z u = aux_sym_6129 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := dist_le_lem_121 h hc z'
  exact AuxNs6234.aux_eq_lem_5884 h hc hp (fun v aux_sym_6589 => (e v aux_sym_6589).trans_le (h₂ v aux_sym_6589))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem dist_finset_le_lem_4 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), aux_sym_6129 (u i) z) / (N + 1) ≤ aux_sym_6129 (aux_sym_2528 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (aux_sym_2528 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), aux_sym_2804 (u i) ^ 2) / (N + 1) - aux_sym_2804 (aux_sym_2528 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (aux_sym_2528 u N) (aux_sym_2528 u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, AuxNs2133 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → aux_sym_2528 u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := sum_le_of_finset_lem_20 (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 h_step_11735 hu => AuxNs355.aux_mem_lem_805 _ _ u h0 h1 h_step_11735
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, aux_sym_1256.aux_sym_2528] using hip.1 z
  · unfold aux_sym_1256.aux_sym_2528
    set b := AuxNs355.finsetDef_384 (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), aux_sym_6129 b (u i) = (N + 1) * aux_sym_2804 b ^ 2 := by
      simp_rw [aux_sym_876 b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [dist_lem, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := AuxNs355.dist_sum_le_lem_31 _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, aux_sym_1256.aux_sym_2528] using this

theorem finset_sum_le_lem_19 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, aux_sym_6129 z (u i) ≤ aux_sym_6129 z
    (aux_sym_5842 u N) := by
  convert aux_sym_10020.finset_sum_le_lem_19 z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [aux_sym_1256.aux_sym_5842, aux_sym_10020.aux_sym_5842, ih]

theorem sum_lem_175 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, aux_sym_6129 z (u i) ≤ aux_sym_6129 z
    (aux_sym_4518 s u) := by
  suffices ∀ l : List X, (l.map (aux_sym_6129 z)).sum ≤ aux_sym_6129 z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [aux_eq_zero_lem_235]
  | cons a l ih => simpa using by linarith [aux_lem_27896 z a (l.foldr (· ⊞₂ ·) 0)]

theorem dist_le_lem_69 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (aux_sym_1581 u N) (aux_sym_1581 u' N) ≤ δ := by
  rw [aux_sym_1581, aux_sym_1581, aux_sym_4249.aux_sym_10020.aux_sym_9889]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (dist_eq_zero_lem u u' N h)

theorem AuxNs5943.aux_sym_4518 {𝒦 : Set X} (h : AuxNs5943 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 :=
  AuxNs811.aux_mem_lem_2314 h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem dist_sum_le_of_finset_lem_2 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_lem_4 u u' s.toList

theorem eq_of_finset_lem_289 {𝒦 : Set X} (h : AuxNs938 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u :=
  AuxNs811.eq_of_list_lem_19 h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem aux_sym_105 {h_step_50751 h_step_55341 h_step_38946 : Set X} (h₀ : AuxNs5943 h_step_50751) (c₀ : IsClosed h_step_50751) (h₁ : AuxNs5943 h_step_55341)
    (c₁ : IsClosed h_step_55341)
    (h₂ : AuxNs5943 h_step_38946) (c₂ : IsClosed h_step_38946) (h : ∀ y ∈ h_step_38946, proj h_step_55341 y ∈ h_step_50751) (u : X) :
    aux_sym_2804 (proj h_step_55341 u) ^ 2 + aux_sym_2804 (proj h_step_38946 u) ^ 2 ≤ aux_sym_2804 u ^ 2 + aux_sym_2804 (proj h_step_50751 u) ^ 2 := by
  have : dist u (proj h_step_50751 u) ^ 2 ≤ dist u (proj h_step_55341 (proj h_step_38946 u)) ^ 2 := by
    gcongr; exact dist_le_lem_261 (AuxNs5943.aux_sym_571 h₀ c₀) u (h _ (aux_sym_5184 (AuxNs5943.aux_sym_571 h₂ c₂) u))
  linarith [dist_le_lem_324 (AuxNs5943.aux_sym_571 h₁ c₁) u (proj h_step_38946 u), AuxNs6234.dist_eq_lem_30 h₀ c₀ u,
    AuxNs6234.dist_eq_lem_30 h₁ c₁ u, AuxNs6234.dist_eq_lem_30 h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction auxDef_4947 X] {Γ Δ Θ : Type}

def aux_sym_34 (Z : aux_sym_1797 → Γ) (y : X) : Prop := ∀ g : auxDef_4947, aux_decl_574 g Z = Z → g • y = y

def aux_sym_6945 (y : X) : Prop := ∀ g : auxDef_4947, g • y = y

def AuxNs6681 (I : Finset aux_sym_247) (y : X) : Prop :=
  ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), Renaming g.1 I' → Disjoint I I' → g • y = y

def aux_sym_788.aux_sym_7508 (B : aux_sym_788) (y : X) : Prop := AuxNs6681 B.I (B.g⁻¹ • y)

def auxDef_10762 (y : X) : Prop := ∃ I, AuxNs6681 I y

def AuxNs3134 (y : X) : Prop := ∃ I, aux_sym_34 (aux_sym_9859 I) y

def Eqv [Fintype Γ] (x : (aux_sym_1797 → Γ) → X) : Prop := ∀ (g : auxDef_4947)
    (E : aux_sym_1797 → Γ), AuxNs2909 E → g • x E = x (aux_decl_574 g E)

open Classical in
def auxDef_13770 (E₀ : aux_sym_1797 → Γ) (y : X) (E : aux_sym_1797 → Γ) : X := if h : ∃ g : auxDef_4947, aux_decl_574 g E₀ = E then
    h.choose • y else y

theorem aux_sym_34.mono {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : auxDef_10189 Z Z') : aux_sym_34 Z' y :=
  fun g hg => h g (funext fun ω => aux_sym_5944 _ _ (congrFun hg ω))

theorem aux_sym_34.smul {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (g : auxDef_4947) : aux_sym_34 (aux_decl_574 g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [aux_decl_574, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem aux_sym_6945.aux_sym_35 {y : X} (h : aux_sym_6945 y) (Z : aux_sym_1797 → Γ) : aux_sym_34 Z y :=
  fun g _ => h g

theorem aux_sym_34.aux_lem_32935 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : Loc Z) : AuxNs3134 y :=
  aux_sym_5944.imp fun _ hI => aux_sym_34.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem aux_sym_34.aux_sym_7447 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) {I : Finset aux_sym_247}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) :
    AuxNs6681 I y :=
  fun g _ hg hd => h g (Renaming.eq_of_finset_lem_117 hg hd.symm aux_sym_5944)

theorem aux_sym_34.on {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) {B : aux_sym_788} (aux_sym_5944 : B.auxDef_12924 Z) : B.aux_sym_7508 y := by
  refine aux_sym_34.aux_sym_7447 (h.smul B.g⁻¹) ?_
  rw [iff_of_finset_lem_54, aux_eq_lem_11065, aux_sym_4249.aux_sym_384.aux_sym_7508, Setoid.le_def]
  exact fun hab => aux_sym_5944 (show aux_sym_4249.aux_sym_3124 B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem AuxNs6681.mono {I J : Finset aux_sym_247} {y : X} (h : AuxNs6681 I y) (aux_sym_5952 : I ⊆ J) : AuxNs6681 J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left aux_sym_5952 hd)

theorem AuxNs6681.aux_sym_8974 {I I₁ I₂ : Finset aux_sym_247} {y : X} (h : AuxNs6681 (I ∪ I₁) y) {g : auxDef_4947}
    (hg : AuxNs4454 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : AuxNs6681 (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', h_step_44673, h₁, h₂⟩ := AuxNs811.exists_of_finset_lem_9 hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' h_step_44673
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem aux_sym_8342 {I : Finset aux_sym_247} {a b : aux_sym_1797} : aux_sym_90 I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold aux_sym_90; rw [Setoid.ker_def, funext_iff]; simp

private theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {a b : aux_sym_1797} : aux_sym_3124 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold aux_sym_3124; rw [Setoid.ker_def, funext_iff]; simp

private theorem aux_iff_lem_1745 {Y Y' : aux_sym_384 aux_sym_247} {q : Equiv.Perm aux_sym_1797}
    (h : Y.move q = Y') (a b : aux_sym_1797) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem eq_of_finset_lem_94 (A I : Finset aux_sym_247) : aux_sym_90 (A \ I) = aux_sym_3124 I ⊓ aux_sym_90 A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, aux_iff_lem_2007, aux_sym_8342, Finset.mem_sdiff]; grind

private theorem of_finset_lem_30 {g : Equiv.Perm aux_sym_1797} {I' : Finset aux_sym_247} (hg : Renaming g I')
    {u v : aux_sym_1797} (h : aux_sym_3124 I' (g u) (g v)) : aux_sym_3124 I' u v := by
  let w : aux_sym_1797 := fun n => if n ∈ I' then u n else v n
  have hw := aux_iff_lem_2007.1 (hg.2 u w (aux_iff_lem_2007.2 fun n hn => by simp [w, hn]))
  have := aux_iff_lem_2007.1 h; have := aux_sym_8342.1 (hg.1 w); have := aux_sym_8342.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact aux_iff_lem_2007.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem iff_of_finset_lem_28 {g : Equiv.Perm aux_sym_1797} {I I' : Finset aux_sym_247}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : aux_sym_1797) : aux_sym_90 I u v ↔ aux_sym_90 I (g u) (g v) := by
  have := aux_sym_8342.1 (hg.1 u); have := aux_sym_8342.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [aux_sym_8342]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := aux_iff_lem_2007.1 (hg.2 u v (aux_iff_lem_2007.2 fun n hn => h n (hd' hn))); grind
  · have := aux_iff_lem_2007.1 (of_finset_lem_30 hg (aux_iff_lem_2007.2 fun n hn => h n (hd' hn))); grind

private theorem aux_eq_lem_9596 {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : aux_sym_384.move (↑g) (aux_sym_90 I) = aux_sym_90 I :=
  Setoid.ext fun ω ω' => (iff_of_finset_lem_28 hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem of_finset_lem_148 {k : Equiv.Perm aux_sym_1797} {J I : Finset aux_sym_247} (hk : Renaming k J)
    (hfix : ∀ a, aux_sym_3124 I (k a) a) (hoff : ∀ a b, aux_sym_90 I a b → aux_sym_90 I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [eq_of_finset_lem_94]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => aux_iff_lem_2007.2 fun n hn => ?_⟩
  let c : aux_sym_1797 := fun m => if m ∈ I then b m else a m
  refine (aux_sym_8342.1 (hoff a c (aux_sym_8342.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (aux_iff_lem_2007.1 (hk.2 c b (aux_iff_lem_2007.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases h_step_24723 : m ∈ I
  · simp [c, h_step_24723]
  · simpa [c, h_step_24723] using aux_iff_lem_2007.1 hab m (Finset.mem_sdiff.2 ⟨hm, h_step_24723⟩)

private theorem of_finset_lem_205 {I I' : Finset aux_sym_247} {z : X} (hz : AuxNs6681 I z) {q : auxDef_4947}
    (h_step_20624 : (aux_sym_3124 I).move (q : Equiv.Perm aux_sym_1797) = aux_sym_3124 I')
    (hoff : (aux_sym_90 I).move (q : Equiv.Perm aux_sym_1797) = aux_sym_90 I') : AuxNs6681 I' (q • z) := by
  intro h J hh hd
  set k : auxDef_4947 := q⁻¹ * h * q
  have h_step_51432 : ∀ a, (q : Equiv.Perm aux_sym_1797) ((k : Equiv.Perm aux_sym_1797) a) =
      (h : Equiv.Perm aux_sym_1797) ((q : Equiv.Perm aux_sym_1797) a) := fun a => by simp [k]
  have hm := aux_eq_lem_9596 hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : AuxNs4763 (k : Equiv.Perm aux_sym_1797))
  have hk := of_finset_lem_148 (I := I) hJ₀ (fun a => (aux_iff_lem_1745 h_step_20624 _ _).2 (by
      rw [h_step_51432, aux_iff_lem_2007]; exact fun m hm => aux_sym_8342.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [aux_iff_lem_1745 hoff, h_step_51432, h_step_51432, ← aux_iff_lem_1745 hm]
      exact (aux_iff_lem_1745 hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem AuxNs6681.renaming {I : Finset aux_sym_247} {y : X} (h : AuxNs6681 I y) {g : auxDef_4947}
    (hg : Renaming g.1 I) :
    AuxNs6681 I (g • y) :=
  of_finset_lem_205 h hg.eq_of_finset_lem_403.1 hg.eq_of_finset_lem_403.2

theorem aux_sym_788.aux_sym_7508.aux_sym_6757 {B : aux_sym_788} {y : X} (h : B.aux_sym_7508 y) : auxDef_10762 y := by
  obtain ⟨J, aux_sym_5952⟩ := (B.g.2 : AuxNs4763 (B.g : Equiv.Perm aux_sym_1797))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ AuxNs6681.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (aux_sym_5952.mono Finset.subset_union_right)⟩

theorem aux_sym_34.aux_sym_6757 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : Loc Z) : auxDef_10762 y :=
  ⟨_, aux_sym_34.aux_sym_7447 h aux_sym_5944.choose_spec⟩

private theorem aux_lem_18275 {B B' : aux_sym_788} (aux_sym_6589 : B.aux_sym_353 = B'.aux_sym_353) (hc : B.aux_sym_5928 = B'.aux_sym_5928) {y : X}
    (hy : B.aux_sym_7508 y) : B'.aux_sym_7508 y := by
  have e : ∀ Y Y' : aux_sym_384 aux_sym_247, Y.move (B.g : Equiv.Perm aux_sym_1797) = Y'.move (B'.g : Equiv.Perm aux_sym_1797) →
      Y.move ((B'.g⁻¹ * B.g : auxDef_4947) : Equiv.Perm aux_sym_1797) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, aux_sym_384.move_mul, h, ← aux_sym_384.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [aux_sym_788.aux_sym_7508, mul_smul] using of_finset_lem_205 hy (e _ _ aux_sym_6589) (e _ _ hc)

theorem aux_sym_788.aux_iff_lem_860 {B B' : aux_sym_788} (h : B.aux_sym_353 = B'.aux_sym_353) (h' : B.aux_sym_5928 = B'.aux_sym_5928)
    (y : X) : B.aux_sym_7508 y ↔ B'.aux_sym_7508 y :=
  ⟨aux_lem_18275 h h', aux_lem_18275 h.symm h'.symm⟩

theorem Eqv.aux_sym_35 [Fintype Γ] {x : (aux_sym_1797 → Γ) → X} (h : Eqv x) {E : aux_sym_1797 → Γ}
    (hE : AuxNs2909 E) : aux_sym_34 E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (aux_sym_1797 → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : AuxNs234 f) :
    Eqv fun E : aux_sym_1797 → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (AuxNs2909.comp hE hf)

theorem aux_eq_lem_8032 {E₀ : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 E₀ y) (g : auxDef_4947) : auxDef_13770 E₀ y
    (aux_decl_574 g E₀) = g • y := by
  have hex : ∃ g', aux_decl_574 g' E₀ = aux_decl_574 g E₀ := ⟨g, rfl⟩
  simp only [auxDef_13770, hex, dite_true]
  have hfix : aux_decl_574 (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (aux_decl_574 g⁻¹) hex.choose_spec).trans
    (show aux_decl_574 (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem aux_eq_lem_10563 [Fintype Γ] {E₀ : aux_sym_1797 → Γ} {y : X} (h₀ : AuxNs2909 E₀) (h : aux_sym_34 E₀ y) :
    Eqv (auxDef_13770 E₀ y) ∧ auxDef_13770 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (aux_eq_lem_8032 h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (aux_sym_1069.aux_lem_22646 h₀ hE)
  rw [aux_eq_lem_8032 h, show aux_decl_574 g (aux_decl_574 g' E₀) = aux_decl_574 (g * g') E₀ from rfl, aux_eq_lem_8032 h,
    mul_smul]

variable [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

def aux_decl_921 (Z : aux_sym_1797 → Γ) (u : X) : X := proj {y | aux_sym_34 Z y} u

def aux_sym_10645 (u : X) : X := proj {y | aux_sym_6945 y} u

def finsetDef_238 (I : Finset aux_sym_247) (u : X) : X := proj {y | AuxNs6681 I y} u

def AuxNs3846 (x : X) : Prop := ∀ p : X, aux_sym_6945 p → aux_sym_6129 x p ≤ 0

variable [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]

theorem aux_sym_9332 (g : auxDef_4947) : g • (0 : X) = 0 := by
  rw [← aux_sym_10020.zero_smul' (0 : X), smul_comm, aux_sym_10020.zero_smul', aux_sym_10020.zero_smul']

theorem aux_sym_5795 (g : auxDef_4947) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, aux_eq_lem_12994 g x y ⟨by norm_num, by norm_num⟩]

theorem aux_sym_5245 (g : auxDef_4947) (x y : X) : aux_sym_6129 (g • x) (g • y) = aux_sym_6129 x y := by
  simp only [aux_sym_6129, aux_sym_2804]
  conv_lhs => rw [← aux_sym_9332 (X := X) g]
  simp only [_root_.dist_smul]

theorem eq_of_finset_lem_52 (g : auxDef_4947) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • aux_sym_4518 s u = aux_sym_4518 s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact aux_sym_9332 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_5795, ih]

theorem aux_eq_lem_15768 (g : auxDef_4947) {𝒦 : Set X} (h : AuxNs2133 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact AuxNs355.aux_eq_lem_3332 (isometry_smul X g) h u

private theorem aux_eq_lem_14467 (g : auxDef_4947) (x y : X) : g • AuxNs355.mid x y = AuxNs355.mid
    (g • x) (g • y) := by
  have hm := AuxNs355.dist_le_lem_113 (g • x) (g • y) (g • AuxNs355.mid x y)
  have hx := AuxNs355.dist_le_lem_113 x y x
  have hy := AuxNs355.dist_le_lem_113 x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • AuxNs355.mid x y) (AuxNs355.mid (g • x) (g • y))])

private theorem aux_eq_lem_14051 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) :
    (g • · : X → X) '' {y | aux_sym_34 Z y} = {y | aux_sym_34 (aux_decl_574 g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact aux_sym_34.smul hx g
  · have h := aux_sym_34.smul hy g⁻¹
    rwa [show aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z from funext fun i => by simp [aux_decl_574, Equiv.Perm.inv_def]] at h

theorem aux_eq_lem_13789 (S : Set auxDef_4947) : AuxNs5943 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← aux_sym_10020.zero_smul' (0 : X), smul_comm, aux_sym_10020.zero_smul', aux_sym_10020.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [aux_sym_10020.box, smul_comm, aux_eq_lem_14467, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem aux_lem_5172 (Z : aux_sym_1797 → Γ) : AuxNs5943 {y : X | aux_sym_34 Z y} ∧ IsClosed {y : X | aux_sym_34 Z y} :=
  aux_eq_lem_13789 fun g => aux_decl_574 g Z = Z

theorem aux_lem_2902 : AuxNs5943 {y : X | aux_sym_6945 y} ∧ IsClosed {y : X | aux_sym_6945 y} := by
  simpa only [aux_sym_6945, Set.mem_univ, forall_const] using aux_eq_lem_13789 (X := X) Set.univ

theorem of_finset_lem_31 (I : Finset aux_sym_247) : AuxNs5943 {y : X | AuxNs6681 I y} ∧ IsClosed
    {y : X | AuxNs6681 I y} := by
  simpa only [AuxNs6681, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    aux_eq_lem_13789 (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem aux_sym_6925 (B : aux_sym_788) : AuxNs5943 {y : X | B.aux_sym_7508 y} ∧ IsClosed {y : X | B.aux_sym_7508 y} := by
  obtain ⟨hc, aux_sym_446⟩ := of_finset_lem_31 (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, aux_sym_446.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (AuxNs6681 B.I) (aux_sym_9332 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (AuxNs6681 B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (AuxNs6681 B.I) (aux_sym_5795 B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem aux_eq_lem_10587 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) (u : X) : g • aux_decl_921 Z u = aux_decl_921 (aux_decl_574 g Z) (g • u) := by
  have hS : AuxNs5943 {y : X | aux_sym_34 Z y} ∧ IsClosed {y : X | aux_sym_34 Z y} :=
    aux_eq_lem_13789 {h | aux_decl_574 h Z = Z}
  have h := AuxNs355.aux_eq_lem_3332 (isometry_smul X g) (AuxNs5943.aux_sym_571 hS.1 hS.2) u
  rwa [aux_eq_lem_14051] at h

theorem aux_eq_lem_6955 (g : auxDef_4947) (u : X) : aux_sym_10645 (g • u) = aux_sym_10645 u ∧ g • aux_sym_10645 u = aux_sym_10645 u := by
  obtain ⟨hc, aux_sym_446⟩ := aux_lem_2902 (X := X)
  have hfix : g • aux_sym_10645 u = aux_sym_10645 u := (dist_le_lem_121 hc aux_sym_446 u).1 g
  have h_step_5657 : (fun x : X => g • x) '' {y | aux_sym_6945 y} = {y | aux_sym_6945 y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show aux_sym_6945 (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := aux_eq_lem_15768 g (AuxNs5943.aux_sym_571 hc aux_sym_446) u
  rw [h_step_5657] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem aux_eq_lem_9214 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z)
    (u : X) : aux_decl_921 Z u = aux_decl_921 Z' u := by
  unfold aux_decl_921
  congr 1
  exact Set.ext fun _ => ⟨fun hy => aux_sym_34.mono hy h, fun hy => aux_sym_34.mono hy h'⟩

theorem aux_eq_lem_8332 (c : Γ) (u : X) : aux_decl_921 (fun _ => c) u = aux_sym_10645 u := by
  unfold aux_decl_921 aux_sym_10645
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem aux_iff_lem_2107 (x : X) : AuxNs3846 x ↔ aux_sym_10645 x = 0 := by
  obtain ⟨hc, aux_sym_446⟩ := aux_lem_2902 (X := X)
  obtain ⟨hmem, aux_sym_6294, hle, -⟩ := dist_le_lem_121 hc aux_sym_446 x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | aux_sym_6945 y} x = 0 from h0, aux_eq_zero_lem_1076])⟩
  have hsq : aux_sym_2804 (aux_sym_10645 x) ^ 2 = 0 := le_antisymm (aux_sym_6294 ▸ hx _ hmem) (sq_nonneg _)
  exact aux_iff_lem_479.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem AuxNs3846.g {x : X} (h : AuxNs3846 x) (g : auxDef_4947) : AuxNs3846 (g • x) := fun p hp =>
  (congrArg (aux_sym_6129 (g • x)) (hp g)).symm.trans (aux_sym_5245 g x p) ▸ h p hp

theorem AuxNs3846.smul {x : X} (h : AuxNs3846 x) (c : ℝ≥0) : AuxNs3846 (c • x) := fun p hp => by
  rw [aux_sym_1725]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem aux_lem_21211 : IsClosed {x : X | AuxNs3846 x} := by
  have h_step_10179 : {x : X | AuxNs3846 x} = ⋂ p ∈ {p : X | aux_sym_6945 p}, {x | aux_sym_6129 x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [h_step_10179]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold aux_sym_10020.aux_sym_6129 aux_sym_10020.aux_sym_2804; fun_prop)
    continuous_const

structure AuxNs6822 (I I₁ : Finset aux_sym_247) (σ : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247) : Prop where
  fld_963 : Disjoint I I₁
  aux_sym_8974 : ∀ i, AuxNs4454 (σ i) I₁ (J i)
  aux_sym_2695 : ∀ i, Disjoint (J i) (I ∪ I₁)
  aux_sym_9193 : Pairwise fun i i' => Disjoint (J i) (J i')

theorem aux_lem_8330 {I I₁ : Finset aux_sym_247} (h : Disjoint I I₁) (I₀ : Finset aux_sym_247) :
    ∃ σ J, AuxNs6822 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, aux_sym_5952, h_step_38512⟩ := AuxNs811.finset_exists_lem_5 I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (aux_sym_5952 i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), h_step_38512⟩,
    fun i => (aux_sym_5952 i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def subgroupFinsetDef_7 (Z : aux_sym_1797 → Γ) (I : Finset aux_sym_247) : Subgroup auxDef_4947 where
  carrier := {g | aux_decl_574 g Z = Z ∧ ∃ I', aux_sym_4249.Renaming (g : Equiv.Perm aux_sym_1797) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show aux_decl_574 _ (aux_decl_574 _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.aux_sym_62 ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using AuxNs811.aux_eq_lem_7773 g Z, I', by simpa using hr.aux_decl_130, hd⟩

private theorem aux_lem_21884 (S : Set auxDef_4947) : AuxNs2133 {y : X | ∀ g ∈ S, g • y = y} :=
  AuxNs5943.aux_sym_571 (aux_eq_lem_13789 S).1 (aux_eq_lem_13789 S).2

private theorem eq_of_subgroup_lem_8 (H : Subgroup auxDef_4947) {C : Set X} (hC : AuxNs2133 C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : auxDef_4947)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have h_step_22970 : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : AuxNs2133 C₀ := by
    refine AuxNs2133.i_inter_lem (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : auxDef_4947) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, h_step_22970⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact aux_eq_lem_12994 _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have aux_sym_8175 : ∀ g ∈ H, g • y = y := aux_sym_5184 (aux_lem_21884 H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine eq_of_dist_lem hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (aux_sym_5184 hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), aux_sym_8175 g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [aux_eq_lem_16652 hC₀ h_step_22970] using (aux_lem_19695 hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from eq_of_dist_lem (aux_lem_21884 H) hy' hle) ▸
      aux_sym_5184 hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem eq_of_subgroup_dist_lem (Z : aux_sym_1797 → Γ) (H : Subgroup auxDef_4947) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, aux_decl_574 g Z = Z) {K : Finset aux_sym_247 → Set X}
    (hK : ∀ A, AuxNs2133 (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : auxDef_4947, aux_decl_574 k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = aux_decl_921 Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set auxDef_4947), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set auxDef_4947), g • y = y}
  obtain ⟨aux_sym_446, -⟩ := tendsto_nhds_lem_84 hK hmono u
  have hy : proj F u ∈ _ := eq_of_subgroup_lem_8 H aux_sym_446 fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (aux_eq_lem_4651 (aux_lem_21884 {g | aux_decl_574 g Z = Z}) (aux_lem_21884 H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k h_step_42868 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k h_step_42868 A z hz (proj F u) (aux_sym_5184 (aux_lem_21884 H) u)]

private theorem of_finset_lem_194 (Z : aux_sym_1797 → Γ) {W : aux_sym_1797 → Δ} {I B : Finset aux_sym_247}
    (hW : DependsOn W (I : Set aux_sym_247)) (hIB : I ⊆ B) : auxDef_10189 (aux_sym_352 Z W) (aux_sym_352 Z (aux_sym_9859 B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem eq_of_finset_lem_78 {I I₁ : Finset aux_sym_247} (hd : Disjoint I I₁) {Z : aux_sym_1797 → Γ} {Z₁ : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (h_step_36164 : DependsOn Z₁ (I₁ : Set aux_sym_247)) {u : X}
             (hu : aux_sym_34 (aux_sym_352 Z Z₁) u) :
    finsetDef_238 I u = aux_decl_921 Z u := by
  have h_step_14564 := hd
  refine eq_of_subgroup_dist_lem Z (subgroupFinsetDef_7 Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.eq_of_finset_lem_117 hr hd.symm aux_sym_5944, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | aux_sym_34 (aux_sym_352 Z (aux_sym_9859 (A \ I))) z})
        (fun A => aux_lem_21884 {g | aux_decl_574 g (aux_sym_352 Z (aux_sym_9859 (A \ I))) = _})
    (fun A A' hA z hz => aux_sym_34.mono hz (of_finset_lem_194 Z
      (aux_sym_1069.of_finset_lem_354 _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨h_step_53240, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := aux_sym_34.smul hu h
    rw [AuxNs811.aux_eq_lem_9694, h_step_53240] at hfix
    show aux_sym_34 _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨h_step_14564.symm, hd⟩)]
    exact aux_sym_34.mono hfix (of_finset_lem_194 Z (aux_sym_1069.of_finset_lem_187
      (hr.mono Finset.subset_union_right) (h_step_36164.mono (by simp))) le_rfl)
  obtain ⟨J, aux_sym_5952⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := finset_exists_lem_3 (A \ I) (I ∪ J)
  have h_step_51619 := (AuxNs4454.renaming hex).1
  have h_step_17681 : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have h_step_25485 := Renaming.eq_of_finset_lem_117 h_step_51619 h_step_17681 aux_sym_5944
  have h_step_32633 : DependsOn (aux_decl_574 π (aux_sym_9859 (A \ I))) (A' : Set aux_sym_247) := by
    simpa using AuxNs4454.finset_lem hex (J := ∅) (by simp)
      (by simpa using aux_sym_1069.of_finset_lem_354 (A \ I))
  have h_step_49685 : k • π • z = π • z := by
    have hfz := aux_sym_34.smul hz π
    rw [AuxNs811.aux_eq_lem_9694, h_step_25485] at hfz
    refine hfz k ?_
    rw [AuxNs811.aux_eq_lem_9694, hk, Renaming.eq_of_finset_lem_117 aux_sym_5952
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm h_step_32633]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨h_step_25485, _, h_step_51619, h_step_17681⟩, _root_.dist_smul, h_step_49685, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem eq_of_finset_lem_108 {I₁ : Finset aux_sym_247} {u : X} (hu : AuxNs6681 I₁ u) : finsetDef_238 ∅ u = aux_sym_10645 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem aux_sym_1126 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : AuxNs6388 Z Z' E) (hE : auxDef_10189 E Z) {u : X}
    (hu : aux_sym_34 Z' u) : aux_decl_921 Z u = aux_decl_921 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, h_step_14564, h_step_25692, h_step_55675⟩ := AuxNs6388.aux_lem_28708 h hE hI
  have hT := aux_sym_1069.of_finset_lem_354 I₁
  have h_step_31718 : aux_sym_34 (aux_sym_352 E (aux_sym_9859 I₁)) (g • u) := aux_sym_34.mono (aux_sym_34.smul hu g) h_step_55675
  refine MulAction.injective g ?_
  show g • aux_decl_921 Z u = g • aux_decl_921 E u
  rw [aux_eq_lem_10587, aux_eq_lem_10587, h_step_25692, AuxNs811.aux_eq_lem_15845 hE h_step_25692,
    ← eq_of_finset_lem_78 h_step_14564 hI hT (aux_sym_34.mono h_step_31718 fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), eq_of_finset_lem_78 h_step_14564 (aux_sym_1069.aux_lem_12682 hI hE) hT h_step_31718]

theorem aux_eq_lem_13788 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {u : X}
    (hu : aux_sym_34 Z' u) : aux_decl_921 Z u = aux_sym_10645 u := by
  rw [aux_sym_1126 (AuxNs811.aux_lem_947 h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem of_finset_lem_168 (I : Finset aux_sym_247) : AuxNs2133 {y : X | AuxNs6681 I y} :=
  AuxNs5943.aux_sym_571 (of_finset_lem_31 I).1 (of_finset_lem_31 I).2

theorem finset_eq_lem_124 {I I₀ : Finset aux_sym_247} (hd : Disjoint I I₀) {Z : aux_sym_1797 → Γ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) {u : X}
    (hu : AuxNs6681 I u) :
    proj {y : X | ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), aux_decl_574 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      aux_decl_921 Z u := by
  have hQ : AuxNs811.finsetDef_211 (fun g _ => aux_decl_574 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.eq_of_finset_lem_117 hσ hS.symm aux_sym_5944
    have h2 : aux_decl_574 σ⁻¹ Z = Z := by simpa [h1] using AuxNs811.aux_eq_lem_7773 σ Z
    show aux_decl_574 σ⁻¹ (aux_decl_574 g (aux_decl_574 σ Z)) = Z
    rw [h1, hg, h2]
  refine (AuxNs811.eq_of_finset_lem_201 aux_sym_9332 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, aux_sym_5952⟩ := g.2
  exact h g J hg aux_sym_5952 (Finset.disjoint_empty_right J)

theorem of_finset_lem_159 {I : Finset aux_sym_247} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (u : X) :
    AuxNs6681 I (aux_decl_921 Z u) := fun g _ hr hd =>
  aux_sym_5184 (aux_lem_21884 {g | aux_decl_574 g Z = Z}) u g (Renaming.eq_of_finset_lem_117 hr hd.symm aux_sym_5944)

private theorem aux_eq_lem_7673 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : ℕ → X) (n : ℕ) :
    aux_sym_1581 u (n + 1) = AuxNs355.auxDef_12919 u n := by
  have h : ∀ n, aux_sym_1256.aux_sym_5842 u n = aux_sym_10020.aux_sym_5842 u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show aux_sym_10020.box _ _ = aux_sym_10020.box _ _; rw [ih]
  rw [aux_sym_10020.nnreal_eq_lem_61, aux_sym_1581, h]
  push_cast
  rfl

private theorem eq_of_finset_lem_405 {σ : auxDef_4947} {I B : Finset aux_sym_247} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : finsetDef_238 I (σ • u) = finsetDef_238 I u := by
  have hL := of_finset_lem_168 (X := X) I
  have hK : (σ • ·) '' {y : X | AuxNs6681 I y} = {y | AuxNs6681 I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [finsetDef_238, ← hK, ← aux_eq_lem_15768 σ hL]
  exact AuxNs355.aux_sym_5184 hL u σ B hσ hB

private theorem eq_of_finset_lem_120 {I A F : Finset aux_sym_247} (hF : Disjoint F (I ∪ A)) {v : X}
    (aux_sym_6589 : AuxNs6681 (I ∪ F) v) : AuxNs355.proj {y : X | AuxNs6681 (I ∪ A) y} v = finsetDef_238 I v := by
  have e : ∀ J, {y : X | AuxNs6681 (I ∪ J) y} = AuxNs811.finsetDef_312 X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr aux_sym_5952 => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, aux_sym_5952.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have aux_sym_5952 : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [finsetDef_238, ← Finset.union_sdiff_self_eq_union, e, AuxNs811.eq_of_finset_lem_201 aux_sym_9332
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) aux_sym_6589 aux_sym_5952, ← e, Finset.union_empty]

private theorem of_finset_lem_383 {I I₁ : Finset aux_sym_247} {σ : ℕ → auxDef_4947} {J : ℕ → Finset aux_sym_247}
    (hC : AuxNs6822 I I₁ σ J) {u : X} (hu : AuxNs6681 (I ∪ I₁) u) :
    AuxNs811.AuxNs2807 (fun i => σ i • u) (finsetDef_238 I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.fld_963, (Finset.disjoint_union_right.1 (hC.aux_sym_2695 i)).1.symm⟩
  have h_step_21010 : ∀ i, AuxNs6681 (I ∪ J i) (σ i • u) := fun i => hu.aux_sym_8974 (hC.aux_sym_8974 i) (hdisj i)
  intro M i
  refine ⟨{y | AuxNs6681 (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, of_finset_lem_168 _,
    fun a y hy => (of_finset_lem_31 _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (h_step_21010 j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [eq_of_finset_lem_120 ?_ (h_step_21010 i),
      eq_of_finset_lem_405 (AuxNs4454.renaming (hC.aux_sym_8974 i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.aux_sym_2695 i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.aux_sym_9193 (Finset.ne_of_mem_erase hj).symm⟩

private theorem aux_eq_lem_14871 (g : auxDef_4947) (u : X) : aux_sym_2804 (g • u) = aux_sym_2804 u := by
  rw [aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← _root_.dist_smul g u 0, aux_sym_9332]

private theorem dist_le_lem_129 {x : ℕ → X} {p u : X} (hA : AuxNs811.AuxNs2807 x p)
    (hr : ∀ i, aux_sym_2804 (x i) ≤ aux_sym_2804 u) {N : ℕ} (hN : 0 < N) : dist (aux_sym_1581 x N) p ^ 2 ≤ aux_sym_2804 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [aux_eq_lem_7673]
  push_cast
  exact AuxNs811.AuxNs2807.aux_sym_181 hA hr n

theorem dist_le_lem_334 {I I₁ σ J} (h : AuxNs6822 I I₁ σ J) {u : X} (hu : AuxNs6681 (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (aux_sym_1581 (fun i => σ i • u) N) (finsetDef_238 I u) ^ 2 ≤ aux_sym_2804 u ^ 2 / N :=
  dist_le_lem_129 (of_finset_lem_383 h hu) (fun i => (aux_eq_lem_14871 _ u).le) hN

structure AuxStruct139 (Z : aux_sym_1797 → Γ) (aux_sym_9454 : ℕ → aux_sym_1797 → Δ) (g : ℕ → auxDef_4947) : Prop where
  keep : ∀ i, aux_decl_574 (g i) Z = Z
  move : ∀ i, aux_decl_574 (g i) (aux_sym_9454 0) = aux_sym_9454 i
  ind : ∀ i, Indep (aux_sym_9454 i) (aux_sym_352 Z fun ω (l : Fin i) => aux_sym_9454 l ω)

theorem tendsto_nhds_le_lem_16 {Z : aux_sym_1797 → Γ} {aux_sym_9454 : ℕ → aux_sym_1797 → Δ} {g} (h : AuxStruct139 Z aux_sym_9454 g) {u : X}
    (hu : aux_sym_34 (aux_sym_352 Z (aux_sym_9454 0)) u) :
    (∀ N : ℕ, 0 < N → dist (aux_sym_1581 (fun i => g i • u) N) (aux_decl_921 Z u) ^ 2 ≤ aux_sym_2804 u ^ 2 / N) ∧
    Tendsto (aux_sym_2528 fun i => g i • u) atTop (𝓝 (aux_decl_921 Z u)) := by
  have hx : ∀ j, aux_sym_34 (aux_sym_352 Z (aux_sym_9454 j)) (g j • u) := fun j => by
    have := aux_sym_34.smul hu (g j)
    rwa [AuxNs811.aux_eq_lem_9694, h.keep j, h.move j] at this
  have aux_sym_5944 := aux_lem_5172 (X := X) Z
  have hp : ∀ i, g i • aux_decl_921 Z u = aux_decl_921 Z u := fun i =>
    aux_sym_5184 (AuxNs5943.aux_sym_571 aux_sym_5944.1 aux_sym_5944.2) u (g i) (h.keep i)
  have hA : AuxNs811.AuxNs2807 (fun i => g i • u) (aux_decl_921 Z u) := fun N i => by
    have hV := aux_lem_5172 (X := X) (AuxNs811.auxDef_259 Z aux_sym_9454 i (N + 1))
    refine ⟨_, AuxNs5943.aux_sym_571 hV.1 hV.2, hV.1.smul, fun j hj hji =>
      aux_sym_34.mono (hx j) (AuxNs811.aux_lem_11246 (by omega) hji), ?_⟩
    have hF : auxDef_10189 Z (AuxNs811.auxDef_259 Z aux_sym_9454 i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := aux_sym_1126 (AuxNs811.aux_lem_23699
        (AuxNs811.aux_lem_3622 h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := aux_eq_lem_10587 (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, aux_sym_2804 (g i • u) ≤ aux_sym_2804 u := fun i => (aux_eq_lem_14871 _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => dist_le_lem_129 hA hr hN, AuxNs811.AuxNs2807.tendsto_nhds_lem_15 hA hr⟩

theorem dist_card_le_of_subgroup_lem (S : Subgroup auxDef_4947) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (aux_sym_1581 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ aux_sym_2804 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : auxDef_4947)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := aux_eq_lem_13789 (X := X) (S : Set auxDef_4947)
  have hn := AuxNs6234.dist_eq_lem_30 hK.1 hK.2 u
  simp only [aux_eq_lem_7673, hfix]
  refine (AuxNs355.aux_sym_9358 (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem dist_le_of_finset_lem {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset aux_sym_247) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I' → g • y = y} u)
        (aux_decl_921 Z u) ≤ ε := by
  set K : Finset aux_sym_247 → Set X := fun I => {y | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : AuxNs5943 (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using aux_eq_lem_13789 (X := X) {g | aux_decl_574 g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | aux_sym_34 Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := tendsto_nhds_lem_21 (fun I => AuxNs5943.aux_sym_571 (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end aux_sym_4249.aux_sym_1256
