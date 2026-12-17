module

public import Proofs.General.AuxModule58
import Proofs.Topology.TendstoNhdsFilterMem
import Proofs.Finset.FinsetIUnion2
import Proofs.Finset.FinsetExists3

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

private theorem aux_eq_lem_16400 (u : ℕ → X) (N : ℕ) : aux_sym_5842 u N = aux_sym_10020.aux_sym_5842 u N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [aux_sym_5842, aux_sym_10020.aux_sym_5842, ih]
private theorem aux_eq_lem_7673 (u : ℕ → X) (n : ℕ) : aux_sym_1581 u (n + 1) = auxDef_12919 u n := by
  rw [aux_sym_1581, aux_eq_lem_16400, nnreal_eq_lem_61, Nat.cast_succ]

theorem AuxNs5943.aux_sym_571 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) : AuxNs2133 𝒦 :=
  ⟨hc, of_nnreal_lem_23 h.smul h.box, 0, h.zero⟩
theorem AuxNs5943.aux_sym_354 {𝒦 : Set X} (h : AuxNs5943 𝒦) : AuxNs5943 (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (aux_sym_10020.continuous_lem_7.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ continuous_lem_69 hx hy h.box⟩
theorem aux_le_lem_1637 (u : X) : AuxNs5943 {x | 0 ≤ aux_sym_6129 u x} ∧ IsClosed {x | 0 ≤ aux_sym_6129 u x} :=
  ⟨⟨(aux_eq_zero_lem_235 u).ge, fun c x hx => (mul_nonneg c.2 hx).trans (eq_of_nnreal_lem_359 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (aux_lem_27896 u x y)⟩,
    isClosed_le continuous_const (continuous_lem_125.comp (.prodMk_right u))⟩
theorem dist_le_lem_121 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ aux_sym_6129 z (proj 𝒦 z) = aux_sym_2804 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, aux_sym_6129 z u ≤ aux_sym_6129 (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, aux_sym_6129 z u - aux_sym_2804 u ^ 2 / 2 ≤ aux_sym_2804 (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ aux_sym_2804 (proj 𝒦 z) ^ 2 - (2 * aux_sym_6129 z u - aux_sym_2804 u ^ 2) := by
  obtain ⟨self, le⟩ := le_of_nnreal_lem_60 (h.aux_sym_571 hc) h.smul z
  have last : ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ aux_sym_2804 (proj 𝒦 z) ^ 2 - (2 * aux_sym_6129 z u - aux_sym_2804 u ^ 2) := fun u hu => by
    rw [dist_lem, aux_sym_876 u]
    linarith [le u hu]
  exact ⟨aux_sym_5184 (h.aux_sym_571 hc) z, self, le, fun u hu => by linarith [last u hu, sq_nonneg (dist u (proj 𝒦 z))], last⟩
theorem aux_eq_lem_6754 {𝒦 : Set X} (h : AuxNs5943 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, aux_sym_6129 z u = aux_sym_6129 z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨mem, self, -, -, aux_sym_3679⟩ := dist_le_lem_121 h hc z
  obtain ⟨mem', self', -, -, aux_sym_827⟩ := dist_le_lem_121 h hc z'
  have h₁ := aux_sym_3679 _ mem'
  have h₂ := aux_sym_827 _ mem
  rw [e _ mem', self', dist_comm] at h₁
  rw [← e _ mem, self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
theorem dist_finset_le_lem_4 (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), aux_sym_6129 (u i) z) / (N + 1) ≤ aux_sym_6129 (aux_sym_2528 u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (aux_sym_2528 u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), aux_sym_2804 (u i) ^ 2) / (N + 1) - aux_sym_2804 (aux_sym_2528 u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (aux_sym_2528 u N) (aux_sym_2528 u' N) ≤ (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, AuxNs2133 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → aux_sym_2528 u N ∈ 𝒦 := by
  have w₀ : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w₁ : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have mean : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range (N + 1), f i) / (N + 1) =
      ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * f i := fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low, self⟩ := sum_le_of_finset_lem_20 _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_, fun u' => mean _ ▸ dist_sum_le_lem_31 _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => aux_mem_lem_805 _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand : ∀ i, 1 / (N + 1 : ℝ) * dist (aux_sym_2528 u N) (u i) ^ 2 = 1 / (N + 1 : ℝ) * aux_sym_2804 (aux_sym_2528 u N) ^ 2 +
      1 / (N + 1 : ℝ) * aux_sym_2804 (u i) ^ 2 - 2 * (1 / (N + 1 : ℝ) * aux_sym_6129 (u i) (aux_sym_2528 u N)) := fun i => by
    rw [dist_lem, aux_sym_876]; ring
  rw [mean, mean, Finset.sum_congr rfl fun i _ => expand i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, w₁, ← Finset.mul_sum _ _ 2]
  change _ = aux_sym_2804 (aux_sym_2528 u N) ^ 2 at self
  change 1 * _ + _ - 2 * (∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * aux_sym_6129 (u i) (finsetDef_384 _ _ u)) = _
  rw [self]; ring
theorem finset_sum_le_lem_19 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, aux_sym_6129 z (u i) ≤ aux_sym_6129 z (aux_sym_5842 u N) :=
  aux_eq_lem_16400 u N ▸ aux_sym_10020.finset_sum_le_lem_19 z u N
theorem sum_lem_175 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, aux_sym_6129 z (u i) ≤ aux_sym_6129 z (aux_sym_4518 s u) := by
  rw [← Finset.sum_map_toList, aux_sym_4518]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (aux_lem_27896 z _ _)
theorem dist_le_lem_69 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (aux_sym_1581 u N) (aux_sym_1581 u' N) ≤ δ := by
  cases N with
  | zero => simpa [aux_sym_1581, aux_sym_5842] using h0
  | succ n =>
    rw [aux_eq_lem_7673, aux_eq_lem_7673]
    exact dist_le_lem_25 n fun i hi => h i (Nat.lt_succ_of_le hi)
theorem AuxNs5943.aux_sym_4518 {𝒦 : Set X} (h : AuxNs5943 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 := AuxNs811.aux_mem_lem_2314 h.zero h.box fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
theorem dist_sum_le_of_finset_lem_2 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList, aux_sym_4518, aux_sym_4518]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (dist_lem_19 _ _ _ _).trans (add_le_add_right ih _)
theorem eq_of_finset_lem_289 {𝒦 : Set X} (h : AuxNs938 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : aux_sym_4518 (insert a s) u = u a ⊞₂ aux_sym_4518 s u :=
  AuxNs811.eq_of_list_lem_19 h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
theorem aux_sym_105 {h_step_50751 h_step_55341 h_step_38946 : Set X} (h₀ : AuxNs5943 h_step_50751) (c₀ : IsClosed h_step_50751) (h₁ : AuxNs5943 h_step_55341) (c₁ : IsClosed h_step_55341)
    (h₂ : AuxNs5943 h_step_38946) (c₂ : IsClosed h_step_38946) (h : ∀ y ∈ h_step_38946, proj h_step_55341 y ∈ h_step_50751) (u : X) :
    aux_sym_2804 (proj h_step_55341 u) ^ 2 + aux_sym_2804 (proj h_step_38946 u) ^ 2 ≤ aux_sym_2804 u ^ 2 + aux_sym_2804 (proj h_step_50751 u) ^ 2 := by
  have four := dist_le_lem_324 (h₁.aux_sym_571 c₁) u (proj h_step_38946 u)
  have aux_sym_3679 := pow_le_pow_left₀ dist_nonneg (dist_le_lem_261 (h₀.aux_sym_571 c₀) u (h _ (aux_sym_5184 (h₂.aux_sym_571 c₂) u))) 2
  rw [AuxNs811.dist_eq_of_nnreal_lem_12 (h₁.aux_sym_571 c₁) h₁.smul, AuxNs811.dist_eq_of_nnreal_lem_12 (h₂.aux_sym_571 c₂) h₂.smul] at four
  rw [AuxNs811.dist_eq_of_nnreal_lem_12 (h₀.aux_sym_571 c₀) h₀.smul] at aux_sym_3679
  linarith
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
def Eqv [Fintype Γ] (x : (aux_sym_1797 → Γ) → X) : Prop := ∀ (g : auxDef_4947) (E : aux_sym_1797 → Γ), AuxNs2909 E → g • x E = x (aux_decl_574 g E)
open Classical in
def auxDef_13770 (E₀ : aux_sym_1797 → Γ) (y : X) (E : aux_sym_1797 → Γ) : X := if h : ∃ g : auxDef_4947, aux_decl_574 g E₀ = E then h.choose • y else y

private theorem aux_sym_7477 (B : aux_sym_788) (y : X) : B.aux_sym_7508 y ↔ ∀ g : auxDef_4947, AuxNs811.auxDef_12988 B.aux_sym_353 B.aux_sym_5928 g → g • y = y := by
  constructor
  · intro h g hg
    obtain ⟨I', hI', hd⟩ := AuxNs811.iff_of_finset_lem_56.1 ((AuxNs811.aux_iff_lem_1382 B.g g).1 hg)
    simpa using AuxNs811.aux_eq_lem_13541 (h _ I' hI' hd)
  · intro h g I' hg hd
    refine AuxNs811.aux_eq_lem_13541 (h _ ((AuxNs811.aux_iff_lem_1382 B.g _).2 (AuxNs811.iff_of_finset_lem_56.2 ⟨I', ?_, hd⟩)))
    simpa [mul_assoc] using hg

theorem aux_sym_34.mono {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : auxDef_10189 Z Z') : aux_sym_34 Z' y :=
  fun g hg => h g (AuxNs811.aux_eq_lem_15845 aux_sym_5944 hg)
theorem aux_sym_34.smul {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (g : auxDef_4947) : aux_sym_34 (aux_decl_574 g Z) (g • y) :=
  fun k hk => AuxNs811.aux_eq_lem_13541 (h _ (by rw [AuxNs811.aux_eq_lem_8772, AuxNs811.aux_eq_lem_8772, hk, AuxNs811.aux_eq_lem_7773]))
theorem aux_sym_6945.aux_sym_35 {y : X} (h : aux_sym_6945 y) (Z : aux_sym_1797 → Γ) : aux_sym_34 Z y := fun g _ => h g
theorem aux_sym_34.aux_lem_32935 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : Loc Z) : AuxNs3134 y :=
  aux_sym_5944.imp fun _ hI => h.mono (AuxNs811.aux_lem_31701 hI)
theorem aux_sym_34.aux_sym_7447 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) {I : Finset aux_sym_247} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) :
    AuxNs6681 I y := fun g _ hg hd => h g (Renaming.eq_of_finset_lem_117 hg hd.symm aux_sym_5944)
theorem aux_sym_34.on {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) {B : aux_sym_788} (aux_sym_5944 : B.auxDef_12924 Z) : B.aux_sym_7508 y :=
  (aux_sym_7477 B y).2 fun g hg => h g (aux_iff_lem_827.2 fun ω => aux_sym_5944 (hg.1 ω))
theorem AuxNs6681.mono {I J : Finset aux_sym_247} {y : X} (h : AuxNs6681 I y) (aux_sym_5952 : I ⊆ J) : AuxNs6681 J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left aux_sym_5952)
theorem AuxNs6681.aux_sym_8974 {I I₁ I₂ : Finset aux_sym_247} {y : X} (h : AuxNs6681 (I ∪ I₁) y) {g : auxDef_4947} (hg : AuxNs4454 g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : AuxNs6681 (I ∪ I₂) (g • y) := fun k I' hk hI' => by
  obtain ⟨I'', hk', h₁, h₂⟩ := AuxNs811.exists_of_finset_lem_9 hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact AuxNs811.aux_eq_lem_13541 (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1, (h₁ hI'.2.symm).symm⟩))
theorem AuxNs6681.renaming {I : Finset aux_sym_247} {y : X} (h : AuxNs6681 I y) {g : auxDef_4947} (hg : Renaming g.1 I) :
    AuxNs6681 I (g • y) := fun k I' hk hd => by
  rw [← mul_smul, ← AuxNs811.eq_of_finset_lem_342 hg hk hd, mul_smul, h k I' hk hd]
theorem aux_sym_788.aux_sym_7508.aux_sym_6757 {B : aux_sym_788} {y : X} (h : B.aux_sym_7508 y) : auxDef_10762 y := by
  obtain ⟨J, aux_sym_5952⟩ := B.g.2
  have := (AuxNs6681.mono h (Finset.subset_union_left (s₂ := J))).renaming (aux_sym_5952.mono Finset.subset_union_right)
  exact ⟨_, smul_inv_smul B.g y ▸ this⟩
theorem aux_sym_34.aux_sym_6757 {Z : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 Z y) (aux_sym_5944 : Loc Z) : auxDef_10762 y := aux_sym_5944.imp fun _ hI => h.aux_sym_7447 hI
theorem aux_sym_788.aux_iff_lem_860 {B B' : aux_sym_788} (h : B.aux_sym_353 = B'.aux_sym_353) (h' : B.aux_sym_5928 = B'.aux_sym_5928) (y : X) : B.aux_sym_7508 y ↔ B'.aux_sym_7508 y := by
  rw [aux_sym_7477, aux_sym_7477, h, h']
theorem Eqv.aux_sym_35 [Fintype Γ] {x : (aux_sym_1797 → Γ) → X} (h : Eqv x) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) : aux_sym_34 E (x E) :=
  fun g hg => by rw [h g E hE, hg]
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (aux_sym_1797 → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : AuxNs234 f) :
    Eqv fun E : aux_sym_1797 → Γ => x (f ∘ E) := fun g E hE => h g (f ∘ E) (hE.comp hf)
theorem aux_eq_lem_8032 {E₀ : aux_sym_1797 → Γ} {y : X} (h : aux_sym_34 E₀ y) (g : auxDef_4947) : auxDef_13770 E₀ y (aux_decl_574 g E₀) = g • y := by
  have ex : ∃ k : auxDef_4947, aux_decl_574 k E₀ = aux_decl_574 g E₀ := ⟨g, rfl⟩
  have keep : aux_decl_574 (g⁻¹ * ex.choose) E₀ = E₀ := by rw [AuxNs811.aux_eq_lem_8772, ex.choose_spec, AuxNs811.aux_eq_lem_7773]
  rw [auxDef_13770, dite_eq_left ex, ← mul_inv_cancel_left g ex.choose, mul_smul, h _ keep]
theorem aux_eq_lem_10563 [Fintype Γ] {E₀ : aux_sym_1797 → Γ} {y : X} (h₀ : AuxNs2909 E₀) (h : aux_sym_34 E₀ y) :
    Eqv (auxDef_13770 E₀ y) ∧ auxDef_13770 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (aux_eq_lem_8032 h 1).trans (one_smul _ y)⟩
  obtain ⟨k, rfl⟩ := conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← AuxNs811.aux_eq_lem_8772, aux_eq_lem_8032 h, aux_eq_lem_8032 h, mul_smul]

variable [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
def aux_decl_921 (Z : aux_sym_1797 → Γ) (u : X) : X := proj {y | aux_sym_34 Z y} u
def aux_sym_10645 (u : X) : X := proj {y | aux_sym_6945 y} u
def finsetDef_238 (I : Finset aux_sym_247) (u : X) : X := proj {y | AuxNs6681 I y} u
def AuxNs3846 (x : X) : Prop := ∀ p : X, aux_sym_6945 p → aux_sym_6129 x p ≤ 0

variable [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]
theorem aux_sym_9332 (g : auxDef_4947) : g • (0 : X) = 0 := by
  rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : X), smul_comm, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
theorem aux_sym_5795 (g : auxDef_4947) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  eq_of_dist_nnreal_lem_2 (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
theorem aux_sym_5245 (g : auxDef_4947) (x y : X) : aux_sym_6129 (g • x) (g • y) = aux_sym_6129 x y :=
  aux_eq_lem_12199 (isometry_smul X g) (aux_sym_9332 g) x y
theorem eq_of_finset_lem_52 (g : auxDef_4947) {σ : Type} (s : Finset σ) (u : σ → X) : g • aux_sym_4518 s u = aux_sym_4518 s fun i => g • u i := by
  rw [aux_sym_4518, aux_sym_4518]
  induction s.toList with
  | nil => exact aux_sym_9332 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_5795, ih]
theorem aux_eq_lem_15768 (g : auxDef_4947) {𝒦 : Set X} (h : AuxNs2133 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  aux_eq_lem_3332 (isometry_smul X g) h u
theorem aux_eq_lem_13789 (S : Set auxDef_4947) : AuxNs5943 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => aux_sym_9332 g, fun c x hx g hg => by rw [smul_comm, hx g hg],
    fun x hx y hy g hg => by rw [aux_sym_5795, hx g hg, hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
theorem aux_lem_5172 (Z : aux_sym_1797 → Γ) : AuxNs5943 {y : X | aux_sym_34 Z y} ∧ IsClosed {y : X | aux_sym_34 Z y} := aux_eq_lem_13789 {g | aux_decl_574 g Z = Z}
theorem aux_lem_2902 : AuxNs5943 {y : X | aux_sym_6945 y} ∧ IsClosed {y : X | aux_sym_6945 y} := by
  simpa [aux_sym_6945] using aux_eq_lem_13789 (X := X) Set.univ
theorem of_finset_lem_31 (I : Finset aux_sym_247) : AuxNs5943 {y : X | AuxNs6681 I y} ∧ IsClosed {y : X | AuxNs6681 I y} := by
  have e : {y : X | AuxNs6681 I y} = {y | ∀ g ∈ {g : auxDef_4947 | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}, g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I', hg, hd⟩ => h g I' hg hd, fun h g I' hg hd => h g ⟨I', hg, hd⟩⟩
  exact e ▸ aux_eq_lem_13789 _
theorem aux_sym_6925 (B : aux_sym_788) : AuxNs5943 {y : X | B.aux_sym_7508 y} ∧ IsClosed {y : X | B.aux_sym_7508 y} := by
  simp only [aux_sym_7477]
  exact aux_eq_lem_13789 {g | AuxNs811.auxDef_12988 B.aux_sym_353 B.aux_sym_5928 g}
private theorem aux_lem_29839 (Z : aux_sym_1797 → Γ) : AuxNs2133 {y : X | aux_sym_34 Z y} := (aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2
private theorem of_finset_lem_168 (I : Finset aux_sym_247) : AuxNs2133 {y : X | AuxNs6681 I y} :=
  (of_finset_lem_31 I).1.aux_sym_571 (of_finset_lem_31 I).2
private theorem aux_lem_32242 (g : auxDef_4947) (x : X) : aux_sym_2804 (g • x) = aux_sym_2804 x := by rw [aux_sym_2804, aux_sym_2804, ← dist_smul g x 0, aux_sym_9332]
private theorem aux_eq_lem_12548 {g : auxDef_4947} {𝒦 : Set X} (h : AuxNs2133 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦)
    (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u) := by
  refine (aux_eq_lem_15768 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact hg x hx
  · exact ⟨_, hg' y hy, smul_inv_smul g y⟩
private theorem aux_eq_lem_2768 {g : auxDef_4947} {𝒦 : Set X} (h : AuxNs2133 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) :
    proj 𝒦 (g • u) = proj 𝒦 u := by
  rw [← aux_eq_lem_12548 h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy), hg _ (aux_sym_5184 h u)]
theorem aux_eq_lem_10587 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) (u : X) : g • aux_decl_921 Z u = aux_decl_921 (aux_decl_574 g Z) (g • u) := by
  refine (aux_eq_lem_15768 g (aux_lem_29839 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact aux_sym_34.smul hx g
  · exact ⟨g⁻¹ • y, AuxNs811.aux_eq_lem_7773 g Z ▸ aux_sym_34.smul hy g⁻¹, smul_inv_smul g y⟩
theorem aux_eq_lem_6955 (g : auxDef_4947) (u : X) : aux_sym_10645 (g • u) = aux_sym_10645 u ∧ g • aux_sym_10645 u = aux_sym_10645 u :=
  have cc := (aux_lem_2902 (X := X)).1.aux_sym_571 aux_lem_2902.2
  ⟨aux_eq_lem_2768 cc (fun _ hy => hy g) u, aux_sym_5184 cc u g⟩
theorem aux_eq_lem_9214 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : auxDef_10189 Z Z') (h' : auxDef_10189 Z' Z) (u : X) : aux_decl_921 Z u = aux_decl_921 Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => aux_sym_34.mono hy h, fun hy => aux_sym_34.mono hy h'⟩)
theorem aux_eq_lem_8332 (c : Γ) (u : X) : aux_decl_921 (fun _ => c) u = aux_sym_10645 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy => aux_sym_6945.aux_sym_35 hy _⟩)
theorem aux_iff_lem_2107 (x : X) : AuxNs3846 x ↔ aux_sym_10645 x = 0 := by
  obtain ⟨mem, self, le, -⟩ := dist_le_lem_121 (aux_lem_2902 (X := X)).1 aux_lem_2902.2 x
  refine ⟨fun h => ?_, fun h p hp => by simpa [show proj {y | aux_sym_6945 y} x = 0 from h] using le p hp⟩
  exact aux_iff_lem_479.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
theorem AuxNs3846.g {x : X} (h : AuxNs3846 x) (g : auxDef_4947) : AuxNs3846 (g • x) :=
  fun p hp => by rw [← hp g, aux_sym_5245]; exact h p hp
theorem AuxNs3846.smul {x : X} (h : AuxNs3846 x) (c : ℝ≥0) : AuxNs3846 (c • x) :=
  fun p hp => (aux_sym_1725 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
theorem aux_lem_21211 : IsClosed {x : X | AuxNs3846 x} := by
  simp only [AuxNs3846, Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (continuous_lem_125.comp (.prodMk_left p)) continuous_const

structure AuxNs6822 (I I₁ : Finset aux_sym_247) (σ : ℕ → auxDef_4947) (J : ℕ → Finset aux_sym_247) : Prop where
  fld_963 : Disjoint I I₁
  aux_sym_8974 : ∀ i, AuxNs4454 (σ i) I₁ (J i)
  aux_sym_2695 : ∀ i, Disjoint (J i) (I ∪ I₁)
  aux_sym_9193 : Pairwise fun i i' => Disjoint (J i) (J i')
theorem aux_lem_8330 {I I₁ : Finset aux_sym_247} (h : Disjoint I I₁) (I₀ : Finset aux_sym_247) :
    ∃ σ J, AuxNs6822 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, aux_sym_8974, aux_sym_2695, aux_sym_9193⟩ := AuxNs811.finset_exists_lem_5 I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at aux_sym_2695
  exact ⟨σ, J, ⟨h, aux_sym_8974, fun i => Finset.disjoint_union_right.2 ⟨(aux_sym_2695 i).2.1, (aux_sym_2695 i).1⟩, aux_sym_9193⟩,
    fun i => (aux_sym_2695 i).2.2⟩
private theorem eq_of_finset_lem_45 {g : auxDef_4947} {I : Finset aux_sym_247} (hg : Renaming g.1 I) (u : X) :
    g • finsetDef_238 I u = finsetDef_238 I (g • u) :=
  aux_eq_lem_12548 (of_finset_lem_168 I) (fun _ hy => AuxNs6681.renaming hy hg)
    (fun _ hy => AuxNs6681.renaming (g := g⁻¹) hy hg.aux_decl_130) u
private theorem eq_of_finset_lem_297 {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) :
    finsetDef_238 I (g • u) = finsetDef_238 I u := aux_eq_lem_2768 (of_finset_lem_168 I) (fun _ hy => hy g I' hg hd) u
private theorem eq_of_finset_lem_248 {I I₁ I₂ : Finset aux_sym_247} {u : X} (hu : AuxNs6681 (I ∪ I₁) u)
    (h : Disjoint I₁ (I ∪ I₂)) : finsetDef_238 (I ∪ I₂) u = finsetDef_238 I u := by
  have aux_sym_940 : AuxNs811.finsetDef_211 (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set : ∀ J, {y : X | AuxNs6681 (I ∪ J) y} = AuxNs811.finsetDef_312 X (fun _ I' => Disjoint I I') (J \ I) := fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁, h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off : Disjoint (I₂ \ I) (I ∪ I₁) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have := set ∅
  rw [Finset.union_empty, Finset.empty_sdiff] at this
  rw [finsetDef_238, finsetDef_238, set, this, AuxNs811.eq_of_finset_lem_201 aux_sym_9332 aux_sym_940 hu off]
private theorem AuxNs6822.aux_sym_6434 {I I₁ σ J} (h : AuxNs6822 I I₁ σ J) {u : X} (hu : AuxNs6681 (I ∪ I₁) u) :
    AuxNs811.AuxNs2807 (fun i => σ i • u) (finsetDef_238 I u) := fun N i => by
  have aux_sym_2695 := fun j => Finset.disjoint_union_right.1 (h.aux_sym_2695 j)
  have off : ∀ j, Disjoint I (I₁ ∪ J j) := fun j => Finset.disjoint_union_right.2 ⟨h.fld_963, (aux_sym_2695 j).1.symm⟩
  have aux_sym_1635 : ∀ j, AuxNs6681 (I ∪ J j) (σ j • u) := fun j => hu.aux_sym_8974 (h.aux_sym_8974 j) (off j)
  let aux_sym_5108 := ((Finset.range (N + 1)).erase i).biUnion J
  refine ⟨_, of_finset_lem_168 (I ∪ aux_sym_5108), (of_finset_lem_31 _).1.smul, fun j hj hji => (aux_sym_1635 j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji, hj]))), ?_⟩
  refine (eq_of_finset_lem_248 (aux_sym_1635 i) (Finset.disjoint_union_right.2 ⟨(aux_sym_2695 i).1, ?_⟩)).trans
    (eq_of_finset_lem_297 (h.aux_sym_8974 i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.aux_sym_9193 (Finset.ne_of_mem_erase hj).symm
private theorem dist_le_lem_129 {x : ℕ → X} {p : X} {r : ℝ} (h : AuxNs811.AuxNs2807 x p) (hr : ∀ i, aux_sym_2804 (x i) ≤ r) {N : ℕ}
    (hN : 0 < N) : dist (aux_sym_1581 x N) p ^ 2 ≤ r ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [aux_eq_lem_7673, Nat.cast_succ]
  exact h.aux_sym_181 hr n
theorem eq_of_finset_lem_78 {I I₁ : Finset aux_sym_247} (hd : Disjoint I I₁) {Z : aux_sym_1797 → Γ} {Z₁ : aux_sym_1797 → Δ}
    (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (h_step_36164 : DependsOn Z₁ (I₁ : Set aux_sym_247)) {u : X} (hu : aux_sym_34 (aux_sym_352 Z Z₁) u) :
    finsetDef_238 I u = aux_decl_921 Z u := by
  refine (aux_eq_lem_4651 (aux_lem_29839 Z) (of_finset_lem_168 I) (fun _ hy => aux_sym_34.aux_sym_7447 hy aux_sym_5944) fun g hg => ?_).symm
  obtain ⟨J, aux_sym_5952⟩ := g.2
  obtain ⟨σ, I₁', aux_sym_2695, hσ⟩ := finset_exists_lem_3 I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at aux_sym_2695
  have off : Disjoint I (I₁ ∪ I₁') := Finset.disjoint_union_right.2 ⟨hd, aux_sym_2695.2.1.symm⟩
  have aux_sym_864 : DependsOn (aux_decl_574 σ Z₁) (I₁' : Set aux_sym_247) := by
    simpa using hσ.finset_lem (Finset.disjoint_empty_left _) (Z := Z₁) (by simpa using h_step_36164)
  have fixed : g • σ • u = σ • u := hu.smul σ g (by
    rw [AuxNs811.aux_eq_lem_9694 σ Z, AuxNs811.aux_eq_lem_9694 g (aux_decl_574 σ Z), Renaming.eq_of_finset_lem_117 hσ.renaming.1 off.symm aux_sym_5944, hg,
      Renaming.eq_of_finset_lem_117 aux_sym_5952 aux_sym_2695.2.2.symm aux_sym_864])
  have aux_sym_1635 : AuxNs6681 (I ∪ I₁') (σ • u) := (hu.aux_sym_7447 (AuxNs811.aux_lem_1273 aux_sym_5944 h_step_36164)).aux_sym_8974 hσ off
  have e : finsetDef_238 I u = finsetDef_238 (I ∪ J) (σ • u) := by
    rw [eq_of_finset_lem_248 aux_sym_1635 (Finset.disjoint_union_right.2 aux_sym_2695.2), eq_of_finset_lem_297 hσ.renaming.1 off]
  change g • finsetDef_238 I u = finsetDef_238 I u
  rw [e, eq_of_finset_lem_45 (aux_sym_5952.mono Finset.subset_union_right), fixed]
theorem eq_of_finset_lem_108 {I₁ : Finset aux_sym_247} {u : X} (hu : AuxNs6681 I₁ u) : finsetDef_238 ∅ u = aux_sym_10645 u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
theorem aux_sym_1126 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ} (h : AuxNs6388 Z Z' E) (hE : auxDef_10189 E Z) {u : X}
    (hu : aux_sym_34 Z' u) : aux_decl_921 Z u = aux_decl_921 E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hd, keep, fn⟩ := h.aux_lem_28708 hE hI
  have h_step_43388 : aux_sym_34 (aux_sym_352 E (aux_sym_9859 I₁)) (g • u) := (hu.smul g).mono fn
  have h_step_41206 : aux_sym_34 (aux_sym_352 Z (aux_sym_9859 I₁)) (g • u) :=
    h_step_43388.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [aux_eq_lem_10587, aux_eq_lem_10587, keep, AuxNs811.aux_eq_lem_15845 hE keep, ← eq_of_finset_lem_78 hd hI (AuxNs811.of_finset_lem_354 I₁) h_step_41206,
    eq_of_finset_lem_78 hd (AuxNs811.aux_lem_20517 hE hI) (AuxNs811.of_finset_lem_354 I₁) h_step_43388]
theorem aux_eq_lem_13788 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') {u : X} (hu : aux_sym_34 Z' u) : aux_decl_921 Z u = aux_sym_10645 u :=
  (aux_sym_1126 (AuxNs811.aux_lem_947 h) (fun _ _ _ => rfl) hu).trans (aux_eq_lem_8332 () u)
theorem finset_eq_lem_124 {I I₀ : Finset aux_sym_247} (hd : Disjoint I I₀) {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) {u : X}
    (hu : AuxNs6681 I u) :
    proj {y : X | ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), aux_decl_574 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      aux_decl_921 Z u := by
  have aux_sym_940 : AuxNs811.finsetDef_211 (fun g _ => aux_decl_574 g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have keep := Renaming.eq_of_finset_lem_117 hσ hS.symm aux_sym_5944
    change aux_decl_574 σ⁻¹ (aux_decl_574 g (aux_decl_574 σ Z)) = Z
    rw [keep, show aux_decl_574 g Z = aux_decl_574 σ Z from hg.trans keep.symm, AuxNs811.aux_eq_lem_7773]
  refine (AuxNs811.eq_of_finset_lem_201 aux_sym_9332 aux_sym_940 hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
theorem of_finset_lem_159 {I : Finset aux_sym_247} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) (u : X) :
    AuxNs6681 I (aux_decl_921 Z u) := (dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 u).1.aux_sym_7447 aux_sym_5944
theorem dist_le_lem_334 {I I₁ σ J} (h : AuxNs6822 I I₁ σ J) {u : X} (hu : AuxNs6681 (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) :
    dist (aux_sym_1581 (fun i => σ i • u) N) (finsetDef_238 I u) ^ 2 ≤ aux_sym_2804 u ^ 2 / N :=
  dist_le_lem_129 (h.aux_sym_6434 hu) (fun i => (aux_lem_32242 (σ i) u).le) hN
structure AuxStruct139 (Z : aux_sym_1797 → Γ) (aux_sym_9454 : ℕ → aux_sym_1797 → Δ) (g : ℕ → auxDef_4947) : Prop where
  keep : ∀ i, aux_decl_574 (g i) Z = Z
  move : ∀ i, aux_decl_574 (g i) (aux_sym_9454 0) = aux_sym_9454 i
  ind : ∀ i, Indep (aux_sym_9454 i) (aux_sym_352 Z fun ω (l : Fin i) => aux_sym_9454 l ω)
theorem tendsto_nhds_le_lem_16 {Z : aux_sym_1797 → Γ} {aux_sym_9454 : ℕ → aux_sym_1797 → Δ} {g} (h : AuxStruct139 Z aux_sym_9454 g) {u : X} (hu : aux_sym_34 (aux_sym_352 Z (aux_sym_9454 0)) u) :
    (∀ N : ℕ, 0 < N → dist (aux_sym_1581 (fun i => g i • u) N) (aux_decl_921 Z u) ^ 2 ≤ aux_sym_2804 u ^ 2 / N) ∧
    Tendsto (aux_sym_2528 fun i => g i • u) atTop (𝓝 (aux_decl_921 Z u)) := by
  have aux_sym_6434 : AuxNs811.AuxNs2807 (fun i => g i • u) (aux_decl_921 Z u) := fun N i => by
    have fix : ∀ j, aux_sym_34 (aux_sym_352 Z (aux_sym_9454 j)) (g j • u) := fun j => by
      simpa only [AuxNs811.aux_eq_lem_9694, h.keep, h.move] using hu.smul (g j)
    have fn : auxDef_10189 Z (AuxNs811.auxDef_259 Z aux_sym_9454 i (N + 1)) := fun _ _ e => congrArg Prod.fst e
    refine ⟨_, aux_lem_29839 (AuxNs811.auxDef_259 Z aux_sym_9454 i (N + 1)), (aux_lem_5172 _).1.smul,
      fun j hj hji => (fix j).mono (AuxNs811.aux_lem_11246 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (aux_sym_1126 (AuxNs811.aux_lem_23699 (AuxNs811.aux_lem_3622 h.ind i (N + 1)) fn) fn (fix i)).trans ?_
    exact aux_eq_lem_2768 (aux_lem_29839 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => dist_le_lem_129 aux_sym_6434 (fun i => (aux_lem_32242 (g i) u).le) hN,
    aux_sym_6434.tendsto_nhds_lem_15 fun i => (aux_lem_32242 (g i) u).le⟩
theorem dist_card_le_of_subgroup_lem (S : Subgroup auxDef_4947) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (aux_sym_1581 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ aux_sym_2804 u ^ 2 / N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have : IsIsometricSMul S X := ⟨fun s => isometry_smul X s.1⟩
  have e : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2, fun h s hs => h ⟨s, hs⟩⟩
  have cone := aux_eq_lem_13789 (X := X) (S : Set auxDef_4947)
  have aux_sym_3679 := dist_le_lem_261 (cone.1.aux_sym_571 cone.2) u cone.1.zero
  simp only [aux_eq_lem_7673, e]
  refine (aux_sym_9358 (G := S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact aux_sym_3679
theorem dist_le_of_finset_lem {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset aux_sym_247) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I' → g • y = y} u) (aux_decl_921 Z u) ≤ ε := by
  have cc : ∀ I : Finset aux_sym_247, AuxNs2133 {y : X | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I → g • y = y} := fun I => by
    have cone := aux_eq_lem_13789 (X := X) {g | aux_decl_574 g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq, and_imp] using cone.1.aux_sym_571 cone.2
  have e : ⋂ I : Finset aux_sym_247, {y : X | ∀ g : auxDef_4947, aux_decl_574 g Z = Z → Renaming g.1 I → g • y = y} = {y | aux_sym_34 Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI, fun h _ g hg _ => h g hg⟩
  have lim := tendsto_nhds_lem_21 cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (aux_lem_29839 Z).ne) u
  rw [e] at lim
  obtain ⟨I, hI⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀, Finset.subset_union_right, fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G

end aux_sym_4249.aux_sym_1256
