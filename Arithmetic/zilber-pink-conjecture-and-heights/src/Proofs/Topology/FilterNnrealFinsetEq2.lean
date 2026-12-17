module
public import Proofs.Topology.ZmodPrimeCoprime
public import Proofs.Topology.EventuallyFilterDistEq2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028

variable {X : aux_sym_2678} {R : AuxNs6363} {δ : ℝ} {a b c : ℕ → ℕ}

section aux_sym_9184
variable {τ : Fin 7 → ℝ≥0} (W : aux_sym_4504 X R τ) (s : AuxStruct286)
private theorem aux_sym_4504.eval_eq_lem_9 (x : AuxNs4792 (aux_sym_3628 auxDef_283)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [aux_sym_4504.ev, aux_sym_7815.aux_eq_lem_15492]
private theorem aux_sym_4504.aux_eq_lem_2639 (x y : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [aux_sym_4504.ev, aux_sym_7815.aux_eq_lem_12328, aux_sym_7815.eval_eq_lem_45]

private theorem aux_sym_4504.aux_eq_lem_1156 (x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : auxDef_283))) := by
  simp [aux_sym_4504.ev, up, aux_sym_7815.eval_eq_lem_132, aux_sym_7815.eval_eq_lem_5, aux_sym_7815.aux_eq_lem_15492]; rfl
private theorem aux_sym_4504.aux_eq_lem_10269 (x y : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [aux_sym_4504.aux_eq_lem_1156, aux_sym_7815.eval_eq_lem_21]
private theorem aux_sym_4504.aux_eq_lem_5823 (x y : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [aux_sym_4504.aux_eq_lem_1156, aux_sym_7815.eval_eq_lem_45]
private theorem eq_of_nnreal_lem_299 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up auxDef_283 (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem aux_eq_lem_16396 (γ : ℝ) : up auxDef_283 (aux_sym_584.o γ) = .atom (.t 0 {6} γ) := by
  show aux_sym_7815.atom (AuxNs4792.t (fun l => ((0 : aux_sym_3628 ℤ) l : auxDef_283)) {6} γ) = _
  congr

private theorem aux_sym_4504.le_of_list_lem_11 (x₀ : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))) (l : List (aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.listDef_3 x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.listDef_3 x₀ l)) := by
  simp only [aux_sym_4504.aux_eq_lem_1156]; exact (aux_sym_7815.eval_iff_of_list_lem_2 _).1 le_rfl

private theorem aux_sym_4504.eval_le_of_nnreal_lem_2 (t : aux_sym_788 R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [AuxStruct286.M]
  refine W.corner t _ fun β => (((aux_sym_7815.eval_iff_of_list_lem W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_7815.eval_eq_lem_46]; exact inf_le_right

private def AuxNs177 {n : ℕ} (x : AuxNs470 (aux_sym_3628 auxDef_283) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.AuxNs11
private theorem aux_iff_lem_170 {α : Type} (q : α → Prop) (x y : aux_sym_7815 α) : (x ⊓ y).AuxNs366 q ↔ x.AuxNs366 q ∧ y.AuxNs366 q := Iff.rfl
private theorem aux_sym_2242 {n : ℕ} (β : aux_sym_788 n) (α : ℝ) : AuxNs177 (AuxStruct286.aux_sym_10069 n β α : AuxNs470 (aux_sym_3628 auxDef_283) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [AuxStruct286.aux_sym_10069] using congrFun h β⟩
private theorem aux_lem_17258 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : aux_sym_788 n, β.aux_sym_73 = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem of_nnreal_lem_297 {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    AuxNs177 (s.aux_sym_23 n ω γ : AuxNs470 (aux_sym_3628 auxDef_283) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := aux_lem_17258 hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [AuxStruct286.aux_sym_23] using congrFun h β)⟩
private theorem aux_lem_27610 (n : ℕ) : (s.M n : aux_sym_7815 (AuxNs470 (aux_sym_3628 auxDef_283) n)).AuxNs366 AuxNs177 := by
  simp only [AuxStruct286.M, aux_sym_7815.iff_of_list_lem_6, aux_sym_7815.aux_iff_lem_1905, List.mem_map, Finset.mem_toList]
  refine ⟨aux_sym_2242 _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨aux_sym_2242 _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem aux_lem_27318 {n : ℕ} (hn : 0 < n) : (s.AuxStruct4 n : aux_sym_7815 (AuxNs470 (aux_sym_3628 auxDef_283) n)).AuxNs366 AuxNs177 := by
  refine (aux_iff_lem_170 _ _ _).2 ⟨aux_lem_27610 s n, ?_⟩
  simp only [aux_sym_7815.aux_lem_4021, aux_sym_7815.aux_iff_lem_1905, List.mem_map, Finset.mem_toList]
  exact ⟨of_nnreal_lem_297 s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact aux_sym_2242 _ _⟩

private theorem aux_sym_4504.eval_mem_lem_5 {z} (hz : aux_sym_7570 R τ z) {x : aux_sym_7815 (AuxNs470 (aux_sym_3628 auxDef_283) R.n)} (hx : x.AuxNs366 AuxNs177) :
    x.eval W.val ∈ W.Tight z := by
  refine aux_sym_7815.AuxNs366.aux_lem_80 W.val (W.fld_2105 z hz) (W.fld_1161 z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.aux_sym_1162 ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem aux_sym_4504.mem_of_finset_lem_18 (hn : 0 < R.n) {z} (hz : aux_sym_7570 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.aux_sym_3679 R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := aux_lem_17258 hn l
  exact W.aux_sym_1162 (s.aux_sym_3679 R.n z T θ) hz (.inl fun h => by simpa [AuxStruct286.aux_sym_3679, hβ, hl] using congrFun h β)
private theorem aux_lem_14784 (hτ : ∀ l, 0 < τ l) : aux_sym_7570 R τ 0 := by
  convert of_nnreal_lem_374 R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g)
include hu hg

private theorem aux_sym_4504.aux_le_lem_6890 {S S' : W.𝔏} (h : S ≤ S') : W.aux_sym_9982 u g S S' ≤ 0 :=
  (W.aux_sym_1447 u g S S' hu hg).trans (by rw [AuxStruct315.aux_sym_7315 h, mul_zero])

end aux_sym_9184

section
variable {τ : Fin 7 → ℝ≥0} (W : aux_sym_4504 X R τ) (s : AuxStruct286) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem aux_sym_4504.mem_of_finset_lem_48 {z} (hz : aux_sym_7570 R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.eval_eq_lem_9]; simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46]
  exact W.fld_2105 z hz _ (W.fld_1161 z hz _ (W.eval_mem_lem_5 hz (aux_lem_27610 s _)) _ (W.mem_of_finset_lem_18 s hn hz hT θ)) _
    (W.eval_mem_lem_5 hz (aux_lem_27318 s hn))

set_option linter.unusedSectionVars false in
theorem aux_sym_4504.aux_lem_10805 {z} (hz : aux_sym_7570 R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.eval_eq_lem_9]; simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46]
  exact W.fld_2105 z hz _ (W.fld_1161 z hz _ (W.eval_mem_lem_5 hz (aux_lem_27610 s _)) _
    (W.eval_mem_lem_5 (x := .atom _) hz (of_nnreal_lem_297 s hn hω γ))) _ (W.eval_mem_lem_5 hz (aux_lem_27318 s hn))

theorem aux_sym_4504.aux_mem_lem_1829 {x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 ℤ))} (hx : x.AuxNs366 AuxNs4792.AuxNs149) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : aux_sym_7570 R τ 0 := aux_lem_14784 hτ
  rw [W.aux_eq_lem_1156]
  refine aux_sym_7815.AuxNs366.aux_lem_80 _ (W.fld_2105 0 h0) (W.fld_1161 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.mem_of_finset_lem_48 s hτ hn (of_nnreal_lem_374 R hτ y) h.1 θ
    rwa [W.aux_sym_10708] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.aux_lem_10805 s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem aux_sym_4504.aux_le_lem_3314 {u g z} (θ : ℝ) (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : aux_sym_7570 R τ z) (e : z 6 = aux_sym_2745 u) :
    W.aux_sym_9982 u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (aux_sym_584.o (g + θ)))) ≤ 0 := by
  have h0 : aux_sym_7570 R τ 0 := aux_lem_14784 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.aux_sym_2120.le
  have aux_sym_8197 : (s.aux_sym_3679 R.n (0 : aux_sym_3628 auxDef_283) {6} (g + θ)) =
      ⟨0, (s.aux_sym_3679 R.n z {6} θ).s, 0, (s.aux_sym_3679 R.n z {6} θ).β - g * s.N⟩ := by
    simp only [AuxStruct286.aux_sym_3679, AuxNs470.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.aux_sym_3679 R.n z {6} θ).s (s.aux_sym_3679 R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [AuxStruct286.aux_sym_3679])
  rw [← aux_sym_8197] at hcon
  rw [aux_eq_lem_16396, W.eval_eq_lem_9, W.eval_eq_lem_9]; simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46]
  set M := (s.M R.n).eval W.val
  set O := (s.AuxStruct4 R.n).eval W.val
  set A := W.val (s.aux_sym_3679 R.n z {6} θ)
  set B := W.val (s.aux_sym_3679 R.n (0 : aux_sym_3628 auxDef_283) {6} (g + θ))
  have aux_sym_4872 : ∀ z, aux_sym_7570 R τ z → M ∈ W.Tight z := fun z hz => W.eval_mem_lem_5 hz (aux_lem_27610 s _)
  have aux_sym_6470 : A ∈ W.Tight z := W.mem_of_finset_lem_18 s hn hz (Finset.singleton_nonempty 6) θ
  have aux_sym_1948 : B ∈ W.Tight 0 := W.mem_of_finset_lem_18 s hn h0 (Finset.singleton_nonempty 6) _
  have aux_sym_5336 := W.aux_sym_3769 u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.fld_1161 z hz _ (aux_sym_4872 z hz) _ aux_sym_6470) _ (W.eval_mem_lem_5 hz (aux_lem_27318 s hn))
  have aux_sym_5555 := aux_sym_4504.aux_le_lem_6890 hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have aux_sym_3657 := W.aux_sym_7907 u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have aux_sym_9236 := aux_sym_4504.aux_le_lem_6890 hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have aux_sym_4183 := W.aux_sym_1935 u _ 0 (M ⊓ A) hu hg' h0 _ (aux_sym_4872 0 h0) _ aux_sym_1948
  have aux_sym_7150 := aux_sym_4504.aux_le_lem_6890 hu hg' (inf_le_left : M ⊓ A ≤ M)
  have aux_sym_9378 := W.aux_sym_7907 u _ (M ⊓ A) A B hu hg'
  have aux_sym_7587 := aux_sym_4504.aux_le_lem_6890 hu hg' (inf_le_right : M ⊓ A ≤ A)
  have h_step_30065 : W.aux_sym_9982 u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem aux_sym_4504.eval_le_lem_28 (x : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.AuxStruct4 R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.eval_eq_lem_9]
    cases a <;> simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.aux_eq_lem_2639 s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [aux_sym_4504.ev, aux_sym_7815.aux_eq_lem_3629, aux_sym_7815.eval_eq_lem_21]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem aux_sym_4504.aux_sym_195 {u g z} (θ : ℝ) (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : aux_sym_7570 R τ z) (e : z 6 = aux_sym_2745 u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (aux_sym_569 : S' ∈ W.Tight z) (aux_sym_826 : H ∈ W.Tight z) (aux_sym_8983 : P ∈ W.Tight 0) (h₁ : AuxStruct315.rel S (S' ⊔ H) ≤ r)
    (h₂ : AuxStruct315.rel S' P ≤ ρ) (h₃ : AuxStruct315.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (aux_sym_7685 : H ≤ K)
    (aux_sym_7290 : P ⊓ W.ev s (up _ (aux_sym_584.o (g + θ))) ≤ K) :
    W.aux_sym_9982 u (g * s.N) S K ≤ (aux_sym_360.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : aux_sym_7570 R τ 0 := aux_lem_14784 hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.aux_sym_2120.le
  have aux_sym_6653 : 0 ≤ (aux_sym_360.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (aux_sym_584.o (g + θ)))
  have h_step_15089 : O ∈ W.Tight 0 := by
    simp only [O, aux_eq_lem_16396]; exact W.mem_of_finset_lem_48 s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, AuxStruct315.rel X Y ≤ t → W.aux_sym_9982 u (g * s.N) X Y ≤ (aux_sym_360.fin u).depth R * (g * s.N) * t :=
    fun h => (W.aux_sym_1447 u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h aux_sym_6653)
  have aux_sym_5336 := W.aux_sym_7907 u _ S (S' ⊔ H) K hu hg'
  have aux_sym_5555 := W.aux_sym_3769 u _ z K hu hg' hz _ aux_sym_569 _ aux_sym_826
  have aux_sym_3657 := aux_sym_4504.aux_le_lem_6890 hu hg' aux_sym_7685
  have aux_sym_9236 := W.aux_sym_7907 u _ S' (P ⊓ O) K hu hg'
  have aux_sym_4183 := aux_sym_4504.aux_le_lem_6890 hu hg' aux_sym_7290
  have aux_sym_7150 := W.aux_sym_1935 u _ 0 S' hu hg' h0 _ aux_sym_8983 _ h_step_15089
  have aux_sym_9378 := W.aux_sym_7907 u _ S' T O hu hg'
  have aux_sym_7587 := W.aux_le_lem_3314 s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem aux_sym_4504.aux_lem_14 {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283))} (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f)
    (aux_sym_9193 : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) (hz : aux_sym_7570 R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (aux_sym_3848 : ω ≠ 0) (h_step_18614 : 0 ≤ γ) (hγ : γ < ∑ f, (aux_sym_360.fin (u f)).depth R * g f)
    (aux_sym_4382 : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (aux_sym_7738 : ∀ f, W.aux_sym_9982 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (aux_sym_360.fin (u f)).depth R * (g f * s.N) * ρ) :
    AuxStruct315.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (aux_sym_360.fin (u f)).depth R * g f) / (∑ f, (aux_sym_360.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (aux_sym_360.fin (u f)).depth R * g f
  have hN := s.aux_sym_2120
  have h_step_26491 : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.aux_sym_73, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.eval_eq_lem_9]; simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.eval_le_lem_28 s x) (W.eval_le_lem_28 s y)))
  have key := W.aux_sym_8576 u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) aux_sym_9193 hz hω aux_sym_3848 (mul_nonneg h_step_18614 hN.le) aux_sym_4382 ty
    ((W.eval_le_lem_28 s x).trans (W.eval_le_of_nnreal_lem_2 s _)) h_step_26491
  have hsum : ∑ f, (aux_sym_360.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have aux_sym_10764 : ∑ f, W.aux_sym_9982 (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (aux_sym_360.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => aux_sym_7738 f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans aux_sym_10764
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section aux_sym_8238
variable {k : aux_sym_584} (hk : k.AuxNs2103)
include hk
omit hk in
private theorem aux_sym_4285 : aux_sym_62.Nonempty := ⟨0, by simp [aux_sym_62]⟩
omit hk in
private theorem aux_sym_7493 {z : aux_sym_3628 ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (aux_sym_7815.atom (AuxNs4792.t z T θ)).AuxNs366 AuxNs4792.AuxNs149 := ⟨hT, h⟩
private theorem aux_lem_11166 : (k.h (V := aux_sym_3628 ℤ)).AuxNs366 AuxNs4792.AuxNs149 :=
  ⟨fun l => by fin_cases l <;> simp [aux_sym_584.aux_sym_7367], ⟨4, by norm_num [aux_sym_584.aux_sym_7367]⟩, hk.θ.le⟩
private theorem aux_lem_26559 (v : Fin 3) (e : ℕ) : (k.a v e).AuxNs366 AuxNs4792.AuxNs149 := by
  simp only [aux_sym_584.a, aux_sym_7815.aux_lem_4021, List.mem_map]
  refine ⟨aux_sym_7493 aux_sym_4285 (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact aux_sym_7493 aux_sym_4285 (by linarith [hk.θ])
private theorem aux_lem_10174 (v : Fin 3) : (k.d v).AuxNs366 AuxNs4792.AuxNs149 := by
  simp only [aux_sym_584.d, aux_sym_7815.aux_lem_4021, List.mem_map]
  refine ⟨aux_sym_7493 Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact aux_sym_7493 Finset.univ_nonempty (by linarith [hk.θ])
private theorem aux_lem_2505 : k.k₁.AuxNs366 AuxNs4792.AuxNs149 := by
  simp only [aux_sym_584.k₁, aux_sym_7815.aux_lem_4021, List.mem_map, Finset.mem_toList]
  refine ⟨⟨aux_lem_11166 hk, fun l => by fin_cases l <;> simp [aux_sym_584.w₁, hk.aux_sym_2856.2, hk.aux_sym_7745.2], ⟨1, by simpa [aux_sym_584.w₁] using hk.aux_sym_7745.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨aux_lem_26559 hk _ _, aux_sym_7493 (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem aux_lem_15902 : k.k₂.AuxNs366 AuxNs4792.AuxNs149 := by
  simp only [aux_sym_584.k₂, aux_sym_7815.aux_lem_4021, List.mem_map]
  refine ⟨⟨aux_lem_11166 hk, fun l => by fin_cases l <;> simp [aux_sym_584.w₂, hk.aux_sym_2856.2, hk.aux_sym_7745.2], ⟨1, by simpa [aux_sym_584.w₂] using hk.aux_sym_7745.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨aux_lem_2505 hk, aux_lem_10174 hk v⟩, aux_sym_7493 (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem aux_sym_3445 (l : Fin 7) : 0 < k.τ l := by
  have := hk.aux_sym_2856.1; have := hk.aux_sym_7745.1
  fin_cases l <;> simp [aux_sym_584.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem aux_eq_lem_9477 : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [aux_sym_584.τ]
omit hk in
private theorem aux_ne_zero_lem_49 : aux_sym_584.aux_sym_7367 ≠ 0 := fun h => by simpa [aux_sym_584.aux_sym_7367] using congrFun h 4
private theorem aux_ne_zero_lem_839 : k.w₁ ≠ 0 := fun h => by
  have := hk.aux_sym_7745.1; have h1 := congrFun h 1; simp [aux_sym_584.w₁] at h1; simp [h1] at this
private theorem aux_ne_zero_lem_956 : k.w₂ ≠ 0 := fun h => by
  have := hk.aux_sym_7745.1; have h1 := congrFun h 1; simp [aux_sym_584.w₂] at h1; simp [h1] at this

end aux_sym_8238

section AuxNs3655
variable {τ : Fin 7 → ℝ≥0} (W : aux_sym_4504 X R τ) (s : AuxStruct286) (k : aux_sym_584)

private theorem aux_sym_4504.aux_le_lem_7871 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (aux_sym_584.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.le_of_list_lem_11 s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ aux_sym_584.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [aux_sym_4504.aux_eq_lem_5823] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [aux_sym_4504.aux_eq_lem_10269] at this

private theorem aux_sym_4504.aux_le_lem_1263 : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (aux_sym_584.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.le_of_list_lem_11 s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ aux_sym_584.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [aux_sym_4504.aux_eq_lem_5823] at h1; exact h1, fun v aux_sym_6589 => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, aux_sym_6589, rfl⟩)
  rwa [aux_sym_4504.aux_eq_lem_10269] at this

end AuxNs3655

private theorem AuxNs1455.aux_sym_9453 (h : aux_sym_9380 R δ a b c) {r₀ : ℕ} (F : AuxNs1455 R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : aux_sym_9380 R δ a b c) {k : aux_sym_584} (hk : k.AuxNs2103) (ha : (aux_sym_360.fin a).depth R < k.aux_sym_2856) (F : AuxNs1455 R k.r₀ a b c)
  (hn : 0 < R.n) (W : aux_sym_4504 X R k.τ)
include h hk ha hn

theorem aux_lem_25019 (hγ : k.γ₁ < ∑ f, (aux_sym_360.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : AuxStruct286) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.aux_sym_1882 F, AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    AuxStruct315.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := aux_sym_3445 hk
  obtain ⟨h₁, -, hf, -⟩ := aux_lem_2862 h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (aux_sym_360.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have aux_sym_7738 : ∀ f, W.aux_sym_9982 (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (aux_sym_360.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.listDef_13 F f, AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [aux_sym_584.aux_sym_1882, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have h_step_32633 := (h.aux_sym_5834 (AuxNs1455.aux_sym_9453 h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [aux_sym_584.types, (F.he f).1, (F.he f).2, hg]
      refine W.aux_sym_195 s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [aux_eq_lem_9477]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (aux_sym_8275 a b (F.u f) (F.u' f)) aux_sym_62 (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.mem_of_finset_lem_48 s hτ hn (hf f) aux_sym_4285 _) (W.aux_lem_10805 s hτ hn (hf f) aux_ne_zero_lem_49 _)
        (W.aux_mem_lem_1829 s hτ hn (aux_lem_26559 hk _ _)) ?_
        (hp (.atom (.t (aux_sym_8275 a b (F.u f) (F.u' f)) aux_sym_62 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [aux_sym_584.listDef_13]))
        (hp (.atom (.t (aux_sym_8275 a b (F.u f) (F.u' f)) aux_sym_62 (3 * k.θ + k.θ)),
          .atom (.t (aux_sym_8275 a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [aux_sym_584.listDef_13]))
        (le_sup_left.trans (W.aux_le_lem_7871 s k).1) ?_
      · simpa only [aux_sym_4504.aux_eq_lem_2639] using
          hp (k.S₁ a b, .atom (.t (aux_sym_8275 a b (F.u f) (F.u' f)) aux_sym_62 (3 * k.θ + k.θ)) ⊔ k.h) (by simp [aux_sym_584.listDef_13])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.aux_le_lem_7871 s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.aux_sym_1447 (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [aux_sym_584.w₁, aux_sym_584.τ, z₁]
  have := W.aux_lem_14 s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.aux_sym_9193 h₁ hω (aux_ne_zero_lem_839 hk) hk.γ₁
    hD (W.mem_of_finset_lem_48 s hτ hn h₁ aux_sym_4285 _) (W.aux_mem_lem_1829 s hτ hn (aux_lem_2505 hk))
    (le_sup_right.trans (W.aux_le_lem_7871 s k).1) aux_sym_7738
  calc _ ≤ _ := this
    _ = _ := by ring

theorem aux_le_lem_1078 {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : AuxStruct286) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.aux_sym_1882 F, AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    AuxStruct315.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    AuxStruct315.rel (W.ev s (k.aux_decl_348 a b).1) (W.ev s (k.aux_decl_348 a b).2) ≤ C' * r := by
  have hτ := aux_sym_3445 hk
  obtain ⟨-, h₂, -, aux_sym_6589⟩ := aux_lem_2862 h hk ha F
  obtain ⟨h_step_8666, aux_sym_7252, aux_sym_3338, aux_sym_7769, h_step_4094⟩ := h.aux_sym_7738
  have h_step_49616 := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := h_step_49616.1.trans h_step_49616.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq aux_sym_3753 => ?_⟩
  have aux_sym_6403 : ∀ v ∈ [(1 : Fin 3), 2], (aux_sym_360.fin (![a, b, c] v)).AuxNs149 R → (aux_sym_360.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.aux_sym_9982 (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (aux_sym_360.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.finsetListDef_4 a b c v, AuxStruct315.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [aux_sym_584.aux_sym_1882, hq'])
    set aux_sym_3795 : aux_sym_7815 (AuxNs4792 (aux_sym_3628 auxDef_283)) := .atom (.t (aux_sym_529 a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s aux_sym_3795
    have hK₁ : AuxStruct315.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have aux_sym_1492 : AuxStruct315.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (aux_sym_3795, .atom (.t (z₁ a b) aux_sym_62 (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [aux_sym_3795, aux_sym_584.finsetListDef_4])
        rwa [aux_sym_4504.aux_eq_lem_2639, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : AuxStruct315.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        AuxStruct315.aux_sym_7315 (le_sup_left.trans (W.aux_le_lem_7871 s k).1)
      linarith [AuxStruct315.aux_le_lem_7259 T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        AuxStruct315.aux_le_lem_717 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.aux_sym_195 s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [aux_eq_lem_9477, hd]; norm_num) hg₂ (aux_sym_6589 v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.mem_of_finset_lem_48 s hτ hn (aux_sym_6589 v) Finset.univ_nonempty _) (W.aux_lem_10805 s hτ hn (aux_sym_6589 v) aux_ne_zero_lem_49 _)
      (W.aux_mem_lem_1829 s hτ hn ⟨aux_lem_2505 hk, aux_lem_10174 hk v⟩) ?_ ?_
      (hp (aux_sym_3795, .atom (.t (aux_sym_529 a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [aux_sym_3795, aux_sym_584.finsetListDef_4]))
      (le_sup_left.trans (W.aux_le_lem_1263 s k).1) ?_
    · simpa only [aux_sym_4504.aux_eq_lem_2639] using hp (k.S₂ a b, aux_sym_3795 ⊔ k.h) (by simp [aux_sym_3795, aux_sym_584.finsetListDef_4])
    · rw [aux_sym_4504.aux_eq_lem_10269]
      linarith [AuxStruct315.aux_le_lem_4895 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (aux_sym_3795, up _ (k.d v)) (by simp [aux_sym_3795, aux_sym_584.finsetListDef_4])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.aux_le_lem_1263 s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (aux_sym_360.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, aux_sym_3338, aux_sym_7769]; ring
  have aux_sym_9193 : Pairwise fun f f' : Fin 2 => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f')) := by
    have h_step_53917 : (aux_sym_360.fin c).AuxNs5081 R (.fin b) := by simp only [aux_sym_360.AuxNs5081] at h_step_4094 ⊢; exact h_step_4094.mono fun i h => h.symm
    intro f f' aux_sym_8036; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [aux_sym_584.w₂, aux_sym_584.τ, z₂]
  have aux_sym_7738 : ∀ f, W.aux_sym_9982 (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (aux_sym_360.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact aux_sym_6403 1 (by simp) h_step_8666 aux_sym_3338
    · exact aux_sym_6403 2 (by simp) aux_sym_7252 aux_sym_7769
  have := W.aux_lem_14 s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) aux_sym_9193 h₂ hω
    (aux_ne_zero_lem_956 hk) h_step_49616.1 (by rw [hD]; exact h_step_49616.2) (W.mem_of_finset_lem_48 s hτ hn h₂ Finset.univ_nonempty _)
    (W.aux_mem_lem_1829 s hτ hn (aux_lem_15902 hk)) (le_sup_right.trans (W.aux_le_lem_1263 s k).1) aux_sym_7738
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end aux_sym_4249.AuxNs4096
