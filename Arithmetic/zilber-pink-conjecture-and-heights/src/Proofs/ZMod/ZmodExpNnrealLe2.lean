module
public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureExpNnreal6
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasurableMeasureIntegrable151
public import Proofs.Finset.NnrealFinsetCard19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.aux_sym_8696
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem exp_le_lem_246 (g : aux_sym_6503) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.fld_2681.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.fld_2271.le

theorem aux_lem_24096 (g : aux_sym_6503) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exp_le_lem_246 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exp_le_lem_246 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem aux_lem_13088 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k : ℕ) {i : ℕ}
    (h_step_47289 : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (m : ℕ) :
    nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal := by
  unfold nnrealFinsetIndicatorDef_10
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ aux_sym_8036
    have hn : μ ∉ g.aux_sym_2084 i' := fun h' => Set.disjoint_left.1 (aux_lem_24096 g aux_sym_8036) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 h_step_47289) h

theorem aux_eq_zero_lem_332 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) (m : ℕ) : nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ = 0 := by
  unfold nnrealFinsetIndicatorDef_10
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem aux_le_lem_250 (g : aux_sym_6503) (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ aux_decl_854 g S hi s P i := by
  unfold aux_decl_854
  split_ifs
  · exact le_min (mul_nonneg g.fld_2271.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem aux_le_lem_2942 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) {aux_sym_998 : ℝ} (hs : 0 ≤ s)
    (h_step_5902 : 0 < aux_sym_998) (m : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 1 m μ ≤ nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 0 m μ ∧
      nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 0 (m + 1) μ ≤ nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, h_step_47289, h_step_27829⟩ := hμ
    rw [aux_lem_13088 g S hi s P aux_sym_998 1 h_step_47289 h_step_27829 m, aux_lem_13088 g S hi s P aux_sym_998 0 h_step_47289 h_step_27829 m,
      aux_lem_13088 g S hi s P aux_sym_998 0 h_step_47289 h_step_27829 (m + 1)]
    have hq : 0 ≤ aux_decl_854 g S hi s P i / aux_sym_998 := div_nonneg (aux_le_lem_250 g S hi P i hs) h_step_5902.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [aux_eq_zero_lem_332 g S hi s P aux_sym_998 _ hμ, le_refl, and_self]

theorem eq_of_finset_lem_199 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [c.aux_eq_zero_lem_633]
  | cons x l ih => simp [c.aux_eq_lem_1073, ih]

theorem eq_zero_of_finset_lem_55 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : aux_sym_4518 s u = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem finset_of_zmod_nnreal_lem_2 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, AuxNs5949 n (a k)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω k => E k ω) :
    (aux_sym_4518 Finset.univ fun t => w.aux_decl_194 P n (a (e t)) (E (e t))) =
      aux_sym_4518 Finset.univ fun k => w.aux_decl_194 P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.aux_decl_194 P n (a k) (E k) = (w.core P).aux_decl_62 (zmodPrimeNnrealDef_6 (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [AuxNs1686.aux_decl_194, hP]
    simp only [hc]
    rw [← eq_of_finset_lem_199, ← eq_of_finset_lem_199]
    congr 1
    obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := (w.sys P hP).eq_zero_of_zmod_lem_25 hE
    have hu : ∀ k, zmodPrimeNnrealDef_6 (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.aux_sym_6999 _ (ha k))
    rw [← Finset.map_univ_equiv e, aux_sym_4366.eq_of_finset_lem_98 h_step_50765 e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.aux_decl_194 P n (a k) (E k) = 0 := by
      intro k
      simp [AuxNs1686.aux_decl_194, hP]
    rw [eq_zero_of_finset_lem_55 _ (fun t => hc (e t)), eq_zero_of_finset_lem_55 _ hc]

theorem of_nnreal_lem_387 (w : AuxNs1686) (sc : AuxStruct286) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, AuxNs5949 sc.n (a k))
    {V : σ → aux_sym_1797 → ℤ} {x : w.A.M.F} (h : w.AuxNs6522 sc a V x) :
    w.AuxNs6522 sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, AuxNs26.AuxNs6603.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E h_step_50981 h_step_36968
  have h_step_42058 : AuxNs2909 fun ω k => E (e.symm k) ω := AuxNs2909.aux_sym_89 h_step_50981 e.symm.injective
  have hp' : ∀ k, aux_sym_297 (fun ω => E (e.symm k) ω ≠ aux_sym_4713 _ (V k) ω) ≤ sc.τ := by
    intro k
    have := h_step_36968 (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) h_step_42058 hp'
  have hb := finset_of_zmod_nnreal_lem_2 w P sc.n e ha h_step_42058
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem aux_le_lem_6599 {aux_sym_2186 aux_sym_1177 : ℕ} [NeZero aux_sym_2186] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod aux_sym_2186} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (h : AuxNs2909 (aux_sym_352 X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * aux_sym_1177 ≤ τ * aux_sym_2186) :
    aux_sym_297 (fun ω => aux_sym_1850 (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186)) ω ≠ aux_sym_1850 X ω + (-(P : ℤ)) * aux_sym_1850 Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := aux_sym_3104.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * aux_sym_1850 Y ω) :=
    hXY.mono (aux_sym_1069.aux_lem_22342 X) (aux_sym_1069.aux_lem_24822 Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * aux_sym_1850 Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * aux_sym_1177 := by
    intro ω
    have aux_sym_6589 : ((Y ω).val : ℝ) < aux_sym_1177 := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [aux_sym_1850]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left aux_sym_6589.le (Nat.cast_nonneg _)
  have hw := aux_sym_4249.aux_sym_1256.aux_le_lem_4354 hX hi hm
  have h_step_45126 : aux_sym_76 X (fun ω => -(P : ℤ) * aux_sym_1850 Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod aux_sym_2186) := by
    funext ω
    simp only [aux_sym_76, aux_sym_1850]
    push_cast
    ring
  rw [h_step_45126] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < aux_sym_2186 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_2186)
  rw [div_le_iff₀ hq]
  linarith

def aux_sym_4064 {σ : Type} (aux_sym_2186 aux_sym_1177 : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim aux_sym_2186 aux_sym_1177

def finsetDef_337 {σ : Type} [DecidableEq σ] {aux_sym_2186 aux_sym_1177 : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, aux_sym_1797 → ZMod (aux_sym_2186 α))
    (aux_sym_3093 : ∀ α, aux_sym_1797 → ZMod (aux_sym_1177 α)) : ∀ k : σ ⊕ σ, aux_sym_1797 → ZMod (aux_sym_4064 aux_sym_2186 aux_sym_1177 k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (aux_sym_3093 β ω).val : ℕ) : ZMod (aux_sym_2186 β))) else U β
  | .inr β => aux_sym_3093 β

def optionDef_67 {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end aux_sym_9833.aux_sym_8696
