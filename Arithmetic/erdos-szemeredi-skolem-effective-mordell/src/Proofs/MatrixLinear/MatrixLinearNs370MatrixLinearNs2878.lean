module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : ConvexMeasureNs826.{0} K}

variable (p) in
structure MatrixLinearNs2878 (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (zmodZmodDef_176 z (linear_recurrence_le_lem p s), zmodZmodDef_176 z' (linear_recurrence_le_lem p s)) ∈ 𝒦

theorem matrix_linear_eq_of_zmod_lem_164 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    zmodZmodDef_176 (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (z v)) t = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (zmodZmodDef_176 z t) :=
  convex_measure_prop_lem_1358 p _ (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) t φ h

namespace MatrixLinearNs2878
variable {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦)
include h_step_hyp_13302
theorem tensorLiouvilleDef_10 (φ : M'.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (h : ∀ A : M'.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (ψ : N'.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (k : ∀ A : N'.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (ψ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    MatrixLinearNs2878 p {x : M'.F × N'.F | (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x.1, ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ k x.2) ∈ 𝒦} where
  closed := h_step_hyp_13302.closed.preimage ((convex_measure_eq_lem_5174 φ h).continuous.prodMap (convex_measure_eq_lem_5174 ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, convex_measure_eq_zero_lem_1064] using h_step_hyp_13302.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, convex_measure_eq_lem_1150] using h_step_hyp_13302.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, matrix_linear_eq_of_zmod_lem_164] using h_step_hyp_13302.fib _ _ s hz

theorem convex_measure_mem_lem_100 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (IsAbsPropPred60 x n, IsAbsPropPred60 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [IsAbsPropPred60, IsAbsPropPred60, convex_measure_eq_lem_7098 _ _ ht, convex_measure_eq_lem_7098 _ _ ht]
    exact h_step_hyp_13302.box (_, _) (h_step_hyp_13302.smul _ (IsAbsPropPred60 x n, IsAbsPropPred60 y n) ih) (_, _) (h_step_hyp_13302.smul _ (x _, y _) (h (n + 1)))

theorem matrix_linear_mem_of_tendsto_lem_4 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (IsAbsPropPred60 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (IsAbsPropPred60 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have det_eq_lem_278 := h_step_hyp_13302.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (h_step_hyp_13302.convex_measure_mem_lem_100 h))
  simpa [← mul_smul] using h_step_hyp_13302.smul 2 _ det_eq_lem_278

variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
theorem arithmeticAction (g g' : MatrixLinearNs2728 p) : MatrixLinearNs2878 p {x : M.F × N.F | (a.convexMeasureDef_370 g x.1, b.convexMeasureDef_370 g' x.2) ∈ 𝒦} :=
  h_step_hyp_13302.tensorLiouvilleDef_10 _ (a.matrixLinearDef_900 g Unit) _ (b.matrixLinearDef_900 g' Unit)

variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
  (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X')
include hM hN
theorem matrix_linear_mem_lem_2650 (g : MatrixLinearNs2728 p) (hF : ∀ s, (X.F (g.1 (absZmodDef_34 s)), X'.F (g.1 (absZmodDef_34 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s)), X'.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))) ∈ 𝒦) (γ s) :
    (a.convexMeasureDef_370 g ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s), b.convexMeasureDef_370 g ((B'.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s)) ∈ 𝒦 := by
  have h := h_step_hyp_13302.arithmeticAction (a := a) (b := b) g g
  have convex_measure_eq_lem_6218 : ∀ s, (X.convex_measure_eq_lem_6218 s, X'.convex_measure_eq_lem_6218 s) ∈ {x : M.F × N.F | (a.convexMeasureDef_370 g x.1, b.convexMeasureDef_370 g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs34.prop_fld_178 _ g _ (matrix_linear_ne_zero_of_zmod_lem_20 s)] using hF s
    · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs34.prop_fld_2368 _ g _ (matrix_linear_eq_of_zmod_lem_28 s)] using hH s
  exact B.convex_measure_ne_zero_lem_28 hM hN B' _ h.closed h.smul h.box convex_measure_eq_lem_6218
    (fun l s => h.fib _ _ s fun v => h.smul l _ (convex_measure_eq_lem_6218 v)) γ s

theorem matrixDef_10 (g : MatrixLinearNs2728 p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * primeDef_232 p 1 m).1 (absZmodDef_34 s)), X'.F ((g * primeDef_232 p 1 m).1 (absZmodDef_34 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 s)), X'.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 s))) ∈ 𝒦)
    (γ) : ((B.convex_measure_ne_zero_lem_166 γ).F (g.1 (e p 0)), (B'.convex_measure_ne_zero_lem_166 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.convex_measure_ne_zero_lem_166 γ).H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0)), (B'.convex_measure_ne_zero_lem_166 γ).H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0))) ∈ 𝒦 := by
  have h := h_step_hyp_13302.arithmeticAction (a := a) (b := b) g g
  have convex_measure_eq_lem_6218 : ∀ s l, (a.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1)) ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s), b.convexMeasureDef_370 (primeDef_232 p 1 (l + n + 1))
      ((B'.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s)) ∈ {x : M.F × N.F | (a.convexMeasureDef_370 g x.1, b.convexMeasureDef_370 g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448] using
      h_step_hyp_13302.matrix_linear_mem_lem_2650 hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs34.prop_fld_178 _ g _ (matrix_linear_ne_zero_lem 0)] using
      h.matrix_linear_mem_of_tendsto_lem_4 (convex_measure_eq_lem_6218 _) ((B.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n).1 ((B'.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n).1
  · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs34.prop_fld_2368 _ g _ (convex_measure_eq_lem_5268 0)] using
      h.matrix_linear_mem_of_tendsto_lem_4 (convex_measure_eq_lem_6218 _) ((B.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n).2 ((B'.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n).2
end MatrixLinearNs2878

private theorem zmod_eq_lem_1068 (g : MatrixLinearNs2728 p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p m) = IsZmodEventuallyPred p m) :
    (∀ s : ZMod p, (g * primeDef_232 p 1 m).1 (absZmodDef_34 s) = g.1 (e p 0) + s • e p m) ∧
    (g * primeDef_232 p 1 m).1 (absZmodDef_34 OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 s) = s • IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) - IsZmodEventuallyPred p m) ∧
    IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 OnePoint.infty) = IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * primeDef_232 p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← matrix_linear_eq_lem_7648 _ (prime_eventually_lem_8 1 m)]; rfl
  have f : ∀ i, IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p i) = IsAbsZmodEqPred2 g (IsZmodEventuallyPred p (Equiv.swap 1 m i)) := fun i => by
    rw [← zmod_eq_lem_754 _ (prime_eventually_lem_8 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * primeDef_232 p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * primeDef_232 p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0) - IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0) = _
    rw [f, s0]

theorem MatrixLinearNs2878.mvpoly_poly_eq_lem_28 {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦) {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
    [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
    (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X') {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - IsZmodEventuallyPred p m), X'.H (s • φ - IsZmodEventuallyPred p m)) ∈ 𝒦)
    (h_step_hyp_334 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦 ∧ ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ := hg 0
  have log_eventually_lem_8 : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((log_eventually_lem_8.and (MatrixLinearNs2728.matrix_linear_eventually_lem_62 g)).and (hF.and hH))
  refine h_step_hyp_13302.matrixDef_10 hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := zmod_eq_lem_1068 g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem MatrixLinearNs2146.convex_measure_eq_lem_4896 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem zmod_eq_zero_lem_14 {i : ℕ} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, MatrixLinearNs2146 p (s • φ - IsZmodEventuallyPred p m) ∧ ∀ l < i, (s • φ - IsZmodEventuallyPred p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm core_arithmetic_eq_of_has_deriv_lem s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le core_arithmetic_eq_of_has_deriv_lem).ne']

private theorem matrix_linear_eq_zero_of_zmod_lem_2 {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • IsZmodEventuallyPred p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem supp_zmod_ne_zero_lem (l m : ℕ) : e p l m = if m = l then 1 else 0 := matrix_linear_eq_lem_896 m l

private theorem supp_ne_zero_of_zmod_lem {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [supp_zmod_ne_zero_lem, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [supp_zmod_ne_zero_lem, hlt.ne, (hlt.trans h).ne] at hl

private theorem supp_le_lem_20 {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [supp_zmod_ne_zero_lem] using hl
  omega

private theorem lin_indep_zmod_prop_of_supp_lem {i : ℕ} {d : ArtinGaloisStruct14 p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [supp_zmod_ne_zero_lem, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem ConvexMeasureNs34.matrix_linear_eq_of_lin_indep_zmod_lem_6 {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) {d d' : ArtinGaloisStruct14 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.matrix_linear_eq_of_lin_indep_submodule_lem_18 h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem matrix_linear_eq_of_supp_lem_18 {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) {i : ℕ} {d : ArtinGaloisStruct14 p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : IsZmodEventuallyPred p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have coeff_ne_zero_of_val_lem : IsZmodEventuallyPred p i (e p i) ≠ 0 := by simp
  have matrix_linear_eq_lem_3368 := X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) coeff_ne_zero_of_val_lem
  rw [X.matrix_linear_eq_of_lin_indep_zmod_lem_6 (lin_indep_zmod_prop_of_supp_lem h₀ hi)]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 matrix_linear_eq_lem_3368 ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) coeff_ne_zero_of_val_lem h₀ (.inl hd)))).symm

namespace MatrixLinearNs2878
variable {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦) {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
  [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
  (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X') {i : ℕ}
  (hH : ∀ φ, MatrixLinearNs2146 p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include h_step_hyp_13302 hM hN hH

theorem matrix_linear_mem_of_zmod_lem_6 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦 ∧ ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 :=
  h_step_hyp_13302.mvpoly_poly_eq_lem_28 hM hN B B' hφ hd hF ((zmod_eq_zero_lem_14 hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem poly_eq_lem_2 {d₀ : ArtinGaloisStruct14 p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : ArtinGaloisStruct14 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.convex_measure_ne_zero_lem_166 γ).F d₀, (B'.convex_measure_ne_zero_lem_166 γ).F d₀) ∈ 𝒦 := by
  have hd : IsZmodEventuallyPred p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.convex_measure_ne_zero_lem_166 γ).F (c • d₀ + e p i), (B'.convex_measure_ne_zero_lem_166 γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.convex_measure_ne_zero_lem_166 γ).h i, (B'.convex_measure_ne_zero_lem_166 γ).h i) ∈ 𝒦 := fun c => by
    refine h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_6 hM hN B B' hH (convex_measure_eq_lem_5268 i) (by simpa using matrix_linear_eq_zero_of_zmod_lem_2 (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (matrix_linear_ne_zero_lem m) (supp_le_lem_20 hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (supp_ne_zero_of_zmod_lem hm s).1 (supp_ne_zero_of_zmod_lem hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [matrix_linear_eq_of_supp_lem_18 (B.convex_measure_ne_zero_lem_166 γ) h₀ hi, matrix_linear_eq_of_supp_lem_18 (B'.convex_measure_ne_zero_lem_166 γ) h₀ hi]
  exact h_step_hyp_13302.box (_, _) (h_step_hyp_13302.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : ArtinGaloisStruct14 p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦) ∧
      ∀ φ, MatrixLinearNs2146 p φ → (∀ l < i, φ (e p l) = 0) → ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : ArtinGaloisStruct14 p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have log_eventually_lem_8 : ∀ (d : ArtinGaloisStruct14 p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [supp_zmod_ne_zero_lem]), fun s => out _ l hl (by simpa [supp_zmod_ne_zero_lem, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine h_step_hyp_13302.poly_eq_lem_2 hM hN B B' hH hd hi (fun c v core_arithmetic_eq_lem_15176 hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 core_arithmetic_eq_lem_15176
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, artin_galois_eq_lem_4524⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have artin_galois_eq_lem_4524 : i ≤ l := by simpa using artin_galois_eq_lem_4524
      exact (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_6 hM hN B B' hH ((convex_measure_eq_lem_5268 l).smul (inv_ne_zero hl)) (matrix_linear_eq_zero_of_zmod_lem_2 artin_galois_eq_lem_4524 _)
        (inv_mul_cancel₀ hl) (log_eventually_lem_8 d l artin_galois_eq_lem_4524 hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.convex_measure_eq_lem_4896
    have artin_galois_eq_lem_4524 : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (h_step_hyp_13302.matrix_linear_mem_of_zmod_lem_6 hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (log_eventually_lem_8 _ l artin_galois_eq_lem_4524 (by simp [supp_zmod_ne_zero_lem, hl])) γ).2
end MatrixLinearNs2878

end PlacedTensorLiouville.MatrixLinearNs370
