module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart36

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : ConvexMeasureNs826.{0} K}

variable (p) in
structure MatrixLinearNs2878 (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (zmodZmodDef_176 z (linear_recurrence_le_lem p s), zmodZmodDef_176 z' (linear_recurrence_le_lem p s)) ∈ 𝒦

theorem matrix_linear_eq_of_zmod_lem_164 (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (h : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    zmodZmodDef_176 (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (z v)) t = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (zmodZmodDef_176 z t) :=
  convex_measure_prop_lem_1358 (N := Finset.univ.map (linear_recurrence_le_lem p)) (z := fun v => z (Function.invFun (linear_recurrence_le_lem p) v))
      (s := t) p φ h

private theorem supp_subset_lem_32 {v : ArtinGaloisStruct14 p} {i l : ℕ} (core_arithmetic_eq_lem_15176 : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 core_arithmetic_eq_lem_15176))))

private theorem supp_eq_zero_lem_2 (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem matrix_linear_eq_zero_of_supp_lem_6 {d : ArtinGaloisStruct14 p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    IsZmodEventuallyPred p i d = 0 := by
  by_contra h
  exact supp_subset_lem_32 (i := i) (l := i) (by simpa [IsZmodEventuallyPred] using h) le_rfl hi

private theorem lin_indep_zmod_prop_lem_12 {d : ArtinGaloisStruct14 p} {i : ℕ} (h₀ : d ≠ 0) (hd : IsZmodEventuallyPred p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, matrix_linear_eq_lem_896] using congrArg (IsZmodEventuallyPred p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem supp_le_of_zmod_lem {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [supp_eq_zero_lem_2, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace MatrixLinearNs2878

variable {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦)

include h_step_hyp_13302

theorem tensorLiouvilleDef_10 (φ : M'.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (h : ∀ A : M'.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A)
    (ψ : N'.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (k : ∀ A : N'.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (ψ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    MatrixLinearNs2878 p {x : M'.F × N'.F | (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h x.1, ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ k x.2) ∈ 𝒦} := by
  refine ⟨h_step_hyp_13302.closed.preimage (((ConvexMeasureNs826.convex_measure_eq_lem_3730 φ h).continuous.comp continuous_fst).prodMk
    ((ConvexMeasureNs826.convex_measure_eq_lem_3730 ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064] using h_step_hyp_13302.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, ConvexMeasureNs826.convex_measure_eq_lem_1150] using h_step_hyp_13302.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, matrix_linear_eq_of_zmod_lem_164] using
      h_step_hyp_13302.fib (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ h (z v)) (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 ψ k (z' v)) s hz

theorem convex_measure_mem_lem_100 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (IsAbsPropPred60 x n, IsAbsPropPred60 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [IsAbsPropPred60, IsAbsPropPred60, CoreArithmeticNs3666.convex_measure_eq_lem_7098 _ _ ht, CoreArithmeticNs3666.convex_measure_eq_lem_7098 _ _ ht]
    exact h_step_hyp_13302.box (_ • IsAbsPropPred60 x n, _ • IsAbsPropPred60 y n) (h_step_hyp_13302.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (h_step_hyp_13302.smul _ _ (h (n + 1)))

theorem matrix_linear_mem_of_tendsto_lem_4 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (IsAbsPropPred60 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (IsAbsPropPred60 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := h_step_hyp_13302.smul 2 _ (h_step_hyp_13302.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (convex_measure_mem_lem_100 h_step_hyp_13302 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}

theorem arithmeticAction (g g' : MatrixLinearNs2728 p) : MatrixLinearNs2878 p {x : M.F × N.F | (a.convexMeasureDef_370 g x.1, b.convexMeasureDef_370 g' x.2) ∈ 𝒦} :=
  h_step_hyp_13302.tensorLiouvilleDef_10 _ (a.matrixLinearDef_900 g Unit) _ (b.matrixLinearDef_900 g' Unit)

variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
  (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X')

include hM hN

theorem matrix_linear_mem_lem_2650 (g : MatrixLinearNs2728 p) (hF : ∀ s, (X.F (g.1 (absZmodDef_34 s)), X'.F (g.1 (absZmodDef_34 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (IsAbsZmodEqPred2 g (absZmodDef_42 s)), X'.H (IsAbsZmodEqPred2 g (absZmodDef_42 s))) ∈ 𝒦) (γ s) :
    (a.convexMeasureDef_370 g ((B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s), b.convexMeasureDef_370 g ((B'.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s)) ∈ 𝒦 := by
  have hg := arithmeticAction h_step_hyp_13302 (a := a) (b := b) g g
  have h_step_hyp_4362 : ∀ s, (X.convex_measure_eq_lem_6218 s, X'.convex_measure_eq_lem_6218 s) ∈ {x : M.F × N.F | (a.convexMeasureDef_370 g x.1, b.convexMeasureDef_370 g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (absZmodDef_34 s), X'.F (absZmodDef_34 s))
      (by change (a.convexMeasureDef_370 g _, b.convexMeasureDef_370 g _) ∈ 𝒦
          rw [X.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s), X'.prop_fld_178 g _ (matrix_linear_ne_zero_of_zmod_lem_20 s)]; exact hF s)
      (X.H (absZmodDef_42 s), X'.H (absZmodDef_42 s))
      (by change (a.convexMeasureDef_370 g _, b.convexMeasureDef_370 g _) ∈ 𝒦
          rw [X.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 s), X'.prop_fld_2368 g _ (matrix_linear_eq_of_zmod_lem_28 s)]; exact hH s))
  exact ConvexMeasureNs1978.convex_measure_ne_zero_lem_28 hM hN B B' _ hg.closed hg.smul hg.box h_step_hyp_4362
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (h_step_hyp_4362 v)) γ s

theorem matrixDef_10 (g : MatrixLinearNs2728 p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * primeDef_232 p 1 m).1 (absZmodDef_34 s)), X'.F ((g * primeDef_232 p 1 m).1 (absZmodDef_34 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 s)), X'.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 s))) ∈ 𝒦)
    (γ) : ((B.convex_measure_ne_zero_lem_166 γ).F (g.1 (e p 0)), (B'.convex_measure_ne_zero_lem_166 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.convex_measure_ne_zero_lem_166 γ).H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0)), (B'.convex_measure_ne_zero_lem_166 γ).H (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0))) ∈ 𝒦 := by
  have hg := arithmeticAction h_step_hyp_13302 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n
  obtain ⟨hf', hh'⟩ := (B'.convex_measure_ne_zero_lem_166 γ).tendsto_zmod_eq_lem n
  have h_step_hyp_45128 := matrix_linear_mem_of_tendsto_lem_4 hg ?_ hf hf'
  have h_step_hyp_40516 := matrix_linear_mem_of_tendsto_lem_4 hg ?_ hh hh'
  · change (a.convexMeasureDef_370 g _, b.convexMeasureDef_370 g _) ∈ 𝒦 at h_step_hyp_45128 h_step_hyp_40516
    rw [ConvexMeasureNs34.prop_fld_178 _ g _ (matrix_linear_ne_zero_lem 0), ConvexMeasureNs34.prop_fld_178 _ g _ (matrix_linear_ne_zero_lem 0)] at h_step_hyp_45128
    rw [ConvexMeasureNs34.prop_fld_2368 _ g _ (convex_measure_eq_lem_5268 0), ConvexMeasureNs34.prop_fld_2368 _ g _ (convex_measure_eq_lem_5268 0)] at h_step_hyp_40516
    exact ⟨h_step_hyp_45128, h_step_hyp_40516⟩
  all_goals
    intro l
    change (a.convexMeasureDef_370 g _, b.convexMeasureDef_370 g _) ∈ 𝒦
    rw [← ConvexMeasureNs1594.convex_measure_eq_lem_3448, ← ConvexMeasureNs1594.convex_measure_eq_lem_3448]
    exact matrix_linear_mem_lem_2650 h_step_hyp_13302 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end MatrixLinearNs2878

theorem MatrixLinearNs2878.mvpoly_poly_eq_lem_28 {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦) {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
    {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a}
    {X' : ConvexMeasureNs34 b} (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X') {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p}
    (hφ : MatrixLinearNs2146 p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - IsZmodEventuallyPred p m), X'.H (s • φ - IsZmodEventuallyPred p m)) ∈ 𝒦)
    (h_step_hyp_334 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦 ∧ ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, h_det_ne_zero_hyp_48⟩ : g.1 (e p 0) = d ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (MatrixLinearNs2728.matrix_linear_eventually_lem_62 g)).and
      (eventually_gt_atTop 1)))
  have key := MatrixLinearNs2878.matrixDef_10 h_step_hyp_13302 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, h_det_ne_zero_hyp_48] at key
  · intro m hm s
    obtain ⟨⟨⟨h_eq_hyp_1120, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * primeDef_232 p 1 m).1 (absZmodDef_34 OnePoint.infty) = e p m by
        change g.1 ((primeDef_232 p 1 m).1 (e p 1)) = e p m
        rw [primeDef_232, matrix_linear_eq_lem_7648, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * primeDef_232 p 1 m).1 (absZmodDef_34 (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((primeDef_232 p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, primeDef_232, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_7648, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, h_le_hyp_6318⟩, ⟨-, abs_eq_lem_1044⟩, hm₁⟩ := hn m hm.le
    have h₀ : IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0) = φ := by
      change IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 1 m) (IsZmodEventuallyPred p 0)) = φ
      rw [primeDef_232, zmod_eq_lem_754, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), h_det_ne_zero_hyp_48]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0)),
        X'.H (IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0))) ∈ 𝒦
      exact h₀ ▸ h_step_hyp_334
    | coe s =>
      have : IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (absZmodDef_42 (s : OnePoint (ZMod p))) = s • φ - IsZmodEventuallyPred p m := by
        change (s • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) ∘ₗ (g * primeDef_232 p 1 m).1.symm.toLinearMap =
          s • φ - IsZmodEventuallyPred p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • IsAbsZmodEqPred2 (g * primeDef_232 p 1 m) (IsZmodEventuallyPred p 0) -
          IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 (primeDef_232 p 1 m) (IsZmodEventuallyPred p 1)) = _
        rw [h₀, primeDef_232, zmod_eq_lem_754, Equiv.swap_apply_left, abs_eq_lem_1044]
      exact this ▸ h_le_hyp_6318 s

theorem MatrixLinearNs2146.convex_measure_eq_lem_4896 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : ArtinGaloisStruct14 p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem ConvexMeasureNs34.matrix_linear_eq_of_lin_indep_zmod_lem_6 {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) {d d' : ArtinGaloisStruct14 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, h_step_hyp_6570⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 ![d, d'] h
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![d, d'] φ hφ h_step_hyp_6570
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have prod_prop_lem : ∀ x y, a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y := fun x y => ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x y
  have h_ne_zero_hyp_384 : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [supp_eq_zero_lem_2] using congrArg (fun v : ArtinGaloisStruct14 p => v 0) h
  have key := congrArg (a.convexMeasureDef_370 g) X.convex_measure_eq_of_lin_indep_zmod_lem_2
  rw [prod_prop_lem, prod_prop_lem, X.prop_fld_178 g _ h_ne_zero_hyp_384, X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem convex_measure_eq_lem_6904 {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) {d : ArtinGaloisStruct14 p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : IsZmodEventuallyPred p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (IsZmodEventuallyPred p i) := by
  rw [ConvexMeasureNs34.matrix_linear_eq_of_lin_indep_zmod_lem_6 X (lin_indep_zmod_prop_lem_12 h₀ hd)]
  exact ((X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (by simp [matrix_linear_eq_lem_896])).convex_measure_eq_lem_4070
    (X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp [matrix_linear_eq_lem_896]) h₀ (Or.inl hd))).symm

namespace MatrixLinearNs2878

variable {𝒦 : Set (M.F × N.F)} (h_step_hyp_13302 : MatrixLinearNs2878 p 𝒦) {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
  [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1) {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b}
  (B : ConvexMeasureNs1978 X) (B' : ConvexMeasureNs1978 X') {i : ℕ}
  (hH : ∀ φ, MatrixLinearNs2146 p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include h_step_hyp_13302 hM hN hH

theorem matrix_linear_mem_of_zmod_lem_6 {d : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦 ∧ ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 := by
  refine MatrixLinearNs2878.mvpoly_poly_eq_lem_28 h_step_hyp_13302 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m h_measurable_hyp_72 core_arithmetic_eq_of_has_deriv_lem s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [h_measurable_hyp_72, matrix_linear_eq_lem_896] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n h_step_hyp_31066 hmn
    simp [h_step_hyp_31066, matrix_linear_eq_lem_896, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, matrix_linear_eq_lem_896]
    simp [(hl.trans_le core_arithmetic_eq_of_has_deriv_lem).ne']

theorem poly_eq_lem_2 {d₀ : ArtinGaloisStruct14 p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : ArtinGaloisStruct14 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.convex_measure_ne_zero_lem_166 γ).F d₀, (B'.convex_measure_ne_zero_lem_166 γ).F d₀) ∈ 𝒦 := by
  have hd₀ := matrix_linear_eq_zero_of_supp_lem_6 hi
  have val_fld_1804 : ∀ l < i, IsZmodEventuallyPred p i (e p l) = 0 := fun l hl => by simp [matrix_linear_eq_lem_896, hl.ne']
  have h_step_hyp_18170 := fun c : ZMod p =>
    matrix_linear_mem_of_zmod_lem_6 h_step_hyp_13302 hM hN B B' hH (d := c • d₀ + e p i) (convex_measure_eq_lem_5268 i) val_fld_1804
      (by simp [hd₀, matrix_linear_eq_lem_896])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (matrix_linear_ne_zero_lem m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [matrix_linear_eq_lem_896, show i ≠ m by omega] using congrArg (IsZmodEventuallyPred p i) h
        have h := hF c _ hne' (supp_le_of_zmod_lem (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := h_step_hyp_18170 1
  have h₀' := (h_step_hyp_18170 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [convex_measure_eq_lem_6904 (B.convex_measure_ne_zero_lem_166 γ) h₀ hd₀, convex_measure_eq_lem_6904 (B'.convex_measure_ne_zero_lem_166 γ) h₀ hd₀]
  have h3 := h_step_hyp_13302.box _ (h_step_hyp_13302.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : ArtinGaloisStruct14 p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.convex_measure_ne_zero_lem_166 γ).F d, (B'.convex_measure_ne_zero_lem_166 γ).F d) ∈ 𝒦) ∧
      ∀ φ, MatrixLinearNs2146 p φ → (∀ l < i, φ (e p l) = 0) → ((B.convex_measure_ne_zero_lem_166 γ).H φ, (B'.convex_measure_ne_zero_lem_166 γ).H φ) ∈ 𝒦 := by
  have h_norm_le_hyp_172 : ∀ {v : ArtinGaloisStruct14 p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl core_arithmetic_eq_lem_15176 => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (supp_subset_lem_32 (l := m) (by simp [supp_eq_zero_lem_2]) (by omega)),
        fun s => hF _ (supp_subset_lem_32 (l := l)
          (by simpa [supp_eq_zero_lem_2, show m ≠ l by omega] using core_arithmetic_eq_lem_15176) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ h_eq_hyp_890 => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine poly_eq_lem_2 h_step_hyp_13302 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => supp_subset_lem_32 h (hsupp l hl) hsub
      exact supp_subset_lem_32 (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have artin_galois_eq_lem_4524 : i ≤ l := by simpa using hli
      have core_arithmetic_eq_lem_15176 : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (matrix_linear_mem_of_zmod_lem_6 h_step_hyp_13302 hM hN B B' hH ((convex_measure_eq_lem_5268 l).smul (inv_ne_zero core_arithmetic_eq_lem_15176))
        (fun k hk => by simp [matrix_linear_eq_lem_896, show l ≠ k by omega]) (by simp [IsZmodEventuallyPred, core_arithmetic_eq_lem_15176])
            (h_norm_le_hyp_172 artin_galois_eq_lem_4524 core_arithmetic_eq_lem_15176) γ).1
  · obtain ⟨l, hl⟩ := MatrixLinearNs2146.convex_measure_eq_lem_4896 hφ
    have artin_galois_eq_lem_4524 : i ≤ l := by_contra fun h => hl (h_eq_hyp_890 l (by omega))
    exact (matrix_linear_mem_of_zmod_lem_6 h_step_hyp_13302 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ h_eq_hyp_890
      (by simp [hl]) (h_norm_le_hyp_172 artin_galois_eq_lem_4524 (by simpa [supp_eq_zero_lem_2] using hl)) γ).2

end MatrixLinearNs2878

end PlacedTensorLiouville.MatrixLinearNs370
