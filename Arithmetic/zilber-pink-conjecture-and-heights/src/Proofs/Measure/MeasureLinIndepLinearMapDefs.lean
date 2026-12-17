module

public import Proofs.Measure.MeasureLinearMapZmodEq5

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : aux_sym_3844.{0} K}

variable (p) in
structure AuxNs6819 (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (aux_sym_6767 z (aux_sym_138 p s), aux_sym_6767 z' (aux_sym_138 p s)) ∈ 𝒦

theorem eq_of_zmod_lem_320 (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (h : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    aux_sym_6767 (fun v => aux_sym_3844.aux_decl_926 φ h (z v)) t = aux_sym_3844.aux_decl_926 φ h (aux_sym_6767 z t) :=
  aux_eq_lem_12801 (N := Finset.univ.map (aux_sym_138 p)) (z := fun v => z (Function.invFun (aux_sym_138 p) v))
      (s := t) p φ h

private theorem finset_subset_lem_5 {v : auxDef_270 p} {i l : ℕ} (aux_sym_6589 : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 aux_sym_6589))))

private theorem aux_eq_lem_4197 (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem eq_zero_of_finset_lem_33 {d : auxDef_270 p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    finsuppDef_53 p i d = 0 := by
  by_contra h
  exact finset_subset_lem_5 (i := i) (l := i) (by simpa [finsuppDef_53] using h) le_rfl hi

private theorem lin_indep_zmod_lem_11 {d : auxDef_270 p} {i : ℕ} (h₀ : d ≠ 0) (hd : finsuppDef_53 p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, aux_sym_928] using congrArg (finsuppDef_53 p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem le_of_zmod_lem_58 {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [aux_eq_lem_4197, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace AuxNs6819

variable {𝒦 : Set (M.F × N.F)} (h_step_11735 : AuxNs6819 p 𝒦)

include h_step_11735

theorem aux_sym_254 (φ : M'.toAuxStruct26.Hom M.toAuxStruct26)
    (h : ∀ A : M'.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (ψ : N'.toAuxStruct26.Hom N.toAuxStruct26) (k : ∀ A : N'.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (ψ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    AuxNs6819 p {x : M'.F × N'.F | (aux_sym_3844.aux_decl_926 φ h x.1, aux_sym_3844.aux_decl_926 ψ k x.2) ∈ 𝒦} := by
  refine ⟨h_step_11735.closed.preimage (((aux_sym_3844.aux_lem_16599 φ h).continuous.comp continuous_fst).prodMk
    ((aux_sym_3844.aux_lem_16599 ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, aux_sym_3844.aux_sym_10195] using h_step_11735.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, aux_sym_3844.aux_sym_1736] using h_step_11735.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, eq_of_zmod_lem_320] using
      h_step_11735.fib (fun v => aux_sym_3844.aux_decl_926 φ h (z v)) (fun v => aux_sym_3844.aux_decl_926 ψ k (z' v)) s hz

theorem aux_mem_lem_418 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (auxDef_12919 x n, auxDef_12919 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [auxDef_12919, auxDef_12919, aux_sym_10020.aux_eq_lem_15348 _ _ ht, aux_sym_10020.aux_eq_lem_15348 _ _ ht]
    exact h_step_11735.box (_ • auxDef_12919 x n, _ • auxDef_12919 y n) (h_step_11735.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (h_step_11735.smul _ _ (h (n + 1)))

theorem mem_of_tendsto_nhds_lem_9 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (auxDef_12919 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (auxDef_12919 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := h_step_11735.smul 2 _ (h_step_11735.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (aux_mem_lem_418 h_step_11735 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}

theorem aux_sym_47 (g g' : AuxNs6406 p) : AuxNs6819 p {x : M.F × N.F | (a.aux_sym_4638 g x.1, b.aux_sym_4638 g' x.2) ∈ 𝒦} :=
  h_step_11735.aux_sym_254 _ (a.aux_sym_6360 g Unit) _ (b.aux_sym_6360 g' Unit)

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1) {X : AuxNs112 a} {X' : AuxNs112 b}
  (B : AuxNs6157 X) (B' : AuxNs6157 X')

include hM hN

theorem aux_sym_10363 (g : AuxNs6406 p) (hF : ∀ s, (X.F (g.1 (zmodDef_275 s)), X'.F (g.1 (zmodDef_275 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (aux_decl_593 g (auxDef_13650 s)), X'.H (aux_decl_593 g (auxDef_13650 s))) ∈ 𝒦) (γ s) :
    (a.aux_sym_4638 g ((B.aux_sym_8338 γ).aux_sym_9018 s), b.aux_sym_4638 g ((B'.aux_sym_8338 γ).aux_sym_9018 s)) ∈ 𝒦 := by
  have hg := aux_sym_47 h_step_11735 (a := a) (b := b) g g
  have h_step_3829 : ∀ s, (X.aux_sym_9018 s, X'.aux_sym_9018 s) ∈ {x : M.F × N.F | (a.aux_sym_4638 g x.1, b.aux_sym_4638 g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (zmodDef_275 s), X'.F (zmodDef_275 s))
      (by change (a.aux_sym_4638 g _, b.aux_sym_4638 g _) ∈ 𝒦
          rw [X.fld_196 g _ (ne_zero_of_zmod_lem_21 s), X'.fld_196 g _ (ne_zero_of_zmod_lem_21 s)]; exact hF s)
      (X.H (auxDef_13650 s), X'.H (auxDef_13650 s))
      (by change (a.aux_sym_4638 g _, b.aux_sym_4638 g _) ∈ 𝒦
          rw [X.fld_2958 g _ (of_zmod_lem_49 s), X'.fld_2958 g _ (of_zmod_lem_49 s)]; exact hH s))
  exact AuxNs6157.aux_lem_5763 hM hN B B' _ hg.closed hg.smul hg.box h_step_3829
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (h_step_3829 v)) γ s

theorem aux_sym_288 (g : AuxNs6406 p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * primeDef_163 p 1 m).1 (zmodDef_275 s)), X'.F ((g * primeDef_163 p 1 m).1 (zmodDef_275 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (aux_decl_593 (g * primeDef_163 p 1 m) (auxDef_13650 s)), X'.H (aux_decl_593 (g * primeDef_163 p 1 m) (auxDef_13650 s))) ∈ 𝒦)
    (γ) : ((B.aux_sym_8338 γ).F (g.1 (e p 0)), (B'.aux_sym_8338 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.aux_sym_8338 γ).H (aux_decl_593 g (finsuppDef_53 p 0)), (B'.aux_sym_8338 γ).H (aux_decl_593 g (finsuppDef_53 p 0))) ∈ 𝒦 := by
  have hg := aux_sym_47 h_step_11735 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.aux_sym_8338 γ).zmod_tendsto_lem_2 n
  obtain ⟨hf', hh'⟩ := (B'.aux_sym_8338 γ).zmod_tendsto_lem_2 n
  have h_step_39849 := mem_of_tendsto_nhds_lem_9 hg ?_ hf hf'
  have h_step_35776 := mem_of_tendsto_nhds_lem_9 hg ?_ hh hh'
  · change (a.aux_sym_4638 g _, b.aux_sym_4638 g _) ∈ 𝒦 at h_step_39849 h_step_35776
    rw [AuxNs112.fld_196 _ g _ (aux_ne_zero_lem_5 0), AuxNs112.fld_196 _ g _ (aux_ne_zero_lem_5 0)] at h_step_39849
    rw [AuxNs112.fld_2958 _ g _ (aux_lem_23404 0), AuxNs112.fld_2958 _ g _ (aux_lem_23404 0)] at h_step_35776
    exact ⟨h_step_39849, h_step_35776⟩
  all_goals
    intro l
    change (a.aux_sym_4638 g _, b.aux_sym_4638 g _) ∈ 𝒦
    rw [← AuxStruct247.aux_eq_lem_7609, ← AuxStruct247.aux_eq_lem_7609]
    exact aux_sym_10363 h_step_11735 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end AuxNs6819

theorem AuxNs6819.aux_sym_352 {𝒦 : Set (M.F × N.F)} (h_step_11735 : AuxNs6819 p 𝒦) {a : AuxStruct247 (AuxNs6406 p) M}
    {b : AuxStruct247 (AuxNs6406 p) N} [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1) {X : AuxNs112 a}
    {X' : AuxNs112 b} (B : AuxNs6157 X) (B' : AuxNs6157 X') {d : auxDef_270 p} {φ : AuxNs781 p}
    (hφ : AuxNs5229 p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - finsuppDef_53 p m), X'.H (s • φ - finsuppDef_53 p m)) ∈ 𝒦)
    (h_step_265 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.aux_sym_8338 γ).F d, (B'.aux_sym_8338 γ).F d) ∈ 𝒦 ∧ ((B.aux_sym_8338 γ).H φ, (B'.aux_sym_8338 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, h_step_45203⟩ : g.1 (e p 0) = d ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (AuxNs6406.eventually_filter_eq_lem_18 g)).and
      (eventually_gt_atTop 1)))
  have key := AuxNs6819.aux_sym_288 h_step_11735 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, h_step_45203] at key
  · intro m hm s
    obtain ⟨⟨⟨h_step_6425, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * primeDef_163 p 1 m).1 (zmodDef_275 OnePoint.infty) = e p m by
        change g.1 ((primeDef_163 p 1 m).1 (e p 1)) = e p m
        rw [primeDef_163, aux_eq_lem_8944, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * primeDef_163 p 1 m).1 (zmodDef_275 (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((primeDef_163 p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, primeDef_163, aux_eq_lem_8944, aux_eq_lem_8944, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, h_step_22721⟩, ⟨-, aux_sym_7610⟩, hm₁⟩ := hn m hm.le
    have h₀ : aux_decl_593 (g * primeDef_163 p 1 m) (finsuppDef_53 p 0) = φ := by
      change aux_decl_593 g (aux_decl_593 (primeDef_163 p 1 m) (finsuppDef_53 p 0)) = φ
      rw [primeDef_163, aux_eq_lem_11173, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), h_step_45203]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (aux_decl_593 (g * primeDef_163 p 1 m) (finsuppDef_53 p 0)),
        X'.H (aux_decl_593 (g * primeDef_163 p 1 m) (finsuppDef_53 p 0))) ∈ 𝒦
      exact h₀ ▸ h_step_265
    | coe s =>
      have : aux_decl_593 (g * primeDef_163 p 1 m) (auxDef_13650 (s : OnePoint (ZMod p))) = s • φ - finsuppDef_53 p m := by
        change (s • finsuppDef_53 p 0 - finsuppDef_53 p 1) ∘ₗ (g * primeDef_163 p 1 m).1.symm.toLinearMap =
          s • φ - finsuppDef_53 p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • aux_decl_593 (g * primeDef_163 p 1 m) (finsuppDef_53 p 0) -
          aux_decl_593 g (aux_decl_593 (primeDef_163 p 1 m) (finsuppDef_53 p 1)) = _
        rw [h₀, primeDef_163, aux_eq_lem_11173, Equiv.swap_apply_left, aux_sym_7610]
      exact this ▸ h_step_22721 s

theorem AuxNs5229.aux_sym_7249 {φ : AuxNs781 p} (h : AuxNs5229 p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : auxDef_270 p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem AuxNs112.eq_of_lin_indep_zmod_lem_4 {a : AuxStruct247 (AuxNs6406 p) M} (X : AuxNs112 a) {d d' : auxDef_270 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, h_step_5731⟩ := aux_lem_29244 ![d, d'] h
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d, d'] φ hφ h_step_5731
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have aux_sym_903 : ∀ x y, a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y := fun x y => aux_sym_3844.aux_sym_1736 _ _ x y
  have h_step_11554 : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [aux_eq_lem_4197] using congrArg (fun v : auxDef_270 p => v 0) h
  have key := congrArg (a.aux_sym_4638 g) X.aux_sym_4246
  rw [aux_sym_903, aux_sym_903, X.fld_196 g _ h_step_11554, X.fld_196 g _ (aux_ne_zero_lem_5 1), X.fld_196 g _ (aux_ne_zero_lem_5 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem aux_eq_lem_14917 {a : AuxStruct247 (AuxNs6406 p) M} (X : AuxNs112 a) {d : auxDef_270 p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : finsuppDef_53 p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (finsuppDef_53 p i) := by
  rw [AuxNs112.eq_of_lin_indep_zmod_lem_4 X (lin_indep_zmod_lem_11 h₀ hd)]
  exact ((X.aux_sym_1109 (aux_lem_23404 i) (by simp [aux_sym_928])).aux_eq_lem_8972
    (X.aux_sym_9629.of_zmod_lem_89 (aux_lem_23404 i) (by simp [aux_sym_928]) h₀ (Or.inl hd))).symm

namespace AuxNs6819

variable {𝒦 : Set (M.F × N.F)} (h_step_11735 : AuxNs6819 p 𝒦) {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
  [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (hN : N.aux_sym_127 = 1) {X : AuxNs112 a} {X' : AuxNs112 b}
  (B : AuxNs6157 X) (B' : AuxNs6157 X') {i : ℕ}
  (hH : ∀ φ, AuxNs5229 p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include h_step_11735 hM hN hH

theorem mem_of_zmod_eventually_lem {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.aux_sym_8338 γ).F d, (B'.aux_sym_8338 γ).F d) ∈ 𝒦 ∧ ((B.aux_sym_8338 γ).H φ, (B'.aux_sym_8338 γ).H φ) ∈ 𝒦 := by
  refine AuxNs6819.aux_sym_352 h_step_11735 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m h_step_32964 aux_sym_6739 s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [h_step_32964, aux_sym_928] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n h_step_27410 hmn
    simp [h_step_27410, aux_sym_928, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, aux_sym_928]
    simp [(hl.trans_le aux_sym_6739).ne']

theorem aux_sym_215 {d₀ : auxDef_270 p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : auxDef_270 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.aux_sym_8338 γ).F d₀, (B'.aux_sym_8338 γ).F d₀) ∈ 𝒦 := by
  have hd₀ := eq_zero_of_finset_lem_33 hi
  have aux_sym_3171 : ∀ l < i, finsuppDef_53 p i (e p l) = 0 := fun l hl => by simp [aux_sym_928, hl.ne']
  have h_step_16059 := fun c : ZMod p =>
    mem_of_zmod_eventually_lem h_step_11735 hM hN B B' hH (d := c • d₀ + e p i) (aux_lem_23404 i) aux_sym_3171
      (by simp [hd₀, aux_sym_928])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (aux_ne_zero_lem_5 m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [aux_sym_928, show i ≠ m by omega] using congrArg (finsuppDef_53 p i) h
        have h := hF c _ hne' (le_of_zmod_lem_58 (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := h_step_16059 1
  have h₀' := (h_step_16059 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [aux_eq_lem_14917 (B.aux_sym_8338 γ) h₀ hd₀, aux_eq_lem_14917 (B'.aux_sym_8338 γ) h₀ hd₀]
  have h3 := h_step_11735.box _ (h_step_11735.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : auxDef_270 p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.aux_sym_8338 γ).F d, (B'.aux_sym_8338 γ).F d) ∈ 𝒦) ∧
      ∀ φ, AuxNs5229 p φ → (∀ l < i, φ (e p l) = 0) → ((B.aux_sym_8338 γ).H φ, (B'.aux_sym_8338 γ).H φ) ∈ 𝒦 := by
  have h_step_54295 : ∀ {v : auxDef_270 p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl aux_sym_6589 => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (finset_subset_lem_5 (l := m) (by simp [aux_eq_lem_4197]) (by omega)),
        fun s => hF _ (finset_subset_lem_5 (l := l)
          (by simpa [aux_eq_lem_4197, show m ≠ l by omega] using aux_sym_6589) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ h_step_5317 => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine aux_sym_215 h_step_11735 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => finset_subset_lem_5 h (hsupp l hl) hsub
      exact finset_subset_lem_5 (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have aux_sym_5033 : i ≤ l := by simpa using hli
      have aux_sym_6589 : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (mem_of_zmod_eventually_lem h_step_11735 hM hN B B' hH ((aux_lem_23404 l).smul (inv_ne_zero aux_sym_6589))
        (fun k hk => by simp [aux_sym_928, show l ≠ k by omega]) (by simp [finsuppDef_53, aux_sym_6589])
            (h_step_54295 aux_sym_5033 aux_sym_6589) γ).1
  · obtain ⟨l, hl⟩ := AuxNs5229.aux_sym_7249 hφ
    have aux_sym_5033 : i ≤ l := by_contra fun h => hl (h_step_5317 l (by omega))
    exact (mem_of_zmod_eventually_lem h_step_11735 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ h_step_5317
      (by simp [hl]) (h_step_54295 aux_sym_5033 (by simpa [aux_eq_lem_4197] using hl)) γ).2

end AuxNs6819

end aux_sym_4249.aux_sym_1256
