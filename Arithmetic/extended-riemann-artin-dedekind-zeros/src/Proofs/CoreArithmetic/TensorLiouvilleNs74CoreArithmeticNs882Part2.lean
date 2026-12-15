module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : CoreArithmeticNs3752} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def CoreArithmeticNs882 (a : CoreArithmeticNs3752) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def CoreArithmeticNs3734 (a : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (p : EuclideanPlaneR2) {M : Type} (convexMeasureDef_462 : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → convexMeasureDef_462 s = convexMeasureDef_462 s'

theorem CoreArithmeticNs882.lin_indep_matrix_det_exists_lem (h : CoreArithmeticNs882 a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! coeff_ne_zero_of_val_lem
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (coeff_ne_zero_of_val_lem s)

theorem core_arithmetic_prop_of_inj_lem_50 (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : CoreArithmeticNs882 a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem CoreArithmeticNs882.up (h : CoreArithmeticNs882 a μ φ) (c : ℝ) : CoreArithmeticNs882 (a.up c) μ φ :=
  h

theorem CoreArithmeticNs882.tensor_liouville_eq_of_matrix_lem {S' : Type} [Fintype S'] (h : CoreArithmeticNs882 a μ φ) (e : S' ≃ S) :
    CoreArithmeticNs882 a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem CoreArithmeticNs882.core_arithmetic_prop_of_inj_lem {S' : Type} [Fintype S'] (h : CoreArithmeticNs882 a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) : CoreArithmeticNs882 a (μ ∘ f) (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun _ => rfl).symm

theorem CoreArithmeticNs882.core_arithmetic_eq_zero_lem_800 [IsEmpty S] (h : CoreArithmeticNs882 a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 :=
  CoreArithmeticNs3752.exp_ne_zero_lem_16 F G <| funext fun x => by simp [h x]

theorem core_arithmetic_eq_lem_6570 (a : CoreArithmeticNs3752) (c : ℝ) (x) : (a.up c).witt_subspace_eq_lem_40 x = a.witt_subspace_eq_lem_40 x + c :=
  (add_assoc _ _ _).symm

open Classical in
def coreArithmeticDef_178 (a b : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : CoreArithmeticStruct8 ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlaneR2)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun core_arithmetic_eq_lem_15176 => by rw [h v (Subtype.ext core_arithmetic_eq_lem_15176)]
    · exact forall_congr' fun v => forall_congr' fun core_arithmetic_eq_lem_15176 => by rw [h' v (Subtype.ext core_arithmetic_eq_lem_15176)]

theorem core_arithmetic_eq_lem_25816 (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (coreArithmeticDef_178 a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((coreArithmeticDef_178 a b φ ψ).p v)
  simp only [coreArithmeticDef_178, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem prod_eq_lem_118 (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (coreArithmeticDef_178 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! coeff_ne_zero_of_val_lem
    exact hxs (core_arithmetic_eq_lem_25816 hk fun z => coeff_ne_zero_of_val_lem z (mem_univ z))

theorem CoreArithmeticNs882.IsAbsExistsPred156 (ha : CoreArithmeticNs882 a μ φ) (hb : CoreArithmeticNs882 b μ ψ)
    (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.witt_subspace_eq_lem_40 (φ s) ≤ b.witt_subspace_eq_lem_40 (ψ s)) : a.TensorLiouvilleNs146 b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 ⟨coreArithmeticDef_178 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by rw [ite_eq_right hx', mul_zero]) (by simp),
      ite_eq_left rfl, prod_eq_lem_118 hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.lin_indep_matrix_det_exists_lem hx'
    rw [core_arithmetic_eq_lem_25816 hk hA]
    exact hw s

theorem CoreArithmeticNs882.combinatorics_graph_le_lem_722 (ha : CoreArithmeticNs882 a μ φ) (hb : CoreArithmeticNs882 b μ ψ)
    (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.witt_subspace_eq_lem_40 (φ s) ≤ b.witt_subspace_eq_lem_40 (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem F b c]
  exact (ha.IsAbsExistsPred156 (hb.up c) hk fun s => (hw s).trans_eq (core_arithmetic_eq_lem_6570 b c _).symm).combinatorics_graph_le_lem_722 F hG

def IsCoreArithmeticEqPred2892 {S' : Type} (a b : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem CoreArithmeticNs882.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : CoreArithmeticNs882 a μ φ)
    (hb : CoreArithmeticNs882 b ν ψ) : CoreArithmeticNs882 (a.mul b) (fun s => μ s.1 * ν s.2) (IsCoreArithmeticEqPred2892 a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have key : x = IsCoreArithmeticEqPred2892 a b φ ψ (s, t) ↔
      (fun v => x (.inl v)) = φ s ∧ (fun v => x (.inr v)) = ψ t :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2)⟩
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

theorem core_arithmetic_eq_lem_3736 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → EuclideanPlaneR2) :
    CoreArithmeticNs882 (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y) (fun _ : M => 1) fun m _ => m := by
  refine core_arithmetic_prop_of_inj_lem_50 (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : CoreArithmeticNs3752) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) : CoreArithmeticNs3752 where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  prop_fld_1054 := Sum.rec a.prop_fld_1054 fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => convexMeasureDef_462 s)
    if x = Sum.rec (φ s) (fun _ => convexMeasureDef_462 s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  polynomial_rings_lt_lem_158 := a.polynomial_rings_lt_lem_158

def IsCoreArithmeticPropPred72 (a : CoreArithmeticNs3752) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) (s : S) :
    ∀ v, (ext a μ φ convexMeasureDef_462 q).X v := Sum.rec (φ s) fun _ => convexMeasureDef_462 s

theorem core_arithmetic_eq_lem_11440 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) : CoreArithmeticNs882 (ext a μ φ convexMeasureDef_462 q) μ (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) :=
  fun _ => rfl

theorem core_arithmetic_eq_lem_1140 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) (s : S) :
    (ext a μ φ convexMeasureDef_462 q).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q s) = a.witt_subspace_eq_lem_40 (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.polynomial_rings_lt_lem_158 = _
  rw [Fintype.sum_sum_type]
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, ext, IsCoreArithmeticPropPred72]

theorem CoreArithmeticNs3734.ext {p : EuclideanPlaneR2} {N : Type} {l : S → N} (h : CoreArithmeticNs3734 a φ p l) (convexMeasureDef_462 : S → M)
    (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs3734 (ext a μ φ convexMeasureDef_462 q) (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) p l :=
  fun s s' hs => h s s' fun v core_arithmetic_eq_lem_15176 => hs (.inl v) core_arithmetic_eq_lem_15176

theorem core_arithmetic_prop_lem_2020 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) (p : Q) :
    CoreArithmeticNs3734 (ext a μ φ convexMeasureDef_462 q) (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) (q p) convexMeasureDef_462 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem core_arithmetic_eq_lem_17594 (v : a.V) : CoreArithmeticNs3734 a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem CoreArithmeticNs3734.mono {p : EuclideanPlaneR2} {N N' : Type} {l : S → N} {l' : S → N'} (h : CoreArithmeticNs3734 a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : CoreArithmeticNs3734 a φ p l' :=
  fun s s' hs => hl s s' (h s s' hs)

def IsCoreArithmeticPropPred80 (a : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (s : S) :
    ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem CoreArithmeticNs882.IsTensorLiouvillePropPred4 (h : CoreArithmeticNs882 a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs882 (a.IsTensorLiouvillePropPred4 v₀ c q) μ (IsCoreArithmeticPropPred80 a φ v₀ c q) := by
  classical
  intro z
  dsimp only [CoreArithmeticNs3752.IsTensorLiouvillePropPred4]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext fun v => ?_, fun e => ?_⟩ rfl rfl
    · cases v with
      | inl v => exact congrFun e v
      | inr p => rw [hz p]; exact congrArg c (congrFun e v₀)
    · subst e
      rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem sum_eq_lem_1594 (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (s : S) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred80 a φ v₀ c q s) = a.witt_subspace_eq_lem_40 (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.polynomial_rings_lt_lem_158 = _
  rw [Fintype.sum_sum_type]
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.IsTensorLiouvillePropPred4, IsCoreArithmeticPropPred80]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
