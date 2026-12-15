module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60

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
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (coeff_ne_zero_of_val_lem s))

theorem core_arithmetic_prop_of_inj_lem_50 (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : CoreArithmeticNs882 a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ coeff_ne_zero_of_val_lem => ite_eq_right fun h => coeff_ne_zero_of_val_lem (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem CoreArithmeticNs882.up (h : CoreArithmeticNs882 a μ φ) (c : ℝ) : CoreArithmeticNs882 (a.up c) μ φ := h

theorem CoreArithmeticNs882.tensor_liouville_eq_of_matrix_lem {S' : Type} [Fintype S'] (h : CoreArithmeticNs882 a μ φ) (e : S' ≃ S) : CoreArithmeticNs882 a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem CoreArithmeticNs882.core_arithmetic_prop_of_inj_lem {S' : Type} [Fintype S'] (h : CoreArithmeticNs882 a μ φ) {f : S' → S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : CoreArithmeticNs882 a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem CoreArithmeticNs882.core_arithmetic_eq_zero_lem_800 [IsEmpty S] (h : CoreArithmeticNs882 a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [CoreArithmeticNs3752.ex, this]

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
  have hz := h ((coreArithmeticDef_178 a b φ ψ).p v)
  simp only [coreArithmeticDef_178, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem prod_eq_lem_118 (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (coreArithmeticDef_178 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra coeff_ne_zero_of_val_lem
    exact hx (core_arithmetic_eq_lem_25816 hk fun z => prod_ne_zero_iff.1 coeff_ne_zero_of_val_lem z (mem_univ z))

theorem CoreArithmeticNs882.IsAbsExistsPred156 (ha : CoreArithmeticNs882 a μ φ) (hb : CoreArithmeticNs882 b μ ψ) (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.witt_subspace_eq_lem_40 (φ s) ≤ b.witt_subspace_eq_lem_40 (ψ s)) : a.TensorLiouvilleNs146 b := by
  classical
  refine CoreArithmeticNs3752.CoreArithmeticNs24.IsAbsExistsPred156 ⟨coreArithmeticDef_178 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ coeff_ne_zero_of_val_lem => by rw [ite_eq_right coeff_ne_zero_of_val_lem, mul_zero]) (by simp), prod_eq_lem_118 hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.lin_indep_matrix_det_exists_lem hx'
    rw [core_arithmetic_eq_lem_25816 hk hA]
    exact hw s

theorem CoreArithmeticNs882.combinatorics_graph_le_lem_722 (ha : CoreArithmeticNs882 a μ φ) (hb : CoreArithmeticNs882 b μ ψ) (hk : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.witt_subspace_eq_lem_40 (φ s) ≤ b.witt_subspace_eq_lem_40 (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem]
  exact (ha.IsAbsExistsPred156 (hb.up c) hk fun s => (hw s).trans_eq (core_arithmetic_eq_lem_6570 b c _).symm).combinatorics_graph_le_lem_722 F hG

def IsCoreArithmeticEqPred2892 {S' : Type} (a b : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem CoreArithmeticNs882.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : CoreArithmeticNs882 a μ φ)
    (hb : CoreArithmeticNs882 b ν ψ) : CoreArithmeticNs882 (a.mul b) (fun s => μ s.1 * ν s.2) (IsCoreArithmeticEqPred2892 a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = IsCoreArithmeticEqPred2892 a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 coeff_ne_zero_of_val_lem
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem core_arithmetic_eq_lem_3736 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M] (y : V → EuclideanPlaneR2) :
    CoreArithmeticNs882 (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine core_arithmetic_prop_of_inj_lem_50 (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hx (ite_eq_right fun h => coeff_ne_zero_of_val_lem (h v v₀))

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

theorem core_arithmetic_eq_lem_11440 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) : CoreArithmeticNs882 (ext a μ φ convexMeasureDef_462 q) μ (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) := fun _ => rfl

theorem core_arithmetic_eq_lem_1140 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) (s : S) :
    (ext a μ φ convexMeasureDef_462 q).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q s) = a.witt_subspace_eq_lem_40 (φ s) :=
  congrArg (· + a.polynomial_rings_lt_lem_158) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem CoreArithmeticNs3734.ext {p : EuclideanPlaneR2} {N : Type} {l : S → N} (h : CoreArithmeticNs3734 a φ p l) (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs3734 (ext a μ φ convexMeasureDef_462 q) (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) p l :=
  fun s s' hs => h s s' fun v core_arithmetic_eq_lem_15176 => hs (.inl v) core_arithmetic_eq_lem_15176

theorem core_arithmetic_prop_lem_2020 (convexMeasureDef_462 : S → M) (q : Q → EuclideanPlaneR2) (p : Q) :
    CoreArithmeticNs3734 (ext a μ φ convexMeasureDef_462 q) (IsCoreArithmeticPropPred72 a μ φ convexMeasureDef_462 q) (q p) convexMeasureDef_462 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem core_arithmetic_eq_lem_17594 (v : a.V) : CoreArithmeticNs3734 a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem CoreArithmeticNs3734.mono {p : EuclideanPlaneR2} {N N' : Type} {l : S → N} {l' : S → N'} (h : CoreArithmeticNs3734 a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : CoreArithmeticNs3734 a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def IsCoreArithmeticPropPred80 (a : CoreArithmeticNs3752) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (s : S) :
    ∀ v, (a.IsTensorLiouvillePropPred4 v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem CoreArithmeticNs882.IsTensorLiouvillePropPred4 (h : CoreArithmeticNs882 a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs882 (a.IsTensorLiouvillePropPred4 v₀ c q) μ (IsCoreArithmeticPropPred80 a φ v₀ c q) := fun x => by
  classical
  simp only [CoreArithmeticNs3752.IsTensorLiouvillePropPred4]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem sum_eq_lem_1594 (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlaneR2) (s : S) :
    (a.IsTensorLiouvillePropPred4 v₀ c q).witt_subspace_eq_lem_40 (IsCoreArithmeticPropPred80 a φ v₀ c q s) = a.witt_subspace_eq_lem_40 (φ s) :=
  congrArg (· + a.polynomial_rings_lt_lem_158) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
