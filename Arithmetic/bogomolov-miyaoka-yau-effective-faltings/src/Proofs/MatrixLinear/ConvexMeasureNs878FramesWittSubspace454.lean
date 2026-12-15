module

public import Proofs.ConvexMeasure.ConvexMeasureNs878CoreArithmetic2466

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def wittSubspaceDef_454 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : MatrixLinearNs806 p j :=
  let t : IsSubmoduleIffPred42 p j →ₗ[ZMod (p ^ (j + 1))] IsSubmoduleIffPred42 p j :=
    (Finsupp.lapply a).smulRight (convexMeasureDef_40 b) + (Finsupp.lapply c).smulRight (convexMeasureDef_40 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem matrix_linear_eq_lem_2866 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : IsSubmoduleIffPred42 p j) :
    (wittSubspaceDef_454 p j h).1 x = x + (x a • convexMeasureDef_40 b + x c • convexMeasureDef_40 d) := rfl
def matrixLinearDef_956 (p j a b : ℕ) : MatrixLinearNs806 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem matrix_linear_exists_lem_1338 (a b l : ℕ) : (matrixLinearDef_956 p j a b).1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap a b l) := by simp [matrixLinearDef_956]

def matrixLinearDef_408 (p j i : ℕ) : MatrixLinearNs806 p j := wittSubspaceDef_454 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def matrixLinearDef_762 (p j i : ℕ) : MatrixLinearNs806 p j := wittSubspaceDef_454 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def matrixLinearDef_1612 (p j i : ℕ) : MatrixLinearNs806 p j := matrixLinearDef_956 p j 0 (2 * i + 2) * matrixLinearDef_956 p j 1 (2 * i + 3)

theorem matrix_linear_ne_lem_118 (g h : MatrixLinearNs806 p j) (l : ℕ) : matrix_linear_exists_lem (g * h) l = g.1 (matrix_linear_exists_lem h l) := rfl
theorem matrix_linear_ne_lem_46 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_408 p j i) (2 * i + 2) = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧
    matrix_linear_exists_lem (matrixLinearDef_408 p j i) (2 * i + 3) = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → matrix_linear_exists_lem (matrixLinearDef_408 p j i) l = convexMeasureDef_40 l :=
  ⟨by rw [add_comm (convexMeasureDef_40 0)]; simp [matrixLinearDef_408, matrix_linear_eq_lem_2866], by rw [add_comm (convexMeasureDef_40 1)]; simp [matrixLinearDef_408, matrix_linear_eq_lem_2866], fun l h h' => by
    simp [matrixLinearDef_408, matrix_linear_eq_lem_2866, h.symm, h'.symm]⟩
theorem matrix_linear_ne_zero_lem_718 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_762 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧ matrix_linear_exists_lem (matrixLinearDef_762 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → matrix_linear_exists_lem (matrixLinearDef_762 p j i) l = convexMeasureDef_40 l :=
  ⟨by simp [matrixLinearDef_762, matrix_linear_eq_lem_2866], by simp [matrixLinearDef_762, matrix_linear_eq_lem_2866], fun l h h' => by
    simp [matrixLinearDef_762, matrix_linear_eq_lem_2866, h.symm, h'.symm]⟩
theorem matrix_linear_ne_zero_lem_150 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 (2 * i + 2) ∧ matrix_linear_exists_lem (matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 (2 * i + 3) ∧
    matrix_linear_exists_lem (matrixLinearDef_1612 p j i) (2 * i + 2) = convexMeasureDef_40 0 ∧ matrix_linear_exists_lem (matrixLinearDef_1612 p j i) (2 * i + 3) = convexMeasureDef_40 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → matrix_linear_exists_lem (matrixLinearDef_1612 p j i) l = convexMeasureDef_40 l := by
  simp +contextual [matrixLinearDef_1612, matrix_linear_ne_lem_118, matrix_linear_exists_lem_1338, Equiv.swap_apply_def]
end Frames

theorem matrix_linear_eq_lem_8320 (g : MatrixLinearNs806 p j) (a : IsSubmoduleIffPred42 p j) : convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 g) (artinGaloisDef_1418 a) = artinGaloisDef_1418 (g.1 a) := zmod_le_lem_22 convexMeasureDef_470 (prime_zmod_le_lem_6 p j) g a
def matrixLinearDef_534 (g : MatrixLinearNs806 p j) (a b : ℕ) : WittSubspaceNs122 := ⟨rho _ convexMeasureDef_470 g, IsPrimeIffPred4 p j a b⟩
theorem matrix_linear_ne_lem_56 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) : (matrixLinearDef_534 g a b).Is (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) := by
  rw [WittSubspaceNs122.Is, ← matrix_linear_eq_lem_8320, ← matrix_linear_eq_lem_8320]
  exact (convex_measure_eq_lem_5010 (rho _ convexMeasureDef_470 g) (coreArithmeticDef_2466 p j a b)).trans (congrArg _ (prime_disjoint_ne_lem_2 h).is)
theorem matrix_linear_eq_lem_11472 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) :
    (matrixLinearDef_534 g a b).mvpoly_poly_eq_lem_14 W = (convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g b).mvpoly_poly_eq_lem_14 W :=
  (convex_measure_prop_of_disjoint_lem_22 (rho _ convexMeasureDef_470 g) (by simpa [prime_iff_lem_12] using h)).coreArithmeticDef_324.2.1
theorem matrix_linear_eq_lem_14012 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) := by
  rw [← matrix_linear_eq_lem_8320, ← matrix_linear_eq_lem_8320]
  exact (prime_disjoint_ne_lem_2 h).deriv_norm_eventually_lem.convex_measure_eq_lem_1760 _

theorem matrix_linear_eq_lem_5982 (i : ℕ) : (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).mvpoly_poly_eq_lem_14 W = convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3) := by
  have core_arithmetic_eq_lem_22754 : Renaming (rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i)).1 (IsPrimeIffPred4 p j 0 1 ∪ IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) := by
    refine (supp_eq_of_zmod_lem convexMeasureDef_470 (prime_zmod_le_lem_6 p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (matrix_linear_ne_lem_46 i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (g₂ := convexMeasureDef_40 (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j)) (g₂ := convexMeasureDef_40 (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (matrix_linear_ne_lem_46 i).1] at s₁
    rw [← (matrix_linear_ne_lem_46 i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [IsPrimeIffPred4]
    · simp [IsPrimeIffPred4]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [IsPrimeIffPred4, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [IsPrimeIffPred4, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (convex_measure_prop_of_disjoint_lem_22 (rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i))
    (disjoint_eq_lem_14 (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).coreArithmeticDef_324 (W := W)
  rw [matrixLinearDef_534, s.2.2, ← matrixLinearDef_534, (matrix_linear_ne_lem_56 _ (by omega)).top,
    WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨_, _⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 _) core_arithmetic_eq_lem_22754.convex_measure_eq_lem_6970.2,
    disjoint_eq_lem_66, (matrix_linear_ne_lem_46 i).1, (matrix_linear_ne_lem_46 i).2.1, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160]
  rfl
theorem matrix_linear_eq_lem_11112 (i : ℕ) : (matrixLinearDef_534 (matrixLinearDef_408 p j i) 0 1).Is (coreArithmeticDef_2466 p j 0 1) := by
  have := matrix_linear_ne_lem_56 (matrixLinearDef_408 p j i) zero_ne_one
  rwa [(matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega), (matrix_linear_ne_lem_46 i).2.2 1 (by omega) (by omega)] at this

theorem combinatorics_graph_iff_lem_426 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : towerBound) : artinGaloisDef_50 q l x = artinGaloisDef_50 q l y ↔ x (val_iff_lem_8 q l) = y (val_iff_lem_8 q l) := by
  have : Setoid.ker (artinGaloisDef_50 q l) x y ↔ coreArithmeticDef_826 {val_iff_lem_8 q l} x y := by rw [convex_measure_lt_lem_230 hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem matrix_linear_eq_lem_9986 {g : MatrixLinearNs806 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : matrix_linear_exists_lem g m = convexMeasureDef_40 0) (h₁ : matrix_linear_exists_lem g m' = convexMeasureDef_40 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → matrix_linear_exists_lem g l = convexMeasureDef_40 l) : (matrixLinearDef_534 g 0 1).polynomial_rings_iff_lem_290 = IsTensorLiouvilleLtPred (IsPrimeIffPred4 p j m m') := by
  obtain ⟨d, hd⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  have core_arithmetic_eq_lem_22754 := (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 (prime_zmod_le_lem_6 p j) hd).core_arithmetic_eq_lem_90
  ext x y
  have named : ∀ l l', matrix_linear_exists_lem g l = convexMeasureDef_40 l' → ((rho _ convexMeasureDef_470 g).1.symm x (coreArithmeticDef_1968 p j l) = (rho _ convexMeasureDef_470 g).1.symm y (coreArithmeticDef_1968 p j l) ↔
      x (coreArithmeticDef_1968 p j l') = y (coreArithmeticDef_1968 p j l')) := fun l l' e => by
    rw [← combinatorics_graph_iff_lem_426 (prime_zmod_le_lem_6 p j), ← combinatorics_graph_iff_lem_426 (prime_zmod_le_lem_6 p j), ← convex_measure_eq_lem_748, ← convex_measure_eq_lem_748]
    have := matrix_linear_eq_lem_8320 g (convexMeasureDef_40 l)
    rw [show g.1 (convexMeasureDef_40 l) = convexMeasureDef_40 l' from e] at this
    rw [zmodDef_278, zmodDef_278, ← this]
    rfl
  have other : ∀ n, (∀ l, coreArithmeticDef_1968 p j l ≠ n) → ∀ z, (rho _ convexMeasureDef_470 g).1.symm z n = z n := fun n hn z =>
    congrFun (core_arithmetic_eq_lem_22754.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have log_eventually_lem_8 : ∀ a b n, (∀ l, coreArithmeticDef_1968 p j l ≠ n) → n ∉ IsPrimeIffPred4 p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, coreArithmeticDef_1968 p j l ∉ IsPrimeIffPred4 p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [IsPrimeIffPred4, prime_iff_lem_12]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, coreArithmeticDef_1968 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, log_eventually_lem_8 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, coreArithmeticDef_1968 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, log_eventually_lem_8 m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, coreArithmeticDef_1968 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem matrix_linear_eventually_of_zmod_lem (I : Finset CombinatoricsGraphNs16) : ∃ m, ∀ i ≥ m, Disjoint (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → coreArithmeticDef_1968 p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [IsPrimeIffPred4, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem supp_mem_lem_8 (g : MatrixLinearNs806 p j) (a : ℕ) (θ : ℝ≥0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single a (-(θ : ℝ))) = θ • (convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [ConvexMeasureNs86, core_arithmetic_prop_lem_1546]
  · rw [ConvexMeasureNs86, Finsupp.support_single _ (by simpa using h), convex_measure_eq_lem_1656 (Finset.mem_singleton_self a) (by simp)]
    simp [core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_of_nonpos]

def sumDef_346 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem matrix_linear_ne_lem_140 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : sumDef_346 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [sumDef_346, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem matrix_linear_eq_lem_12558 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : sumDef_346 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev IsMultiplicativeSpectrumPoint (g : MatrixLinearNs806 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' s)
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_7228 {g g' : MatrixLinearNs806 p j} {a b a' b' : ℕ} (h : matrix_linear_exists_lem g a = matrix_linear_exists_lem g' a') (h' : matrix_linear_exists_lem g b = matrix_linear_exists_lem g' b') :
    IsMultiplicativeSpectrumPoint g {a, b} = IsMultiplicativeSpectrumPoint g' {a', b'} := by simp only [IsMultiplicativeSpectrumPoint, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem supp_iff_lem_4 (g : MatrixLinearNs806 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : matrix_linear_exists_lem g l ∈ IsMultiplicativeSpectrumPoint g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_6746 {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, matrix_linear_exists_lem g l ∈ IsMultiplicativeSpectrumPoint g' s') (h' : ∀ l ∈ s', matrix_linear_exists_lem g' l ∈ IsMultiplicativeSpectrumPoint g s) :
    IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def MatrixLinearFramesNs (G : ConvexMeasureNs1340 W j) (g : MatrixLinearNs806 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | MatrixLinearNs606 G g (sumDef_346 s ϱ) x}

theorem MatrixLinearFramesNs.convex_measure_mem_lem_182 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ MatrixLinearFramesNs G g s ϱ) : x ∈ IsAbsExistsPred384 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem matrix_linear_mem_lem_1918 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : MatrixLinearNs606 G g β x) : x ∈ IsAbsExistsPred384 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {g g' : MatrixLinearNs806 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem matrix_linear_mem_lem_2004 (e : IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s') (hx : MatrixLinearNs606 G g (sumDef_346 s ϱ) x) : MatrixLinearNs606 G g' (sumDef_346 s' ϱ) x :=
  hx.congr h hG (matrix_linear_eq_of_submodule_zmod_lem_4 h hG g g' s s' e ϱ _ _ (matrix_linear_ne_lem_140 s ϱ) (matrix_linear_ne_lem_140 s' ϱ))
theorem MatrixLinearFramesNs.coreArithmeticDef_62 (e : IsMultiplicativeSpectrumPoint g s = IsMultiplicativeSpectrumPoint g' s') (hx : x ∈ MatrixLinearFramesNs G g s ϱ) : x ∈ MatrixLinearFramesNs G g' s' ϱ :=
  closure_mono (fun _ hx => matrix_linear_mem_lem_2004 h hG e hx) hx
theorem MatrixLinearFramesNs.move (hx : x ∈ MatrixLinearFramesNs G g s ϱ) (g' : MatrixLinearNs806 p j) : rho _ convexMeasureDef_470 g' • x ∈ MatrixLinearFramesNs G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (rho _ convexMeasureDef_470 g')).continuous hx fun _ hx => hx.move h hG g'
theorem MatrixLinearFramesNs.box (hd : Disjoint s s') (hx : x ∈ MatrixLinearFramesNs G g s ϱ) (hy : y ∈ MatrixLinearFramesNs G g s' ϱ) : x ⊞₂ y ∈ MatrixLinearFramesNs G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) convex_measure_le_of_cont_lem_2 hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, sumDef_346, Finset.sum_union hd]
    exact hx.box h hG hy

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
