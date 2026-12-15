module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370

theorem Cone.abs_mem_lem_326 {L : Type} [CoreArithmeticExtendNs4 L] (gen : Set (FilteredRingGrading L)) : ConvexMeasureConeNs22 {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.convex_measure_mem_lem_12 {L : Type} [CoreArithmeticExtendNs4 L] {gen 𝒦 : Set (FilteredRingGrading L)} (h : ConvexMeasureConeNs22 𝒦) (sub : gen ⊆ 𝒦) {y : FilteredRingGrading L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p m} {d : ℕ}

def MatrixLinearNs364 (g : MatrixLinearNs806 p m) (d : ℕ) : Prop := log_eventually_lem_8 g d = log_eventually_lem_8 1 d ∧ (prod_eq_lem_8 g fun _ : Fin d => m + 1) = low p m d

theorem matrix_linear_eventually_lem_112 (g : MatrixLinearNs806 p m) : ∀ᶠ d in atTop, MatrixLinearNs364 g d := (matrix_linear_eventually_lem_176 g).mono fun _ h => h.2

theorem MatrixLinearNs364.prime_le_lem_8 (submoduleDef_50 : MatrixLinearNs364 g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j ≤ low p m d :=
  submoduleDef_50.2 ▸ (matrix_linear_le_lem_1470 _ hj).trans (le_iSup (fun l : Fin d => mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem MatrixLinearNs364.submodule_mem_lem_312 (submoduleDef_50 : MatrixLinearNs364 g d) {l : ℕ} (hl : d ≤ l) : convexMeasureDef_40 l ∈ log_eventually_lem_8 g d :=
  submoduleDef_50.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace WittSubspaceNs1120

def IsAbsExistsPred204 (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l))} x}

def forms (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.IsAbsExistsPred204 γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.matrixLinearDef_632 γ lam ι m d}

variable [W.IsDense] (ok : ConvexMeasureSitesNs2 p γ lam)
include ok

theorem matrix_linear_mem_lem_2800 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.IsMatrixLinearExistsPred640 γ ι (prod_eq_lem_8 g j) ∈ S.IsAbsExistsPred204 γ ι g d := by
  rw [S.matrix_linear_exists_lem_846 ok.pf hj]
  exact (Cone.abs_mem_lem_326 _).core_arithmetic_prop_lem_1546 fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem matrix_linear_eq_lem_372 : CoreArithmeticNs488 (S.IsAbsExistsPred204 γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (matrix_linear_eq_of_zmod_lem_106 (ι := ι) g d)
  refine flat.complexAnalyticDef_118 (Cone.abs_mem_lem_326 _) fun x hx => Cone.convex_measure_mem_lem_12 flat.abs_mem_lem_326 ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem matrix_linear_eq_lem_3824 {z : W.M.F} (hz : z ∈ S.IsAbsExistsPred204 γ ι g d) : PolynomialRingsNs74 z := by
  obtain ⟨a, rfl⟩ := S.convex_measure_exists_of_abs_lem ok.pf (matrix_linear_eq_of_zmod_lem_106 (ι := ι) g d) hz
  exact S.convex_measure_prop_lem_1496 ok.pf (matrix_linear_eq_of_zmod_lem_106 g d) a

theorem matrix_linear_prop_lem_640 (submoduleDef_50 : MatrixLinearNs364 g d) {z : W.M.F} (hz : z ∈ S.IsAbsExistsPred204 γ ι g d) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) z := by
  have o := (S.matrix_linear_prop_lem_890 (ι := ι) ok m d).1
  refine Cone.convex_measure_mem_lem_12 (𝒦 := {z | FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) z})
    ⟨o.convex_measure_iff_lem_44.2 (convex_measure_eq_zero_lem_1000 _ _), fun c _ hx => o.convex_measure_eq_lem_3316 hx c, fun _ hx _ hy => o.convex_measure_eq_lem_6714 hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.matrix_linear_eq_lem_13140 ok.pf (zmod_iff_lem_54 g l) hj]
  exact S.matrix_linear_prop_lem_1434 ok (submoduleDef_50.prime_le_lem_8 l hj)

theorem matrix_linear_eq_lem_3120 (submoduleDef_50 : MatrixLinearNs364 g d) : CoreArithmeticNs488 (S.forms γ lam ι g d) :=
  have o := (S.matrix_linear_prop_lem_890 (ι := ι) ok m d).1.symm
  (S.matrix_linear_eq_lem_372 ok).shift o fun _ hz => o.convex_measure_iff_lem_44.1 (S.matrix_linear_prop_lem_640 ok submoduleDef_50 hz).symm

theorem matrix_linear_eq_lem_4974 (submoduleDef_50 : MatrixLinearNs364 g d) {y : W.M.F} (hy : y ∈ S.forms γ lam ι g d) : PolynomialRingsNs74 y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.IsMatrixLinearExistsPred640 γ ι (low p m d) ∈ S.IsAbsExistsPred204 γ ι g d := submoduleDef_50.2 ▸ S.matrix_linear_mem_lem_2800 ok fun _ => le_rfl
  exact convex_measure_prop_lem_510 (S.matrix_linear_prop_lem_890 ok m d).1 (S.matrix_linear_prop_lem_640 ok submoduleDef_50 hz)
    (fun a c => S.matrix_linear_eq_lem_3824 (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem matrix_linear_eventually_lem_182 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs30 g N) : ∀ᶠ d in atTop, S.IsMatrixLinearExistsPred624 γ lam ι N ∈ S.forms γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [matrix_linear_eventually_lem_112 g, eventually_ge_atTop d₀] with d submoduleDef_50 hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.matrix_linear_mem_lem_2800 ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_306 g j), ← matrix_linear_lt_lem_180 hd, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
  · refine ⟨_, S.matrix_linear_mem_lem_2800 ok (bound _ le_rfl), 1, ?_⟩
    rw [matrix_linear_lt_lem_148 hd, S.matrix_linear_eq_lem_10188 ok fun l hl => Submodule.mem_sup_right (submoduleDef_50.submodule_mem_lem_312 hl), ← submoduleDef_50.2,
      matrix_linear_eq_lem_7708 (bound _ le_rfl), one_smul]

theorem matrix_linear_eventually_of_abs_lem {y : W.M.F} (h : Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.forms γ lam ι g d := by
  have flat := (matrix_linear_eventually_lem_112 g).mono fun d submoduleDef_50 => S.matrix_linear_eq_lem_3120 (ι := ι) ok submoduleDef_50
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.matrix_linear_eventually_lem_182 ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
