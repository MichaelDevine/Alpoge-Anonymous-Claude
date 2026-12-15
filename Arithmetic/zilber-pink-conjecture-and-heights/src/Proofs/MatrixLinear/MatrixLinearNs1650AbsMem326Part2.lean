module
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMemPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart2

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370

theorem Cone.abs_mem_lem_326 {L : Type} [CoreArithmeticExtendNs4 L] (gen : Set (FilteredRingGrading L)) : ConvexMeasureConeNs22 {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.convex_measure_mem_lem_12 {L : Type} [CoreArithmeticExtendNs4 L] {gen 𝒦 : Set (FilteredRingGrading L)} (h : ConvexMeasureConeNs22 𝒦) (sub : gen ⊆ 𝒦)
    {y : FilteredRingGrading L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p m} {d : ℕ}

def MatrixLinearNs364 (g : MatrixLinearNs806 p m) (d : ℕ) : Prop :=
  log_eventually_lem_8 g d = log_eventually_lem_8 1 d ∧ (prod_eq_lem_8 g fun _ : Fin d => m + 1) = low p m d

theorem matrix_linear_eventually_lem_112 (g : MatrixLinearNs806 p m) : ∀ᶠ d in atTop, MatrixLinearNs364 g d :=
  (matrix_linear_eventually_lem_176 g).mono fun _ h => h.2

theorem MatrixLinearNs364.prime_le_lem_8 (submoduleDef_50 : MatrixLinearNs364 g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g l) j ≤ low p m d := by
  rw [← submoduleDef_50.2]
  exact (matrix_linear_le_lem_1470 _ hj).trans (le_iSup (fun k : Fin d => mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem MatrixLinearNs364.submodule_mem_lem_312 (submoduleDef_50 : MatrixLinearNs364 g d) {l : ℕ} (hl : d ≤ l) : convexMeasureDef_40 l ∈ log_eventually_lem_8 g d := by
  rw [submoduleDef_50.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace WittSubspaceNs1120

def IsAbsExistsPred204 (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l))} x}

def forms (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.IsAbsExistsPred204 γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.matrixLinearDef_632 γ lam ι m d}

variable [W.IsDense] (ok : ConvexMeasureSitesNs2 p γ lam)
include ok

theorem matrix_linear_mem_lem_2800 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.IsMatrixLinearExistsPred640 γ ι (prod_eq_lem_8 g j) ∈ S.IsAbsExistsPred204 γ ι g d := by
  rw [S.matrix_linear_exists_lem_846 ok.pf hj, deriv_norm_eq_zero_of_supp_lem]
  exact (Cone.abs_mem_lem_326 _).core_arithmetic_prop_lem_1546 fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem matrix_linear_eq_lem_372 : CoreArithmeticNs488 (S.IsAbsExistsPred204 γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.convex_measure_eq_zero_of_zmod_lem_32 (n := m + 1) (E := fun l : Fin d => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) (matrix_linear_eq_of_zmod_lem_106 g d)
  have le : S.IsAbsExistsPred204 γ ι g d ⊆ ℒ := fun x => Cone.convex_measure_mem_lem_12 ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem matrix_linear_eq_lem_3824 {z : W.M.F} (hz : z ∈ S.IsAbsExistsPred204 γ ι g d) : PolynomialRingsNs74 z := by
  obtain ⟨a, rfl⟩ :=
    S.convex_measure_exists_of_abs_lem (E := fun l : Fin d => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) ok.pf (matrix_linear_eq_of_zmod_lem_106 g d) hz
  exact S.convex_measure_prop_lem_1496 ok.pf (matrix_linear_eq_of_zmod_lem_106 g d) a

theorem matrix_linear_prop_lem_640 (submoduleDef_50 : MatrixLinearNs364 g d) {z : W.M.F} (hz : z ∈ S.IsAbsExistsPred204 γ ι g d) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.IsMatrixLinearExistsPred640 γ ι (low p m d)) (S.matrixLinearDef_632 γ lam ι m d) z := by
  have o := (S.matrix_linear_prop_lem_890 (ι := ι) ok m d).1
  refine o.convex_measure_iff_lem_44.2 (Cone.convex_measure_mem_lem_12 (𝒦 := {z | CoreArithmeticNs3666.ConvexMeasureNs1122 _ _ z})
    ⟨by simp [CoreArithmeticNs3666.ConvexMeasureNs1122], fun c _ h => h.smul c, fun _ h _ h' => ConvexMeasureNs1122.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.matrix_linear_eq_lem_13140 ok.pf (zmod_iff_lem_54 g l) hj]
  exact o.convex_measure_iff_lem_44.1 (S.matrix_linear_prop_lem_1434 ok (submoduleDef_50.prime_le_lem_8 l hj))

theorem matrix_linear_eq_lem_3120 (submoduleDef_50 : MatrixLinearNs364 g d) : CoreArithmeticNs488 (S.forms γ lam ι g d) := by
  have matrix_linear_eq_lem_3368 := (S.matrix_linear_prop_lem_890 (ι := ι) ok m d).1
  exact (S.matrix_linear_eq_lem_372 ok).shift matrix_linear_eq_lem_3368.symm fun x hx =>
    (add_comm _ _).trans (matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 (S.matrix_linear_prop_lem_640 ok submoduleDef_50 hx))

theorem matrix_linear_eq_lem_4974 (submoduleDef_50 : MatrixLinearNs364 g d) {y : W.M.F} (hy : y ∈ S.forms γ lam ι g d) : PolynomialRingsNs74 y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.IsMatrixLinearExistsPred640 γ ι (low p m d) ∈ S.IsAbsExistsPred204 γ ι g d := submoduleDef_50.2 ▸ S.matrix_linear_mem_lem_2800 ok fun _ => le_rfl
  refine convex_measure_prop_lem_510 (S.matrix_linear_prop_lem_890 ok m d).1 (S.matrix_linear_prop_lem_640 ok submoduleDef_50 hz) (fun a a' => ?_) b
  exact S.matrix_linear_eq_lem_3824 ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem matrix_linear_eventually_lem_182 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs30 g N) :
    ∀ᶠ d in atTop, S.IsMatrixLinearExistsPred624 γ lam ι N ∈ S.forms γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_306 g j), matrix_linear_lt_lem_180 hd]
    exact ⟨_, S.matrix_linear_mem_lem_2800 ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [matrix_linear_eventually_lem_112 g, eventually_ge_atTop d₀] with d submoduleDef_50 hd
    rw [matrix_linear_lt_lem_148 hd, S.matrix_linear_eq_lem_10188 ok fun l hl => le_sup_right (a := prod_eq_lem_8 g _) (submoduleDef_50.submodule_mem_lem_312 hl),
      ← submoduleDef_50.2, matrix_linear_eq_lem_7708 (hj' le_rfl)]
    exact ⟨_, S.matrix_linear_mem_lem_2800 ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem matrix_linear_eventually_of_abs_lem {y : W.M.F} (h : Cone (S.IsMatrixLinearExistsPred624 γ lam ι '' {N | MatrixLinearNs30 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.forms γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.matrix_linear_eventually_lem_182 ok hN
  | zero => exact (matrix_linear_eventually_lem_112 g).mono fun d submoduleDef_50 => (S.matrix_linear_eq_lem_3120 ok submoduleDef_50).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', matrix_linear_eventually_lem_112 g] with d a b submoduleDef_50
    exact (S.matrix_linear_eq_lem_3120 ok submoduleDef_50).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, matrix_linear_eventually_lem_112 g] with d a submoduleDef_50
    exact (S.matrix_linear_eq_lem_3120 ok submoduleDef_50).smul c _ a

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
