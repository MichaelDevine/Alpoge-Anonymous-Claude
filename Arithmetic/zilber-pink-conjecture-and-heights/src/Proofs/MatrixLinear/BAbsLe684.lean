import Proofs.CoreArithmetic.GPrimeStruct62
import Proofs.ConvexMeasure.HeightsCardEventually6Part2
import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.B
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.G
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

theorem abs_le_lem_684 {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem abs_le_lem_758 {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := abs_le_lem_684 l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem matrix_linear_eq_lem_2576 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem abs_le_lem_2264 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_le_lem_682 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  abs_le_lem_2264 (abs_le_lem_2264 hx hy) hz

theorem abs_le_lem_650 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem matrix_linear_le_lem_1890 {α : Type} (l : List α) (c IsMatrixLinearIffPred88 LT : α → ℝ) (A PolynomialRingsNs1684 ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * PolynomialRingsNs1684 ≤ (l.map fun f => c f * (IsMatrixLinearIffPred88 f + LT f)).sum) :
    A * (PolynomialRingsNs1684 / ℓ) ≤ (l.map fun f => c f * (IsMatrixLinearIffPred88 f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (IsMatrixLinearIffPred88 f / ℓ + LT f / ℓ)) = l.map fun f => c f * (IsMatrixLinearIffPred88 f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, matrix_linear_eq_lem_2576, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem abs_le_lem_1632 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem tensor_liouville_le_of_abs_lem_6 {α : Type} (l : List α) (a a' g polynomialRingsDef_206 sqrtDef_2 MvpolyPolyStruct142 SubmoduleStruct50 : α → ℝ) (γ schemesCurvesDef_372 IsSchemesCurvesEqPred226 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |MvpolyPolyStruct142 f - polynomialRingsDef_206 f| ≤ η) (hT : ∀ f ∈ l, |SubmoduleStruct50 f - sqrtDef_2 f| ≤ η)
    (hP1 : ∀ f ∈ l, |MvpolyPolyStruct142 f| ≤ 1) (val_fld_5822 : ∀ f ∈ l, |SubmoduleStruct50 f| ≤ 1) (hK1 : |IsSchemesCurvesEqPred226| ≤ 1) (hK : |IsSchemesCurvesEqPred226 - schemesCurvesDef_372| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * schemesCurvesDef_372 ≤ (l.map fun f => a f * g f * (polynomialRingsDef_206 f + sqrtDef_2 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * IsSchemesCurvesEqPred226 ≤ (l.map fun f => a' f * g f * (MvpolyPolyStruct142 f + SubmoduleStruct50 f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    abs_le_lem_684 l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    abs_le_lem_758 l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have matrix_linear_eq_lem_662 := abs_le_lem_684 l (fun f => a' f * g f * (MvpolyPolyStruct142 f + SubmoduleStruct50 f)) (fun f => a f * g f * (polynomialRingsDef_206 f + sqrtDef_2 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have complexAnalyticDef_42 : a' f * g f * (MvpolyPolyStruct142 f + SubmoduleStruct50 f) - a f * g f * (polynomialRingsDef_206 f + sqrtDef_2 f) =
          (a' f - a f) * g f * (MvpolyPolyStruct142 f + SubmoduleStruct50 f) + a f * g f * ((MvpolyPolyStruct142 f - polynomialRingsDef_206 f) + (SubmoduleStruct50 f - sqrtDef_2 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have matrix_linear_eq_lem_2406 : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |MvpolyPolyStruct142 f + SubmoduleStruct50 f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, val_fld_5822 f hf])
      have hd : |(MvpolyPolyStruct142 f - polynomialRingsDef_206 f) + (SubmoduleStruct50 f - sqrtDef_2 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [complexAnalyticDef_42]
      exact (abs_add_le _ _).trans (add_le_add (abs_le_lem_682 (ha' f hf) hg' hs) (abs_le_lem_682 matrix_linear_eq_lem_2406 hg' hd))
  have core_arithmetic_eq_lem_6530 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * IsSchemesCurvesEqPred226| ≤ l.length * (ε * k) * 1 :=
    abs_le_lem_2264 e1 hK1
  have h_abs_hyp_12 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have core_arithmetic_eq_lem_1168 := abs_le_lem_2264 h_abs_hyp_12 hK
  have h_eq_hyp_1342 : ((l.map fun f => a' f * g f).sum - γ) * IsSchemesCurvesEqPred226 - ((l.map fun f => a f * g f).sum - γ) * schemesCurvesDef_372 =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * IsSchemesCurvesEqPred226 +
        ((l.map fun f => a f * g f).sum - γ) * (IsSchemesCurvesEqPred226 - schemesCurvesDef_372) := by ring
  rw [abs_le] at core_arithmetic_eq_lem_6530 core_arithmetic_eq_lem_1168 matrix_linear_eq_lem_662
  nlinarith [core_arithmetic_eq_lem_6530.1, core_arithmetic_eq_lem_6530.2, core_arithmetic_eq_lem_1168.1, core_arithmetic_eq_lem_1168.2, matrix_linear_eq_lem_662.1, matrix_linear_eq_lem_662.2]

def tendstoDef_2 (J : ℕ → ℝ) (matrix_eq_zero_lem_168 : Tendsto J atTop atTop) (n : ℕ) : ConvexMeasureNs2052 :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, matrix_eq_zero_lem_168, n⟩

def IsTendstoEventuallyPred8 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → convexMeasureDef_58 := fun v l i => y i v l

theorem tendsto_le_lem_34 {R : ConvexMeasureNs2052} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) ∧ b ≤ R.matrix_linear_le_lem_4 z ∧ R.matrix_linear_le_lem_4 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R)).eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
    exact ⟨(le_div_iff₀ matrix_eq_zero_lem_168).2 hi.1, (div_le_iff₀ matrix_eq_zero_lem_168).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) :=
    ConvexMeasureNs2052.tendsto_prop_of_abs_lem (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem matrix_linear_eq_zero_lem_756 {R : ConvexMeasureNs2052} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (matrix_eq_zero_lem_168 : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.matrix_linear_le_lem_4 z = 0 := by
  unfold ConvexMeasureNs2052.matrix_linear_le_lem_4
  refine ConvexMeasureNs2052.artin_galois_eventually_lem_6 ?_
  have val_fld_4958 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [val_fld_4958] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (matrix_eq_zero_lem_168 i))
  · filter_upwards [val_fld_4958] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (matrix_eq_zero_lem_168 i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem exp_abs_le_lem_24 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (artinGaloisDef x) := by
  rw [artinGaloisDef, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem matrix_linear_eq_lem_11042 {R : ConvexMeasureNs2052} (u : convexMeasureDef_58) (C : ℝ) (h : ∀ i, artinGaloisDef (u i) ≤ C * R.J i) : R.ConvexMeasureNs88 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (exp_abs_le_lem_24 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_eq_lem_202 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = artinGaloisDef x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h_eq_hyp_8490 : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h_eq_hyp_8490
  rw [h1, artinGaloisDef, abs_of_pos (by linarith), max_eq_right h2]

theorem abs_le_of_prime_lem_12 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : |IsConvexMeasureLePred102 p dep N y x x'| ≤ 1 := by
  unfold IsConvexMeasureLePred102
  generalize x.eval (submoduleAbsDef_8 p dep N y) = A
  generalize x'.eval (submoduleAbsDef_8 p dep N y) = B
  have h1 : Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) B ≤ Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h_eq_hyp_8490 := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) B)
  rw [abs_le, MatrixLinearNs1650.finrankSubmoduleDef_6]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem matrix_linear_eventually_lem_20 {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem matrix_linear_eq_lem_9462 {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def absDef_100 (T : WittSubspaceNs848) : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem matrix_linear_mem_lem_212 {T : WittSubspaceNs848} {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ absDef_100 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem matrix_linear_mem_lem_2252 {T : WittSubspaceNs848} {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ absDef_100 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem matrix_linear_mem_lem_1440 {T : WittSubspaceNs848} {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t r.z {f.ϖ} r.θ)) ∈ absDef_100 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem matrix_linear_le_lem_544 {T : WittSubspaceNs848} (hT : T.MatrixLinearNs126) {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem matrix_linear_mem_lem_618 {T : WittSubspaceNs848} (hT : T.MatrixLinearNs126) :
    ∀ q ∈ absDef_100 T, q.1.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) ∧ q.2.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((matrix_linear_le_lem_544 hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section PolynomialRingsNs1702
variable {T : WittSubspaceNs848} (hT : T.MatrixLinearNs126) {J : ℕ → ℝ} (matrix_eq_zero_lem_168 : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem matrix_linear_le_lem_998 (i : ℕ) (v : T.V) (l : T.ι) : artinGaloisDef (y i v l) ≤ 2 * J i := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have h_lt_hyp_1466 : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have schemes_curves_mem_lem_272 : (0 : ℝ) < 1 / T.k := one_div_pos.2 core_arithmetic_exists_lem_758
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1466)

theorem matrix_linear_lt_lem_76 (v : T.V) : MatrixLinearNs106 (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) T.τ (IsTendstoEventuallyPred8 y v) := by
  intro l
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have schemes_curves_mem_lem_272 : (0 : ℝ) < 1 / T.k := one_div_pos.2 core_arithmetic_exists_lem_758
  refine ⟨matrix_linear_eq_lem_11042 _ 2 fun i => matrix_linear_le_lem_998 hT hV i v l, ?_⟩
  have := (tendsto_le_lem_34 (R := tendstoDef_2 J matrix_eq_zero_lem_168 T.n) (z := fun i => artinGaloisDef (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem log_eq_zero_lem_30 (v : T.V) (core_arithmetic_eq_lem_15176 : v ∈ T.small) : G.IsLogAbsZmodEqZeroPred (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) (IsTendstoEventuallyPred8 y v) := fun l =>
  ⟨matrix_linear_eq_lem_11042 _ 2 fun i => matrix_linear_le_lem_998 hT hV i v l,
    matrix_linear_eq_zero_lem_756 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v core_arithmetic_eq_lem_15176 l) fun i => (hV i).1⟩

theorem matrix_linear_eq_zero_lem_1476 : IsTendstoEventuallyPred8 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem matrix_linear_eq_zero_lem_1162 {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ IsTendstoEventuallyPred8 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem matrix_linear_lt_lem_322 {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.norm_lt_of_prime_lem r hr).1 f hf).1

theorem tendsto_le_lem_14 {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => artinGaloisDef (y i r.z f.ϖ) / J i) ((tendstoDef_2 J matrix_eq_zero_lem_168 T.n).U : Filter ℕ)
        (𝓝 ((CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n))) ∧
      1 / (T.k : ℝ) ≤ (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) ∧
      (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) = (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).matrix_linear_le_lem_4 fun i => artinGaloisDef (y i r.z f.ϖ) := by
    unfold CoreArithmeticNs226.depth
    congr 1
    funext i
    exact log_eq_lem_202 (matrix_linear_lt_lem_322 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).J i ≤ artinGaloisDef (y i r.z f.ϖ) ∧
      artinGaloisDef (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.norm_lt_of_prime_lem r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendsto_le_lem_34 (Eventually.of_forall hb) (one_div_pos.2 core_arithmetic_exists_lem_758).le

theorem matrix_linear_prop_lem_864 {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) :
    (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).ConvexMeasureSitesNs2 (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := matrix_linear_lt_lem_322 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.norm_lt_of_prime_lem r hr).1 f hf
    by_contra hlt
    have h_eq_hyp_8490 : y i r.z f.ϖ = 1 := by omega
    rw [h_eq_hyp_8490] at h1
    have e1 : artinGaloisDef 1 = 0 := by simp [artinGaloisDef]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) core_arithmetic_exists_lem_758
    linarith
  · refine matrix_linear_eq_lem_11042 _ 2 fun i => ?_
    show artinGaloisDef (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (matrix_linear_lt_lem_322 hT hV hr hf i).le]
    exact matrix_linear_le_lem_998 hT hV i _ _

theorem matrix_linear_eq_lem_1534 {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).ArtinGaloisNs2326 (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) (.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f'.ϖ))) := by
  have h_eq_hyp_6708 := matrix_linear_eq_lem_9462 (fun i => ((hV i).2.norm_lt_of_prime_lem r hr).2)
  refine h_eq_hyp_6708.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((tendstoDef_2 J matrix_eq_zero_lem_168 T.n).U : Filter ℕ), Nat.Coprime (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ i) (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (matrix_linear_lt_lem_322 hT hV hr hf i).le,
    Int.toNat_of_nonneg (matrix_linear_lt_lem_322 hT hV hr hf' i).le]
  exact h i

end PolynomialRingsNs1702

theorem matrix_linear_prop_of_abs_lem_18 {T : WittSubspaceNs848} (hT : T.MatrixLinearNs126) {r : WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏]
    (ev : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → 𝔏) (D : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : ArtinGaloisNs2550 T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ absDef_100 T, |ConvexMeasureNs2062.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (h_eq_hyp_6812 : ((r.pl.map fun f => a f * f.g).sum - r.γ) * ConvexMeasureNs2062.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (ConvexMeasureNs2062.rel (ev r.S) (ev f.P) + ConvexMeasureNs2062.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (h_step_hyp_59250 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have schemes_curves_mem_lem_272 : (0 : ℝ) < 1 / T.k := one_div_pos.2 core_arithmetic_exists_lem_758
  have hδ : 0 < δ := by rw [h_step_hyp_59250]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast abs_le_lem_1632 T.rules (fun r => r.pl.length) r hr
  have h_eq_hyp_3408 := matrix_linear_le_lem_544 hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ absDef_100 T, |D q.1 q.2 - ConvexMeasureNs2062.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => abs_le_lem_650 hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := tensor_liouville_le_of_abs_lem_6 r.pl a a' (fun f => f.g) (fun f => ConvexMeasureNs2062.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => ConvexMeasureNs2062.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((h_eq_hyp_3408.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨schemes_curves_mem_lem_272.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (matrix_linear_mem_lem_2252 hr hf)) (fun f hf => ap _ (matrix_linear_mem_lem_1440 hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (matrix_linear_mem_lem_212 hr)) h_eq_hyp_3408.1 hδ.le hδ.le
    (matrix_linear_le_lem_1890 r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ h_eq_hyp_6812)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [h_step_hyp_59250]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758.le) hδ.le

theorem matrix_linear_lt_lem_244 (X : WittSubspaceNs304) : IsCoreArithmeticEqPred2820 X := by
  intro hL hA hR T hT J y M hV
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have schemes_curves_mem_lem_272 : (0 : ℝ) < 1 / T.k := one_div_pos.2 core_arithmetic_exists_lem_758
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have matrix_eq_zero_lem_168 : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_hyp_59250]; positivity
  obtain ⟨s, hs⟩ := hA (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) T.dep T.τ W T.k (IsTendstoEventuallyPred8 y) (absDef_100 T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (matrix_linear_lt_lem_76 hT matrix_eq_zero_lem_168 hV') (matrix_linear_mem_lem_618 hT) hδ
  have h_sum_eq_hyp_28 := fun r (hr : r ∈ T.rules) => hR (tendstoDef_2 J matrix_eq_zero_lem_168 T.n) T.dep T.τ W s T.k (IsTendstoEventuallyPred8 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (matrix_linear_lt_lem_76 hT matrix_eq_zero_lem_168 hV') (matrix_linear_eq_zero_lem_1476 hT hV') (log_eq_zero_lem_30 hT matrix_eq_zero_lem_168 hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (matrix_linear_eq_zero_lem_1162 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, matrix_linear_lt_lem_322 hT hV' hr hf,
      matrix_linear_prop_lem_864 hT matrix_eq_zero_lem_168 hV' hr hf, lt_of_lt_of_le schemes_curves_mem_lem_272 (tendsto_le_lem_14 hT matrix_eq_zero_lem_168 hV' hr hf).2.1,
      by linarith [(tendsto_le_lem_14 hT matrix_eq_zero_lem_168 hV' hr hf).2.2]⟩) (matrix_linear_eq_lem_1534 hT matrix_eq_zero_lem_168 hV' hr)
  have hU : ∀ᶠ i in ((tendstoDef_2 J matrix_eq_zero_lem_168 T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |artinGaloisDef (y i r.z f.ϖ) / J i - (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n)| ≤ δ := by
    refine matrix_linear_eventually_lem_20 T.rules (P := fun r i => ∀ f ∈ r.pl,
      |artinGaloisDef (y i r.z f.ϖ) / J i - (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n)| ≤ δ) fun r hr => ?_
    refine matrix_linear_eventually_lem_20 r.pl (P := fun f i =>
      |artinGaloisDef (y i r.z f.ϖ) / J i - (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (tendsto_le_lem_14 hT matrix_eq_zero_lem_168 hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have h_step_hyp_17000 := (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).tendsto_eventually_lem_6.eventually hU
  have hnd := (tendstoDef_2 J matrix_eq_zero_lem_168 T.n).convex_measure_eventually_lem_16 M (matrix_linear_eq_lem_11042 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have h_eq_hyp_6070 := (W.matrix_linear_mem_of_mvpoly_poly_lem_134.const_mul_atTop s.convex_measure_le_lem_744).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, h_ne_hyp_88, polynomial_rings_eq_of_mvpoly_poly_lem_560, hbg⟩ := (hs.and (h_step_hyp_17000.and (hnd.and ((W.small s.N).and h_eq_hyp_6070)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans polynomial_rings_eq_of_mvpoly_poly_lem_560)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, h_ne_hyp_88, ?_, by linarith, polynomial_rings_eq_of_mvpoly_poly_lem_560, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact matrix_linear_prop_of_abs_lem_18 hT hr (W.eval s (IsTendstoEventuallyPred8 y)) (IsConvexMeasureLePred102 (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => abs_le_of_prime_lem_12 _ _ _ _ _ _)
    (fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 (IsTendstoEventuallyPred8 y) r.z f.ϖ)).depth (tendstoDef_2 J matrix_eq_zero_lem_168 T.n)) (fun f => artinGaloisDef (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (h_sum_eq_hyp_28 r hr) (fun f hf => hd r hr f hf) (fun f hf => (tendsto_le_lem_14 hT matrix_eq_zero_lem_168 hV' hr hf).2) h_step_hyp_59250 hm

end Arithmetic2.B
