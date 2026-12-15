module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleMatrixEqPred24
import Proofs.ConvexMeasure.PlacedTensorLiouvilleValidConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart32
import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsIntegral

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

private theorem convex_measure_eq_lem_5474 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, mid, convex_measure_mem_lem_296 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace ConvexMeasureNs1644
variable (P : ConvexMeasureNs1644) (W : ℕ → ConvexMeasureNs1854) (𝒰 : Ultrafilter ℕ)
theorem convex_measure_exists_lem_418 : ∃ J Δ, P.ConvexMeasureNs2198 W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => tendstoDef_26 𝒰 fun i => P.Δ ℓ (s.convexMeasureDef_724 (W i).MatrixLinearNs98), fun s hs =>
    ⟨(P.convex_measure_eq_lem_2364 P.model.sum_eq_lem_44 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.convex_measure_eq_lem_2364 (P.model.convex_measure_eq_of_prime_lem_4 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem convex_measure_eq_lem_7242 (W : ConvexMeasureNs1854) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (P.F (W.MatrixLinearNs98 x)) (P.F (W.MatrixLinearNs98 x')) = W.schemes_curves_eq_lem_2 (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.convex_measure_eq_lem_3624, W.convex_measure_eq_lem_3624, ConvexMeasureNs1854.schemes_curves_eq_lem_2]
  exact P.convex_measure_eq_lem_6124 (I := I ∪ I') (hI.convex_measure_eq_lem_60 Finset.subset_union_left) (hI'.convex_measure_eq_lem_60 Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem matrix_linear_prop_of_matrix_lem_118 (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((W i).MatrixLinearNs98 x)) (P.F ((W i).MatrixLinearNs98 x'))) atTop
          (𝓝 (∫ z, f z ∂convexMeasureDef_62 p q r)) := by
  have h2 : MemLp id 2 (FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨FilteredRingGrading.convex_measure_eq_lem_2558 _ _, FilteredRingGrading.convex_measure_eq_lem_464 _ _⟩
  have h0 : ∫ z, z ∂FilteredRingGrading.complex_analytic_eq_lem_698 (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx).1]
    nth_rw 2 [(P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx).1]
    rw [← (P.rep.integral_eq_lem_234 convex_measure_eq_lem_7592 P.model hx').1, FilteredRingGrading.integral_eq_lem_418 _ (P.F x'), FilteredRingGrading.integrable_integral_eq_lem_28 (P.F x),
      ← integral_pair (FilteredRingGrading.integrable_eq_lem_210 _ _) (FilteredRingGrading.integrable_eq_lem_126 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.cont_tendsto_le_of_integral_lem _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (FilteredRingGrading.convex_measure_eq_lem_2558 (P.F x) (P.F x')).integrable_sq
    have sq₂ := (FilteredRingGrading.convex_measure_eq_lem_464 (P.F x) (P.F x')).integrable_sq
    have absDef_574 := (FilteredRingGrading.integrable_eq_lem_28 (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub absDef_574
    rw [FilteredRingGrading.integral_eq_lem_174]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ absDef_574, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.convex_measure_eq_lem_7242 _ hx hx', integral_eq_of_cont_lem_6 p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (hl : P.ConvexMeasureNs2198 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : ConvexMeasureNs1854.ConvexMeasureNs1206 W)
include hl h𝒰 hW

private theorem ConvexMeasureNs2198.mvpoly_poly_eq_lem_28 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (ϑ : ℝ) :
    J (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.matrix_linear_prop_of_matrix_lem_118 hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have matrixLinearDef_792 := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [integral_eq_lem_142 hd] at matrixLinearDef_792
  have valid : (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) matrixLinearDef_792
  rw [(W i).convex_measure_eq_lem_4898]
  exact P.rep.convex_measure_eq_of_prime_lem_54 convex_measure_eq_lem_7592 P.model ((W i).convex_measure_eq_lem_5908 hx) ((W i).convex_measure_eq_lem_5908 hx') ϑ

theorem ConvexMeasureNs2198.convex_measure_eq_lem_1852 : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ :=
  have lim : ConvexMeasureValidNs 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { witt_subspace_eq_of_mvpoly_poly_lem_350 := lim.witt_subspace_eq_of_mvpoly_poly_lem_350 P.model.witt_subspace_eq_of_mvpoly_poly_lem_350
    convex_measure_prop_of_prime_lem := lim.convex_measure_prop_of_prime_lem P.model.convex_measure_prop_of_prime_lem fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).convex_measure_prop_lem_224 hs) ((W i).convex_measure_prop_lem_224 hs')
    scale := fun s _ hξ hs => lim.tensorLiouvilleDef_6 P.model s hξ hs
    convex := fun s hs => lim.convex_eq_lem P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.convex_measure_eq_lem_724 convex_measure_eq_lem_7592 P.model hx hx' hc]
      exact hl.mvpoly_poly_eq_lem_28 h𝒰 hW hx hx' ϑ }
variable {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)
include r

private theorem ConvexMeasureNs2198.tendsto_eq_lem_80 {ι : Type} [Fintype ι] (w : ConvexMeasureNs1716 ℚ ({x : ConvexMeasureNs406 CombinatoricsGraphNs16 // x.CombinatoricsGraphNs34} × ℝ) ι) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := P.M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 fun x => P.F ((W i).MatrixLinearNs98 x)))) 𝒰
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (w.eval (convexMeasureDef_612 ConvexMeasureNs406.CombinatoricsGraphNs34 F)))) := by
  refine r.tendsto_eq_lem_80 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) _ ConvexMeasureNs406.CombinatoricsGraphNs34 (fun _ h => h) convex_measure_eq_lem_7592.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).mvpoly_poly_submodule_eq_zero_lem_2, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).convex_measure_prop_lem_224 hs), convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  rfl

private theorem ConvexMeasureNs2198.convex_measure_eq_lem_3596 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') = convexMeasureDef_62 p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.matrix_linear_prop_of_matrix_lem_118 hW hx hx'
  refine ⟨p, q, s, hd, convex_measure_eq_of_cont_tendsto_lem (l := 𝒰)
    (fun i => FilteredRingGrading.complex_analytic_eq_lem_698 (P.F ((W i).MatrixLinearNs98 x)) (P.F ((W i).MatrixLinearNs98 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [FilteredRingGrading.tendsto_eq_lem_66]
    have word := hl.tendsto_eq_lem_80 h𝒰 hW r ((ConvexMeasureNs1716.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [ConvexMeasureNs1716.eval, convexMeasureDef_612] at word
    exact word
  · have submodule_mem_lem_284 : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf submodule_mem_lem_284).mono_left h𝒰

theorem ConvexMeasureNs2198.convex_measure_eq_lem_124 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.convex_measure_eq_lem_3596 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, FilteredRingGrading.integral_eq_lem_174, law, integral_eq_lem_18]
theorem ConvexMeasureNs2198.mvpoly_poly_abs_eq_lem (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) : ∃ p q r, ∀ a b,
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((F x).step a ⊓ (F x').step b) = IsAbsLePred114 p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.convex_measure_eq_lem_3596 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← convex_measure_eq_lem_5330, ← law, FilteredRingGrading.tendsto_eq_lem_66]; rfl⟩
theorem ConvexMeasureNs2198.sum_prod_mem_of_mvpoly_poly_lem : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := convex_measure_mem_lem_282 hS
  obtain ⟨w', rfl, val_fld_6358⟩ := convex_measure_mem_lem_282 hT
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := w.submodule_abs_exists_lem_40 w'
  have step : ∀ i {A : Finset CombinatoricsGraphNs16} (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (a : ℝ), x.CombinatoricsGraphNs34 → x.ConvexMeasureNs1992 A →
      (P.F ((W i).MatrixLinearNs98 x)).step a ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 P.F ((W i).core_arithmetic_le_lem_6 A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).convex_measure_eq_lem_5908 hx, (W i).disjoint_eq_lem_48 hA, rfl⟩
  have lim := hl.tendsto_eq_lem_80 h𝒰 hW r v
  rw [core_arithmetic_eq_lem_15176 M.toCoreArithmeticNs170] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_eq_lem_80 h𝒰 hW r w).mul (hl.tendsto_eq_lem_80 h𝒰 hW r w'))
  rw [core_arithmetic_eq_lem_15176 P.M.toCoreArithmeticNs170]
  exact P.prod _ _ ((W i).disjoint_zmod_eq_lem_2 hd) _ _ (on _ _ _ (step i)) (val_fld_6358 _ _ _ (step i))

private theorem ConvexMeasureNs2198.convex_measure_eq_lem_7478 {y x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hy : y.CombinatoricsGraphNs34) (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.CombinatoricsGraphNs34 → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) hz two_ne_zero,
        ← P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model hz two_ne_zero]
      exact hl.convex_measure_eq_lem_124 h𝒰 hW r hy (convex_measure_eq_lem_7592.scale hz (by norm_num))
  refine convex_measure_eq_lem_1448 ?_ ?_
  · rw [double hx, h, convex_measure_eq_lem_5474, hl.convex_measure_eq_lem_124 h𝒰 hW r hx hx']
  · rw [double hx', h, convex_measure_eq_lem_5090, convex_measure_eq_lem_5474, hl.convex_measure_eq_lem_124 h𝒰 hW r hx hx', dist_comm]

theorem ConvexMeasureNs2198.add (I I' : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.convex_measure_eq_lem_7478 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem ConvexMeasureNs2198.lift (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) :
    F (x.lift ϱ I) = (ϱ • F (ConvexMeasureNs406.F (coreArithmeticDef_826 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.val_eq_zero_of_mvpoly_poly_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438]
  have top : (ConvexMeasureNs406.F (coreArithmeticDef_826 I)).CombinatoricsGraphNs34 := ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩
  rw [← r.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 (hl.convex_measure_eq_lem_1852 h𝒰 hW) top ne]
  refine hl.convex_measure_eq_lem_7478 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (convex_measure_eq_lem_7592.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 P.model top ne, P.lift ϱ I x hx]
theorem ConvexMeasureNs2198.convex_measure_eq_lem_3520 (ϱ : ℝ≥0) (I : Finset CombinatoricsGraphNs16) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.ConvexMeasureNs1992 I) (hx' : x'.ConvexMeasureNs1992 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.convex_measure_eq_lem_124 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.convex_measure_eq_lem_3520 ϱ I x x' hx hx').trans (hl.convex_measure_eq_lem_124 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end ConvexMeasureNs1644

end PlacedTensorLiouville
