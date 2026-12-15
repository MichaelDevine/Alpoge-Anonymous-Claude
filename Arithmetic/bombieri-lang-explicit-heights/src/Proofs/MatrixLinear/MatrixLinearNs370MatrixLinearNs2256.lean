module

public import Proofs.ConvexMeasure.MatrixLinearNs370Det2
import Proofs.CoreArithmetic.CoreArithmeticNs2812CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs2812CoreArithmetic774

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure MatrixLinearNs2256 (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  sum_mem_fld_6 : ∀ α, (ρ (detDef_2 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  sum_mem_fld_2 : ∀ β, (ρ (detDef_8 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  sum_mem_fld : ∀ t : Kˣ, (ρ (detDef_24 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def IsSubmoduleNeZeroPred4 (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def cont_eventually_lem_24 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, IsSubmoduleNeZeroPred4 s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def MatrixLinearNs1646 (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem submodule_iff_lem_48 {s : OnePoint K} {r : RatFunc K} : IsSubmoduleNeZeroPred4 s r ↔ r ∈ CoreArithmeticNs2812.matrixDef_8 s := CoreArithmeticNs2812.core_arithmetic_iff_lem_134.symm
private theorem matrix_linear_mem_of_submodule_lem_130 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ CoreArithmeticNs2812.matrixDef_8 s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ cont_eventually_lem_24 s S := Submodule.subset_span ⟨r, x, submodule_iff_lem_48.2 hr, hx, rfl⟩
private theorem matrix_linear_mem_of_submodule_lem_126 {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ cont_eventually_lem_24 s S) : CoreArithmeticNs2812.sumDef_16 (RatFunc K) f w ∈ CoreArithmeticNs2812.matrixDef_8 s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [CoreArithmeticNs2812.polynomial_rings_eq_zero_lem_58]
    exact CoreArithmeticNs2812.core_arithmetic_mem_lem_748 _ (submodule_iff_lem_48.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact CoreArithmeticNs2812.core_arithmetic_mem_lem_748 _ ha
theorem MatrixLinearNs1646.convex_measure_mem_lem_14 {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : MatrixLinearNs1646 c w x) (h' : MatrixLinearNs1646 c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (CoreArithmeticNs2812.sumDef_16 (RatFunc K) f) e
  simp only [map_add, map_smul, CoreArithmeticNs2812.polynomial_rings_eq_zero_lem_58, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine CoreArithmeticNs2812.core_arithmetic_eq_zero_lem_454 (c := c) (sub_mem (matrix_linear_mem_of_submodule_lem_126 f hu') (matrix_linear_mem_of_submodule_lem_126 f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def MatrixLinearNs2256.CoreArithmeticNs50 {n : ℕ} (R : MatrixLinearNs2256 K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem matrix_linear_mem_of_submodule_lem_106 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ CoreArithmeticNs2812.matrixDef_8 s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ cont_eventually_lem_24 s S) :
    r • T.baseChange (RatFunc K) w ∈ cont_eventually_lem_24 s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact matrix_linear_mem_of_submodule_lem_130 (mul_mem hr (submodule_iff_lem_48.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem sum_mem_of_submodule_lem_10 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ CoreArithmeticNs2812.matrixDef_8 s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ cont_eventually_lem_24 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ cont_eventually_lem_24 s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => matrix_linear_mem_of_submodule_lem_106 (pow_mem hr l) (hT l) hw
private theorem MatrixLinearNs1646.mvpoly_poly_eq_lem_20 (c : K) : MatrixLinearNs1646 c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem MatrixLinearNs1646.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : MatrixLinearNs1646 c w x) (h' : MatrixLinearNs1646 c w' x') :
    MatrixLinearNs1646 c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem MatrixLinearNs1646.matrix_linear_prop_lem_1890 {c : K} (r : CoreArithmeticNs2812.matrixDef_8 (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : MatrixLinearNs1646 c w x) :
    MatrixLinearNs1646 c (r.1 • T.baseChange (RatFunc K) w) (CoreArithmeticNs2812.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := CoreArithmeticNs2812.core_arithmetic_exists_lem_1138 r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (matrix_linear_mem_of_submodule_lem_130 hr' trivial) (matrix_linear_mem_of_submodule_lem_106 r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (CoreArithmeticNs2812.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem MatrixLinearNs1646.core_arithmetic_eq_lem_24118 {c : K} (r : CoreArithmeticNs2812.matrixDef_8 (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : MatrixLinearNs1646 c w x) :
    MatrixLinearNs1646 c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, CoreArithmeticNs2812.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using MatrixLinearNs1646.mvpoly_poly_eq_lem_20 c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.matrix_linear_prop_lem_1890 (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem matrix_linear_prop_lem_1842 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (detDef_2 a)) (hu : ∀ a, p (detDef_8 a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : detDef_2 (0 : A) = 1 := by simpa using CoreArithmeticNs2812.core_arithmetic_eq_lem_21118 (0 : A) 0
  have h₀' : detDef_8 (0 : A) = 1 := by simpa using CoreArithmeticNs2812.core_arithmetic_eq_lem_9800 (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (detDef_2 (A := A)) ∪ Set.range detDef_8) := by
    rw [convex_measure_prop_lem_494]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := detDef_2 (-a)) (by rw [← CoreArithmeticNs2812.core_arithmetic_eq_lem_21118, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := detDef_8 (-a)) (by rw [← CoreArithmeticNs2812.core_arithmetic_eq_lem_9800, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem convex_measure_prop_lem_20 {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, IsSubmoduleNeZeroPred4 s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (CoreArithmeticNs2812.matrixDef_8 s), SpecialLinearGroup.map (CoreArithmeticNs2812.matrixDef_8 s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, submodule_iff_lem_48.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (CoreArithmeticNs2812.matrixDef_8 s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def MatrixLinearNs2256.rep {n : ℕ} (R : MatrixLinearNs2256 K W n) : CoreArithmeticNs2812.CoreArithmeticNs42 K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (detDef_2 a), fun a b => by rw [CoreArithmeticNs2812.core_arithmetic_eq_lem_21118, map_mul], R.sum_mem_fld_6⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (detDef_8 a), fun a b => by rw [CoreArithmeticNs2812.core_arithmetic_eq_lem_9800, map_mul], R.sum_mem_fld_2⟩
  prop_fld_174 _ := rfl
  prop_fld_652 _ := rfl
private theorem MatrixLinearNs2256.matrix_linear_prop_of_sum_lem_92 [Infinite K] {n : ℕ} (R : MatrixLinearNs2256 K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (detDef_2 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (detDef_8 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (detDef_24 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, core_arithmetic_eq_lem_15176, hd, hc⟩ := R.rep.polynomial_rings_exists_lem_518 F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have h_lt_hyp_82 : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [h_lt_hyp_82, hc, CoreArithmeticNs2812.core_arithmetic_eq_lem_22354, hΘ, one_smul]; rfl
  · rw [h_lt_hyp_82, hu, CoreArithmeticNs2812.CoreArithmeticNs496.core_arithmetic_eq_lem_3768, CoreArithmeticNs2812.CoreArithmeticNs496.sumDef_340, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_lt_hyp_82, core_arithmetic_eq_lem_15176, CoreArithmeticNs2812.CoreArithmeticNs496.core_arithmetic_eq_lem_3768, CoreArithmeticNs2812.CoreArithmeticNs496.sumDef_340, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [h_lt_hyp_82, hd, R.rep.sum_mem_lem_888 _ (fun i => -2 * i - 1) R.π R.sum_mem_fld, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem MatrixLinearNs2256.polynomial_rings_exists_lem_518 [Infinite K] {n : ℕ} (R : MatrixLinearNs2256 K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (detDef_8 β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (detDef_24 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, IsSubmoduleNeZeroPred4 s (g i j)) → ∀ S, R.CoreArithmeticNs50 S →
        ∀ w ∈ cont_eventually_lem_24 s S, (ϱ g).1 w ∈ cont_eventually_lem_24 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, IsSubmoduleNeZeroPred4 (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, MatrixLinearNs1646 c w x → MatrixLinearNs1646 c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, core_arithmetic_eq_lem_15176, hd⟩ := R.matrix_linear_prop_of_sum_lem_92 (RatFunc K)
  refine ⟨ϱ, hc, core_arithmetic_eq_lem_15176, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := convex_measure_prop_lem_20 g hg
    clear hg
    induction g using matrix_linear_prop_lem_1842 with
    | hl a =>
      intro w hw
      rw [CoreArithmeticNs2812.matrix_lt_lem_80, hu]
      exact sum_mem_of_submodule_lem_10 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [CoreArithmeticNs2812.matrix_lt_lem_94, core_arithmetic_eq_lem_15176]
      exact sum_mem_of_submodule_lem_10 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := convex_measure_prop_lem_20 g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (CoreArithmeticNs2812.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using matrix_linear_prop_lem_1842 with
    | hl a =>
      intro w x hw
      rw [CoreArithmeticNs2812.matrix_lt_lem_80, CoreArithmeticNs2812.matrix_lt_lem_80, hu, R.sum_mem_fld_6]
      exact hw.core_arithmetic_eq_lem_24118 a _ _
    | hu a =>
      intro w x hw
      rw [CoreArithmeticNs2812.matrix_lt_lem_94, CoreArithmeticNs2812.matrix_lt_lem_94, core_arithmetic_eq_lem_15176, R.sum_mem_fld_2]
      exact hw.core_arithmetic_eq_lem_24118 a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end PlacedTensorLiouville.MatrixLinearNs370
