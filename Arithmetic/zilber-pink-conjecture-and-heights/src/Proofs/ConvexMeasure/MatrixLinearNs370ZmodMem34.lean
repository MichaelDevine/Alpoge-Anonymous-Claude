module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearNs2146 PolynomialRingsNs232 ConvexMeasureConeNs22 submoduleDef convex_measure_eq_zero_lem_892 sum_mem_lem_820)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_prop_lem_498 sum_eq_zero_lem_60 sum_le_lem_424 zmod_mem_lem_34 linear_recurrence_le_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)}

private theorem zmod_mem_lem_34 (u : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem p : OnePoint (ZMod p) ↪ OnePoint (AlgClosureLoc6 p)) (linear_recurrence_le_lem p u) = u :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective u

private theorem convex_measure_mem_of_zmod_lem_14 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v

section IsMatrixLinearEventuallyPred16

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem convex_measure_mem_lem_246 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    ∀ v ∈ C.map (linear_recurrence_le_lem p), FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := by
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [convex_measure_mem_of_zmod_lem_14]
  exact (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 hn).2 (hk u hu)

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ C, z v = z' v) : zmodDef_6 p C z s = zmodDef_6 p C z' s := by
  unfold zmodDef_6
  exact convex_measure_eq_zero_lem_892 _ _ _ _ _ fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176; rw [zmod_mem_lem_34]; exact h u hu

theorem sum_le_lem_1458 : dist (zmodDef_6 p C z s) (zmodDef_6 p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold zmodDef_6
  refine (sum_eq_zero_lem_60 _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, zmod_mem_lem_34]

theorem sum_eq_zero_lem_144 (u : M.F) : ∑ v ∈ C, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (zmodDef_6 p C z s) u := by
  unfold zmodDef_6
  refine le_of_eq_of_le ?_ (sum_le_lem_424 _ _ _ _ u)
  simp only [Finset.sum_map, zmod_mem_lem_34]

theorem convex_measure_prop_lem_1720 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (zmodDef_6 p C z s) := by
  unfold zmodDef_6
  refine (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 hn).1 (convex_measure_prop_lem_498 _ _ _ _ hn fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [zmod_mem_lem_34]; exact (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 hn).2 (hk u hu)

theorem card_eq_lem_136 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v)) (c : ℝ≥0) :
    zmodDef_6 p C (fun v => z v ⊞₂ c • n) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold zmodDef_6
  have := sum_mem_lem_820 p _ (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s) hn (fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [zmod_mem_lem_34]; exact (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end IsMatrixLinearEventuallyPred16

structure CoreArithmeticNs6 (n₀ n₀' n₁ n₁' : M.F) : Prop where
  prop_fld_1174 : n₀ ⊞₂ n₀' = 0
  prop_fld_1302 : n₁ ⊞₂ n₁' = 0
  keep : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' n₁

def CoreArithmeticNs2660 (n₀ n₀' n₁ n₁' x : M.F) : Prop := CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x ∧ CoreArithmeticNs3666.ConvexMeasureNs1122 n₁ n₁' x

namespace CoreArithmeticNs6

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : CoreArithmeticNs6 n₀ n₀' n₁ n₁')

include T

private theorem convex_measure_eq_lem_7292 (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) (c : ℝ≥0) : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' (x ⊞₂ c • n₁) :=
  ConvexMeasureNs1122.box T.prop_fld_1174 hx (T.keep.smul c)

theorem zmod_mem_lem_10 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨ConvexMeasureNs1122.box T.prop_fld_1174 hx.1 hy.1, ConvexMeasureNs1122.box T.prop_fld_1302 hx.2 hy.2⟩

theorem convex_measure_prop_of_zmod_lem_282 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (z v)) (s) : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (zmodDef_6 p C z s) := by
  exact ⟨convex_measure_prop_lem_1720 C s T.prop_fld_1174 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).1, convex_measure_prop_lem_1720 C s T.prop_fld_1302 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).2⟩

theorem shift (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (c • n₀), (ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) (hx.abs_eq_lem_10 c) ((T.keep.smul c).abs_eq_lem_10 c)).symm]

theorem convex_measure_eq_lem_18 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (ConvexMeasureNs1122.box T.prop_fld_1174 hx.1 hy.1), T.shift hy.1, ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c)
    (hy.2.abs_eq_lem_10 c), ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) (hx.1.abs_eq_lem_10 c)
    ((ConvexMeasureNs1122.box T.prop_fld_1174 hy.1 (T.keep.smul c)).abs_eq_lem_10 c)]

theorem convex_measure_eq_lem_7224 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) ((ConvexMeasureNs1122.box T.prop_fld_1174 hx.1 (T.keep.smul c)).abs_eq_lem_10 c)
    ((ConvexMeasureNs1122.box T.prop_fld_1174 hy.1 (T.keep.smul c)).abs_eq_lem_10 c), ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c)
    (hy.2.abs_eq_lem_10 c)]

theorem convex_measure_eq_lem_5384 (hx : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' x) (hy : CoreArithmeticNs2660 n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (ConvexMeasureNs1122.box T.prop_fld_1174 hx.1 hy.1), convex_measure_eq_lem_5090 (c • n₀) x, convex_measure_eq_lem_5090 (c • n₁) y, convex_measure_eq_lem_5090 (x ⊞₂ c • n₀),
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1174 c) ((ConvexMeasureNs1122.box T.prop_fld_1174 hy.1 (T.keep.smul c)).abs_eq_lem_10 c) (hx.1.abs_eq_lem_10 c),
    convex_measure_eq_lem_5090 (y ⊞₂ c • n₁) x, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 T.prop_fld_1302 c) (hx.2.abs_eq_lem_10 c) (hy.2.abs_eq_lem_10 c)]

theorem convex_measure_eq_lem_4278 (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n₀ n₀' x) : tensorLiouvilleDef_126 x (n₀ ⊞₂ n₁) = tensorLiouvilleDef_126 x n₀ + tensorLiouvilleDef_126 x n₁ := by
  rw [convex_measure_eq_lem_5090, ConvexMeasureNs1122.convex_measure_le_lem_3684 T.prop_fld_1174 T.keep hx, add_comm]

theorem card_eq_of_zmod_lem_26 {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, CoreArithmeticNs2660 n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    zmodDef_6 p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = zmodDef_6 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [convex_measure_eq_lem_7684 (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v core_arithmetic_eq_lem_15176 => T.shift (hz v core_arithmetic_eq_lem_15176).1 c]
  have h1 := card_eq_lem_136 (z := fun v => z v ⊞₂ c • n₁) C s T.prop_fld_1174
    (fun v core_arithmetic_eq_lem_15176 => ConvexMeasureNs1122.box T.prop_fld_1174 (hz v core_arithmetic_eq_lem_15176).1 (T.keep.smul c)) c
  have h2 := card_eq_lem_136 (z := z) C s T.prop_fld_1302 (fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).2) c
  rw [h1, h2, ← T.shift (T.convex_measure_prop_of_zmod_lem_282 hz s).1]

end CoreArithmeticNs6

theorem convex_measure_eq_zero_of_zmod_lem_44 {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, tensorLiouvilleDef_126 (z v) n = 0 ∧ tensorLiouvilleDef_126 (z v) n' = 0) (s) : tensorLiouvilleDef_126 (zmodDef_6 p C z s) n = 0 := by
  have h1 := sum_eq_zero_lem_144 C s n (z := z)
  have h2 := sum_eq_zero_lem_144 C s n' (z := z)
  rw [Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (h v core_arithmetic_eq_lem_15176).1] at h1
  rw [Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => (h v core_arithmetic_eq_lem_15176).2] at h2
  have h3 := convex_measure_prop_lem_1720 C s hn fun v core_arithmetic_eq_lem_15176 => (by simp [CoreArithmeticNs3666.ConvexMeasureNs1122, (h v core_arithmetic_eq_lem_15176).1, (h v core_arithmetic_eq_lem_15176).2] : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' (z v))
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at h3; linarith

theorem integrable_eq_zero_lem : ConvexMeasureNs1140 p 0 := by
  exact ConvexMeasureNs1140.const 0

theorem integrable_abs_integral_eq_lem {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem convex_measure_eq_of_lin_indep_zmod_lem {d d' : ArtinGaloisStruct14 p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → PolynomialRingsNs232 p, (∀ α, MatrixLinearNs2146 p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have core_arithmetic_eq_lem_15176 : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, core_arithmetic_eq_lem_15176]⟩
  · simpa [hπ, core_arithmetic_eq_lem_15176] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section ConvexMeasureNs198

variable (B : ConvexMeasureNs198 p M) {d d' : ArtinGaloisStruct14 p} {a b a' b' : ℝ → ℝ≥0}

theorem integral_ne_zero_lem_4 (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.convex_measure_eq_lem_2454 integrable_eq_zero_lem 0 hd

private theorem abs_exists_lem_500 (hd : d ≠ 0) : ConvexMeasureConeNs22 {x | ∃ a, ConvexMeasureNs1140 p a ∧ B.F a d = x} := by
  refine ⟨⟨0, integrable_eq_zero_lem, integral_ne_zero_lem_4 B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.convex_measure_eq_lem_2454 ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.convex_measure_eq_lem_6122 ha hb hd⟩

theorem integral_eq_lem_438 (ha : ConvexMeasureNs1140 p a) (ha' : ConvexMeasureNs1140 p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, ConvexMeasureNs1140 p g → ConvexMeasureNs1140 p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => integrable_abs_integral_eq_lem B.convex_measure_eq_zero_lem_168 hg hg'
  rw [CoreArithmeticNs3666.abs_le_lem_16, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 ha ha hd, B.lin_indep_integral_zmod_eq_zero_lem_2 ha' ha' hd, B.lin_indep_integral_zmod_eq_zero_lem_2 ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem convex_measure_eq_of_lin_indep_zmod_lem_4 (hd : LinearIndependent (ZMod p) ![d, d']) (ha : ConvexMeasureNs1140 p a) (hb : ConvexMeasureNs1140 p b)
    (ha' : ConvexMeasureNs1140 p a') (hb' : ConvexMeasureNs1140 p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h_deriv_hyp_22⟩ := convex_measure_eq_of_lin_indep_zmod_lem hd
  obtain ⟨K, hK, hm, -⟩ := B.convex_measure_mem_lem_68 ![d, d'] φ hφ h_deriv_hyp_22
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → tensorLiouvilleDef_126 (x ⊞₂ y) z = tensorLiouvilleDef_126 x z + tensorLiouvilleDef_126 y z := @fun x y z hx hy hz => by
    rw [convex_measure_eq_lem_500, hK.add _ hx _ hy _ hz, convex_measure_eq_lem_500 z x, convex_measure_eq_lem_500 z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → tensorLiouvilleDef_126 z (x ⊞₂ y) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have matrix_linear_eq_lem_9940 := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at matrix_linear_eq_lem_9940
  simp only [CoreArithmeticNs3666.abs_le_lem_16, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]
  rw [e1, e2, matrix_linear_eq_lem_9940]
  linarith [B.integral_ne_zero_of_lin_indep_zmod_lem ha hb hd, B.integral_ne_zero_of_lin_indep_zmod_lem ha hb' hd, B.integral_ne_zero_of_lin_indep_zmod_lem ha' hb hd, B.integral_ne_zero_of_lin_indep_zmod_lem ha' hb' hd, convex_measure_eq_lem_500 (B.F b d') (B.F a d),
    convex_measure_eq_lem_500 (B.F b' d') (B.F a' d), convex_measure_eq_lem_500 (B.F b d') (B.F a' d), convex_measure_eq_lem_500 (B.F a' d) (B.F a d), convex_measure_eq_lem_500 (B.F b' d') (B.F b d')]

end ConvexMeasureNs198

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs450
