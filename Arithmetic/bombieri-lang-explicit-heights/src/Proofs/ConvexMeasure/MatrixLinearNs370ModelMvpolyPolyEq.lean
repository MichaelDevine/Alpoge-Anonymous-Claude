module

public import Proofs.ConvexMeasure.MatrixLinearNs370MeasurableLt8
public import Proofs.ConvexMeasure.FlatFinrankAbsZmod
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableExpAbs
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

section MatrixLinearNs1134
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → towerBound → Γ}

theorem MatrixLinearNs1134.mvpoly_poly_eq_lem (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) : MatrixLinearNs1134 (E α) := (convex_measure_iff_lem_316.1 hE).1 α

theorem MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : MatrixLinearNs1134 fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : MatrixLinearNs1134 fun ω t => E (i t) ω :=
  hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem MatrixLinearNs1134.convex_measure_eq_lem_4506 (hE : MatrixLinearNs1134 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (convex_measure_eq_lem_4216 (Equiv.funSplitAt a Γ))
  (convex_measure_iff_lem_102.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem zmod_eq_of_prime_lem_20 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → towerBound → ZMod p, MatrixLinearNs1134 fun ω α => E α ω :=
  ⟨_, convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem MatrixLinearNs1134.convex_measure_eq_lem_6604 {E' : σ → towerBound → Γ} (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω) :
    ∃ g : convexMeasureDef_312, ∀ α, MatrixLinearNs370.convex_measure_eq_lem_1760 g (E α) = E' α :=
  (conj' hE.1 h_exp_le_hyp_114.1 fun c => (hE.2 c).trans (h_exp_le_hyp_114.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end MatrixLinearNs1134

theorem sum_mem_of_measurable_lem_6 {L : Type} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : FilteredRingGrading.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → FilteredRingGrading L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (core_arithmetic_prop_lem_1546 s x) := by
  simp only [← Finset.sum_map_toList, core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => exact Φ.mvpoly_poly_eq_lem_20
  | cons a l ih => exact Φ.add (h a) ih

section h_step_hyp_36370
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
  (hφ : ∀ S : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit S) = ConvexMeasureNs826.matrixLinearDef_900 S)

theorem convex_measure_eq_lem_2378 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (core_arithmetic_prop_lem_1546 s x) = core_arithmetic_prop_lem_1546 s fun α => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x α) := by
  simp only [core_arithmetic_prop_lem_1546]
  induction s.toList with
  | nil => exact ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ hφ
  | cons a l ih => exact (ConvexMeasureNs826.convex_measure_eq_lem_1150 φ hφ _ _).trans (congrArg _ ih)

theorem convex_measure_eq_lem_1608 (x : M.F) : (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ x

theorem integral_eq_lem_136 (x y : M.F) (a : ℝ) : FilteredRingGrading.IsIntegralLePred10 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ x) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) a = FilteredRingGrading.IsIntegralLePred10 x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (FilteredRingGrading.convex_measure_eq_lem_3946 _ _ _ (fun A B => φ.matrix_linear_eq_lem_1646 A B) x y)

theorem convex_measure_eq_lem_4450 {J : Type} {x x' : J → M.F} (h : FilteredRingGrading.ConvexMeasureNs1104 x x') :
    FilteredRingGrading.ConvexMeasureNs1104 (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x j)) fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x' j) :=
  ⟨fun j => (ConvexMeasureNs826.convex_measure_iff_lem_266 φ hφ).2 (h.matrix_linear_eq_lem_3368 j), fun i j =>
    ⟨ConvexMeasureNs826.convex_measure_prop_lem_716 φ hφ (h.matrix_linear_eq_lem_3368 i) (h.polynomial_rings_prop_lem_2038 i j).1, ConvexMeasureNs826.convex_measure_prop_lem_716 φ hφ (h.matrix_linear_eq_lem_3368 i) (h.polynomial_rings_prop_lem_2038 i j).2⟩⟩
end h_step_hyp_36370

section Model
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ : Type}

theorem convex_measure_eq_lem_4780 (g : convexMeasureDef_312) (x y : W.M.F) (a : ℝ) : FilteredRingGrading.IsIntegralLePred10 (g • x) (g • y) a = FilteredRingGrading.IsIntegralLePred10 x y a :=
  integral_eq_lem_136 (W.act.hom g) (W.prop_fld_1460 g Unit) x y a

theorem ConvexMeasureConeNs2.convex_measure_prop_lem_930 {Z : towerBound → Γ} {y z : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (hz : ConvexMeasureConeNs2 Z z) (a b : ℝ) :
    ConvexMeasureConeNs2 Z (FilteredRingGrading.propIndicator (y.step a ⊓ z.step b) : W.M.F) ∧ ConvexMeasureConeNs2 Z (FilteredRingGrading.propIndicator (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : convexMeasureDef_312) (S : W.M.Sub Unit), g • (FilteredRingGrading.propIndicator S : W.M.F) = FilteredRingGrading.propIndicator ((W.act.hom g).app Unit S) :=
    fun g S => FilteredRingGrading.convex_measure_eq_lem_568 _ (W.prop_fld_1460 g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, ← W.convex_measure_eq_lem_2926, ← W.convex_measure_eq_lem_2926, ← W.convex_measure_eq_lem_14, ← W.convex_measure_eq_lem_14, hy g hg, hz g hg]
  · rw [ind, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, ← W.convex_measure_eq_lem_2926, ← W.convex_measure_eq_lem_2926, ← W.convex_measure_eq_lem_14, ← W.convex_measure_eq_lem_14, hy g hg, hz g hg]

theorem convex_measure_eq_lem_3658 [W.IsDense] {E : towerBound → Γ} {Z : towerBound → Δ} (h : Indep E Z) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (a b : ℝ) :
    val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a ⊓ y.step b) = val ((IsMvpolyPolyIdealEqZeroPred12 W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.core_arithmetic_ne_zero_lem_424
  have on : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker (convex_measure_eq_lem_1760 B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change coreArithmeticDef_826 B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := propIndicator (U := (B.g⁻¹ • IsMvpolyPolyIdealEqZeroPred12 W E).step a)
    ⟨_, a, convex_measure_eq_lem_3392 (h.1.convex_measure_eq_lem_1760 _), ConvexMeasureNs406.convex_measure_eq_lem_6660 on, by rw [convex_measure_eq_lem_5350 _ h.1]; rfl⟩ (hy.IsTensorLiouvilleLtPred hB' b)
  rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262, W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_14, W.convex_measure_eq_lem_2926, W.convex_measure_eq_lem_2926, ← CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, W.prop_fld_1460, W.prop_fld_1460,
    W.prop_fld_1460] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)
namespace ConvexMeasureNs90
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod p} {e : towerBound → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem convex_measure_eq_zero_lem_1038 : IsFiniteMeasure D.m := D.log_eq_zero_lem_28.1
theorem convex_measure_eq_zero_lem_168 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.log_eq_zero_lem_28.2.1

theorem convex_measure_eq_lem_6648 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (he : MatrixLinearNs1134 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.zmod_eq_of_measurable_lem_2 γ e = D.zmod_eq_of_measurable_lem_2 γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.convex_measure_eq_zero_lem_168) h)

theorem convex_measure_eq_lem_7508 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.zmod_eq_of_measurable_lem_2 (γ ∘ IsAbsExistsPred256 p √q) e = D.zmod_eq_of_measurable_lem_2 γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.convex_measure_eq_lem_6648 (hγ.IsAbsExistsPred256 (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (convex_measure_eq_lem_4808 n hμ)

theorem integral_eq_lem_174 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (he : MatrixLinearNs1134 e) :
    dist (D.zmod_eq_of_measurable_lem_2 γ e) (D.zmod_eq_of_measurable_lem_2 γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.convex_measure_eq_zero_lem_1038
  have h := hγ.convex_measure_eq_lem_80 D.convex_measure_eq_zero_lem_168
  have h' := hγ'.convex_measure_eq_lem_80 D.convex_measure_eq_zero_lem_168
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, D.integral_eq_lem_164 hγ hγ he, D.integral_eq_lem_164 hγ' hγ' he, D.integral_eq_lem_164 hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def zmodDef_96 (γ : σ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod p) : W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (γ α) (E α)

omit [W.IsDense] in
theorem convex_measure_eq_lem_6630 (hγ : ConvexMeasureNs1140 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) :
    ConvexMeasureConeNs2 (fun ω α => E α ω) (D.zmod_eq_of_measurable_lem_2 γ (E α)) :=
  ((D.eqv γ hγ).polynomial_rings_exists_lem (hE.mvpoly_poly_eq_lem α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem convex_measure_eq_lem_2396 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ConvexMeasureConeNs2 (fun ω α => E α ω) (D.zmodDef_96 γ E) := (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun α _ => D.convex_measure_eq_lem_6630 (hγ α) hE α

omit [W.IsDense] in
theorem convex_measure_eq_lem_7564 (g : convexMeasureDef_312) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, ConvexMeasureNs1140 p (γ α)) (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    g • D.zmodDef_96 γ E = D.zmodDef_96 γ fun α => convex_measure_eq_lem_1760 g (E α) := by
  simp only [zmodDef_96, abs_eq_lem_178, fun α => D.eqv _ (hγ α) g _ (hE.mvpoly_poly_eq_lem α)]

theorem convex_measure_eq_zero_lem_1080 (hγ : ConvexMeasureNs1140 p γ) (hE : MatrixLinearNs1134 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : ConvexMeasureConeNs2 (fun ω t => E (i t) ω) y) : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ (E a)) y = 0 :=
  convex_measure_eq_zero_lem_192 (hE.convex_measure_eq_lem_4506 hi) ((D.convex_measure_eq_lem_1910 hγ).coreArithmeticDef_824 _ (hE.mvpoly_poly_eq_lem a)) ((D.eqv γ hγ).polynomial_rings_exists_lem (hE.mvpoly_poly_eq_lem a)) hy

theorem convex_measure_exists_lem_52 (hE : MatrixLinearNs1134 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, ConvexMeasureNs1140 p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.zmod_eq_of_measurable_lem_2 (γ j) (E (a j))) := by
  obtain ⟨E', h_exp_le_hyp_114⟩ := zmod_eq_of_prime_lem_20 p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.power_2 (fun _ => 1) (fun _ => one_pos) hE h_exp_le_hyp_114
  have all := convex_measure_eq_lem_4450 φ hφ comm
  have sub : FilteredRingGrading.ConvexMeasureNs1104 (fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.matrix_linear_eq_lem_3368 _, fun _ _ => all.polynomial_rings_prop_lem_2038 _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.convex_measure_exists_lem_52
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : FilteredRingGrading.Flat (W.M.Sub Unit) ν}

theorem integral_eq_zero_of_integrable_measurable_lem (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {y z : W.M.F}
    (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (abelianHeightsDef_16 : ConvexMeasureConeNs2 Z z) (h_step_hyp_62362 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) y = 0) (coreArithmeticDef_1360 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) z = 0) {f g h : Ω → ℝ}
    (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) (ry : Φ.Rep g y) (separable_eq_lem_16 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, ConvexMeasureConeNs2 Z u → 0 ≤ tensorLiouvilleDef_126 u (D.zmod_eq_of_measurable_lem_2 γ e) := fun u hu =>
    (convex_measure_le_lem_1746 (D.convex_measure_eq_lem_1910 hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82)).trans_eq (convex_measure_eq_lem_500 _ _)
  have steps : ∀ u : W.M.F, ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) u = 0 → ∀ a, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (u.step a)) (D.zmod_eq_of_measurable_lem_2 γ e) = 0 :=
    fun u hu h0 => FilteredRingGrading.convex_measure_eq_zero_lem_1136 ((D.convex_measure_eq_lem_1910 hγ).coreArithmeticDef_824 e he).integrable_integral_eq_of_tendsto_lem
      (fun a => by simpa using pos _ (hu.convex_measure_prop_lem_930 hu a a).1) ((convex_measure_eq_lem_500 _ _).trans h0)
  exact FilteredRingGrading.Flat.integral_eq_zero_of_integrable_measurable_lem convexMeasureDef_866 ry separable_eq_lem_16 (fun a b => pos _ (polynomial_rings_eq_lem_7266.convex_measure_prop_lem_930 abelianHeightsDef_16 a b).1)
    (fun a b => pos _ (polynomial_rings_eq_lem_7266.convex_measure_prop_lem_930 abelianHeightsDef_16 a b).2) (steps y polynomial_rings_eq_lem_7266 h_step_hyp_62362) (steps z abelianHeightsDef_16 coreArithmeticDef_1360) hF int

theorem convex_measure_eq_lem_876 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) {y z : W.M.F}
    (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (abelianHeightsDef_16 : ConvexMeasureConeNs2 Z z) (h_step_hyp_62362 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) y = 0) (coreArithmeticDef_1360 : tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ e) z = 0) {f g h : Ω → ℝ}
    (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) (ry : Φ.Rep g y) (separable_eq_lem_16 : Φ.Rep h z) (a : ℝ) :
    FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ y) z a = FilteredRingGrading.IsIntegralLePred10 (D.zmod_eq_of_measurable_lem_2 γ e) z a + FilteredRingGrading.IsIntegralLePred10 y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_exp_eq_of_cont_lem_2 separable_eq_lem_16 measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integral_eq_zero_of_integrable_measurable_lem hγ he IsConvexMeasureExistsPred82 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 h_step_hyp_62362 coreArithmeticDef_1360 convexMeasureDef_866 ry separable_eq_lem_16
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp convexMeasureDef_866).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact FilteredRingGrading.Flat.convex_measure_eq_lem_876 convexMeasureDef_866 ry separable_eq_lem_16 a ((integral_indicator hA).symm.trans this)

theorem integrable_abs_eq_lem_10 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.zmod_eq_of_measurable_lem_2 γ e).schemes_curves_eq_lem_2 := by
  obtain ⟨ϱ, h_lt_hyp_82⟩ := hγ.core_arithmetic_prop_of_computable_lem
  have hc : ConvexMeasureNs1140 p ((fun _ => ϱ) - γ) := (ConvexMeasureNs1140.const ϱ).core_arithmetic_prop_lem_12 hγ.1
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  have total : D.zmod_eq_of_measurable_lem_2 γ e ⊞₂ D.zmod_eq_of_measurable_lem_2 ((fun _ => ϱ) - γ) e = ϱ • IsMvpolyPolyIdealEqZeroPred12 W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.convex_measure_eq_lem_6648 (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (h_lt_hyp_82 μ hμ)]
  have normDef_24 : ∀ x : W.M.F, IsProbabilityMeasure x.schemes_curves_eq_lem_2 := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((FilteredRingGrading.convex_measure_eq_lem_3834 x).trans W.mass)⟩
  have := normDef_24 (D.zmod_eq_of_measurable_lem_2 γ e)
  have := normDef_24 (ϱ • IsMvpolyPolyIdealEqZeroPred12 W e)
  have fix := (D.eqv γ hγ).polynomial_rings_exists_lem he
  refine integrable_abs_eq_of_exp_lem (μ' := (ϱ • IsMvpolyPolyIdealEqZeroPred12 W e).schemes_curves_eq_lem_2) ((FilteredRingGrading.measurable_prod_mem_lem _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ FilteredRingGrading.integral_le_lem_48 (fun a => ?_) c) n
  · rw [FilteredRingGrading.abs_eq_lem_1474, convex_measure_eq_lem_5534 he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.convex_measure_eq_lem_1910 hγ).coreArithmeticDef_824 e he).integrable_integral_eq_of_tendsto_lem.trans ((convex_measure_eq_lem_3042 he.1).smul ϱ).integrable_integral_eq_of_tendsto_lem.symm
  · rw [convex_measure_eq_lem_500]
    simpa using convex_measure_le_lem_1746 (D.convex_measure_eq_lem_1910 hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.convex_measure_prop_lem_930 fix a a).1.convex_measure_eq_lem_7594 he.1)

omit [IsFiniteMeasure ν] in
theorem convex_measure_eq_lem_2966 (hγ : ConvexMeasureNs1140 p γ) (he : MatrixLinearNs1134 e) {f : Ω → ℝ} (convexMeasureDef_866 : Φ.Rep f (D.zmod_eq_of_measurable_lem_2 γ e)) : ConvexMeasureNs2174 ν f :=
  ⟨Φ.measurable_exp_eq_of_cont_lem_2 convexMeasureDef_866, fun n => (FilteredRingGrading.Flat.integrable_eq_lem_170 convexMeasureDef_866 (by fun_prop)).1 (D.integrable_abs_eq_lem_10 hγ he n)⟩
end ConvexMeasureNs90

end PlacedTensorLiouville.MatrixLinearNs370
