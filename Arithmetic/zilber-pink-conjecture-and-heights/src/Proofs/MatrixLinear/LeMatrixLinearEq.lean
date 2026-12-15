module

public import Proofs.ConvexMeasure.MatrixLinearNs370LimitsConvexMeasureEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Le (polynomial_rings_eq_zero_lem_4)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (bij_zmod_eq_lem_2 convex_measure_eq_lem_5068 convex_measure_eq_lem_2336)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

theorem MatrixLinearNs1134.matrix_linear_eq_of_zmod_lem_200 {n : ℕ} {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 fun ω (a : Fin 2 × Fin n) => (zmodZmodDef_58 p a.2 ∘ ![L, L'] a.1) ω :=
  h.matrix_linear_exists_lem_356.comp (convex_measure_eq_lem_4216 ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (bij_zmod_eq_lem_2 n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem MatrixLinearNs1332.matrix_linear_eq_lem_2770 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : towerBound → R) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
namespace ConvexMeasureNs1798
open MatrixLinearNs580 MatrixLinearNs1332
variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}
include h hG
private theorem Lift.CombinatoricsGraphNs350 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (g : MatrixLinearNs806 p j) :
    MatrixLinearNs606 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_hyp_29182 : ℝ))
      (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) ∧
    O.matrixLinearDef_1292 (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) =
      O.matrixLinearDef_1292 (ϱ • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ h_step_hyp_29182 • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) ⊞₂
        (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) ⊞₂ O.Z.F γ' (zmodZmodDef_66 (matrix_linear_exists_lem g 1))) := by
  have m := hq.integral_eq_lem_192 h hG g 0
  have m' := hq'.integral_eq_lem_192 h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := matrix_linear_ne_zero_lem_426 g 0
  have d₁ := matrix_linear_ne_zero_lem_426 g 1
  rw [O.convex_measure_eq_lem_3826 h hG m.convex_measure_mem_lem_12 m'.convex_measure_mem_lem_12, hq.convex_measure_eq_lem_4662 h hG d₀, hq'.convex_measure_eq_lem_4662 h hG d₁,
    O.convex_measure_eq_lem_3252 h hG (O.abs_eq_lem_1128 h hG g hq.convex_measure_ne_zero_lem_166 d₀) (O.abs_eq_lem_1128 h hG g hq'.convex_measure_ne_zero_lem_166 d₁),
    O.convex_measure_eq_lem_3826 h hG ((convex_measure_eq_lem_5916 h hG g 0).smul h hG ϱ).convex_measure_mem_lem_12 ((convex_measure_eq_lem_5916 h hG g 1).smul h hG h_step_hyp_29182).convex_measure_mem_lem_12,
    O.convex_measure_mem_lem_444, O.convex_measure_mem_lem_444]
private theorem Lift.wittSubspaceDef_454 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) (m : ℕ)
    (convex_measure_nonempty_lem_14 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.combinatorics_graph_eq_lem_380 hL
  obtain ⟨g, g₀, g₁⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_16 (a := (convexMeasureDef_40 0 + (m : ZMod (p ^ (j + 1))) • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j))
    (b := convexMeasureDef_40 1) (by rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, zmod_eq_lem_800]; exact lin_indep_zmod_prop_lem_14 _)
  have f₀ : artinGaloisDef_1418 (matrix_linear_exists_lem g 0) = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem 1 0) ω + m • artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) ω := by
    funext ω
    simp only [artinGaloisDef_1418, g₀, zmod_eq_lem_1160, norm_eq_lem_112, matrix_linear_ne_zero_lem_858, nsmul_eq_mul]
  have f₁ : artinGaloisDef_1418 (matrix_linear_exists_lem g 1) = artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) := by rw [g₁, matrix_linear_ne_zero_lem_858]
  change q (convex_measure_eq_lem_1760 σ fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem 1 0) ω + m • artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) ω) ⊞₂ q' (convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1))) =
    q (convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0))) ⊞₂ q' (convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1)))
  rw [← hq.convex_measure_eq_lem_1910.eqv σ _ (u₀.matrix_linear_eq_lem_2346 (m • ·)).computable_eq_lem_10, ← hq'.convex_measure_eq_lem_1910.eqv σ _ u₀.snd,
    ← hq.convex_measure_eq_lem_1910.eqv σ _ u₀.computable_eq_lem_10, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814]
  congr 1
  have P := hq.CombinatoricsGraphNs350 h hG hq' g
  have P₁ := hq.CombinatoricsGraphNs350 h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : ConvexMeasureNs1340 W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem 1 0) ω + m • artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) ω) ⊞₂ h_step_hyp_29182 • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1)) =
        ϱ • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0)) ⊞₂ h_step_hyp_29182 • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1)) := fun x e l =>
    Le.polynomial_rings_eq_zero_lem_4 (e.smul ϱ) (e.smul h_step_hyp_29182) (l.matrix_linear_eq_lem_26 h_lt_hyp_82) m u₀
  have theta : ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_hyp_29182 : ℝ)) =
      ConvexMeasureNs86 W convexMeasureDef_470 (1 : MatrixLinearNs806 p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_hyp_29182 : ℝ)) := by
    rw [matrix_linear_eq_lem_6540, matrix_linear_eq_lem_6540, f₀, f₁]
    exact sh _ convex_measure_eq_zero_lem_496 convex_measure_eq_lem_2336
  refine O.zmod_eq_lem_280 h hG (P.1.congr h hG theta).convex_measure_mem_lem_12 P₁.1.convex_measure_mem_lem_12 ?_
  have up := hG.zmod_lt_lem_36 h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, matrix_linear_ne_zero_lem_858, matrix_linear_ne_zero_lem_858, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800,
    zmod_eq_lem_800, bij_zmod_eq_lem_6, map_natCast, convex_measure_nonempty_lem_14]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.wittSubspaceDef_454 h hG hq' h_lt_hyp_82 1 (by simpa using O.Z.convex_measure_eq_lem_1926 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hγ) hL
theorem matrix_linear_le_lem_282 (O : ConvexMeasureNs1798 D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.convex_measure_prop_lem_1486 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_step_hyp_29182 • G.up (j + 1) L' =
      q L ⊞₂ h_step_hyp_29182 • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.wittSubspaceDef_454 h hG (O.matrix_linear_le_lem_282 h hG h_step_hyp_29182) h_lt_hyp_82 p (by simp) hL
private theorem Lift.artin_galois_exists_of_submodule_lem (hq : O.Lift ϱ γ q) (E₁ E₂ : towerBound → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hb : zmodZmodDef_58 p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.zmod_lt_lem_36 h j.le_succ
  have mvpoly_poly_tot_deg_le_lem_236 := bij_zmod_eq_lem_6 (p := p) (j := j)
  have hd := (prime_zmod_iff_lem_2 _).1 hu
  rw [mvpoly_poly_tot_deg_le_lem_236, map_sub, map_mul, map_mul, ← mvpoly_poly_tot_deg_le_lem_236 b, hb, zero_mul, sub_zero, ← mvpoly_poly_tot_deg_le_lem_236, ← mvpoly_poly_tot_deg_le_lem_236] at hd
  obtain ⟨u, rfl⟩ := (prime_zmod_iff_lem_2 a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := mvpoly_poly_tot_deg_le_lem_236 (↑u⁻¹ * b)
    rw [map_mul, ← mvpoly_poly_tot_deg_le_lem_236 b, hb, mul_zero] at this
    simpa [zmodZmodDef_58] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (prime_zmod_iff_lem_2 _).2 (by
    rw [mvpoly_poly_tot_deg_le_lem_236, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← mvpoly_poly_tot_deg_le_lem_236]
    exact right_ne_zero_of_mul hd)
  have h_exp_le_hyp_114 := hE.matrix_linear_eq_lem_2346 (m • ·)
  have hW : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    h_exp_le_hyp_114.swap.wittSubspaceDef_454 fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.tensor_liouville_prop_lem_2 h hG u h_exp_le_hyp_114.computable_eq_lem_10, convex_measure_eq_lem_5090 (q fun ω => E₁ ω + m • E₂ ω),
    Le.polynomial_rings_eq_zero_lem_4 (up.1.eqv.smul ϱ) hq.convex_measure_eq_lem_1910.eqv
      ((O.matrix_linear_le_lem_282 h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, convex_measure_eq_lem_5090 (ϱ • G.up (j + 1) E₂)]
  exact hq.wittSubspaceDef_454 h hG (O.matrix_linear_le_lem_282 h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.matrix_linear_eq_of_matrix_abs_lem (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmodZmodDef_58 p 0 (g 0 0) = 0
      | (s : ZMod p) => zmodZmodDef_58 p 0 (g 0 1) = s * zmodZmodDef_58 p 0 (g 0 0)) :
    q (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]) =
      convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [matrix_linear_eq_lem_2770, matrix_linear_eq_lem_2770]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.artin_galois_exists_of_submodule_lem h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.artin_galois_exists_of_submodule_lem h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.matrix_linear_eq_lem_2346 (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [bij_zmod_eq_lem_6, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← bij_zmod_eq_lem_6,
      ← bij_zmod_eq_lem_6]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.convex_measure_prop_lem_1822 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    ConvexMeasureExactNs2 (q L) ∧ ConvexMeasureExactNs2 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.val_fld_5902; omega
  set h_step_hyp_9052 := ![IsConvexMeasureEqZeroPred18 η l j ϱ γ, IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ']
  have hγ : ∀ α i, ConvexMeasureNs1140 p (h_step_hyp_9052 α i) :=
    Fin.forall_fin_two.2 ⟨convex_measure_eq_lem_7244 hq.convex_measure_ne_zero_lem_166, convex_measure_eq_lem_7244 hq'.convex_measure_ne_zero_lem_166⟩
  refine ⟨(MatrixLinearExpansionNs.zmodZmodDef_58 hL.computable_eq_lem_10 hp (hγ 0) (hq.sum_ne_zero_of_abs_lem L hL.computable_eq_lem_10)).2, ?_⟩
  have xs : ∀ α, MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (convexMeasureDef_818 D (j + 1) (h_step_hyp_9052 α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.sum_ne_zero_of_abs_lem L hL.computable_eq_lem_10, hq'.sum_ne_zero_of_abs_lem L' hL.snd⟩
  have fx : ∀ α, ConvexMeasureConeNs2 (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.computable_eq_lem_10, hq'.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.snd⟩
  have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
  have h_step_hyp_17302 : ∀ α i, zmodZmodDef_18 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      zmodZmodDef_58 p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply, apply_ite (zmodZmodDef_58 p 0), bij_zmod_eq_lem_6]
  have sum_ne_zero_of_abs_lem := artin_galois_eq_lem_7100 (D := D) hL.matrix_linear_exists_lem_356 1 isUnit_one h_step_hyp_9052 hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [h_step_hyp_17302] at sum_ne_zero_of_abs_lem
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => zmodZmodDef_58 p a.2 ∘ ![L, L'] a.1)
    hL.matrix_linear_eq_of_zmod_lem_200
  have sub := D.convex_measure_prop_lem_1822 hp (E := fun a : Fin 2 × Fin (j + 1) => zmodZmodDef_58 p a.2 ∘ ![L, L'] a.1)
    hL.matrix_linear_eq_of_zmod_lem_200 (fun a => h_step_hyp_9052 a.1 a.2) fun a => hγ _ _
  rw [flat.core_arithmetic_eq_lem_576 fun a => mem _ a (hγ _ _)] at sub
  rw [convex_measure_eq_lem_5068 fun α _ => flat.core_arithmetic_eq_lem_24696 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    matrix_linear_eq_lem_3992 (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at sum_ne_zero_of_abs_lem
  rw [ConvexMeasureExactNs2] at sub ⊢
  rwa [← sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.1, ← sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2.2.1] at sub
end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
