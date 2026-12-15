module

public import Proofs.ConvexMeasure.MatrixLinearNs370LimitsConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

theorem MatrixLinearNs1134.matrix_linear_eq_of_zmod_lem_200 {n : ℕ} {L L' : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 fun ω (a : Fin 2 × Fin n) => (zmodZmodDef_58 p a.2 ∘ ![L, L'] a.1) ω := by
  have bij : Function.Bijective fun (x : Fin 2 → ZMod (p ^ n)) (a : Fin 2 × Fin n) => zmodZmodDef_58 p a.2 (x a.1) :=
    (Equiv.curry _ _ _).symm.bijective.comp (bij_zmod_eq_lem_2 n).comp_left
  exact h.matrix_linear_exists_lem_356.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective _ bij))
theorem MatrixLinearNs1332.matrix_linear_eq_lem_2770 {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : towerBound → R) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

namespace ConvexMeasureNs1798
open MatrixLinearNs580 MatrixLinearNs1332
variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : ConvexMeasureNs1340 W (j + 1)}
include h hG
private theorem Lift.CombinatoricsGraphNs350 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (g : MatrixLinearNs806 p j) :
    MatrixLinearNs606 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (h_step_hyp_29182 : ℝ)) (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) ∧
    O.matrixLinearDef_1292 (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ q' (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) =
      O.matrixLinearDef_1292 (ϱ • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ h_step_hyp_29182 • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) ⊞₂
        (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) ⊞₂ O.Z.F γ' (zmodZmodDef_66 (matrix_linear_exists_lem g 1))) := by
  have mem : ∀ (c : ℝ≥0) i, c • G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ∈ IsAbsExistsPred384 G g := fun c i => ((convex_measure_eq_lem_5916 h hG g i).smul h hG c).convex_measure_mem_lem_12
  refine ⟨(hq.integral_eq_lem_192 h hG g 0).box h hG (hq'.integral_eq_lem_192 h hG g 1), ?_⟩
  rw [O.convex_measure_eq_lem_3826 h hG (hq.integral_eq_lem_192 h hG g 0).convex_measure_mem_lem_12 (hq'.integral_eq_lem_192 h hG g 1).convex_measure_mem_lem_12, hq.convex_measure_eq_lem_4662 h hG (matrix_linear_ne_zero_lem_426 g 0),
    hq'.convex_measure_eq_lem_4662 h hG (matrix_linear_ne_zero_lem_426 g 1), O.convex_measure_eq_lem_3826 h hG (mem ϱ 0) (mem h_step_hyp_29182 1), O.convex_measure_mem_lem_444, O.convex_measure_mem_lem_444,
    O.convex_measure_eq_lem_3252 h hG (O.abs_eq_lem_1128 h hG g hq.convex_measure_ne_zero_lem_166 (matrix_linear_ne_zero_lem_426 g 0)) (O.abs_eq_lem_1128 h hG g hq'.convex_measure_ne_zero_lem_166 (matrix_linear_ne_zero_lem_426 g 1))]
private theorem Lift.wittSubspaceDef_454 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) (m : ℕ)
    (convex_measure_nonempty_lem_14 : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1)) {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have h₀ := lin_indep_zmod_exists_lem (1 : MatrixLinearNs806 p j)
  obtain ⟨σ, rfl, rfl⟩ := h₀.combinatorics_graph_eq_lem_380 hL
  rw [← hq.convex_measure_eq_lem_1910.eqv σ _ h₀.computable_eq_lem_10, ← hq'.convex_measure_eq_lem_1910.eqv σ _ h₀.snd, ← convex_measure_eq_lem_3814]
  refine (congrArg (· ⊞₂ _) (hq.convex_measure_eq_lem_1910.eqv σ _ (h₀.matrix_linear_eq_lem_2346 (m • ·)).computable_eq_lem_10).symm).trans
    ((convex_measure_eq_lem_3814 _ _ _).symm.trans (congrArg (σ • ·) ?_))
  have IsPolynomialRingsExistsPred102 : zmodZmodDef_66 (convexMeasureDef_40 0 + (m : ZMod (p ^ (j + 1))) • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j) =
      Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1 := by
    rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, zmod_eq_lem_800, bij_zmod_eq_lem_6, map_natCast]
  obtain ⟨g, g₀, g₁⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_16 (a := convexMeasureDef_40 0 + (m : ZMod (p ^ (j + 1))) • convexMeasureDef_40 1) (b := (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p j))
    (by rw [IsPolynomialRingsExistsPred102, zmod_eq_lem_800]; exact lin_indep_zmod_prop_lem_14 _)
  have h_step_hyp_2410 : artinGaloisDef_1418 (matrix_linear_exists_lem g 0) = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem 1 0) ω + m • artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) ω := by
    simp only [g₀, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112, nsmul_eq_mul]
    rfl
  have h_step_hyp_29100 : artinGaloisDef_1418 (matrix_linear_exists_lem g 1) = artinGaloisDef_1418 (matrix_linear_exists_lem 1 1) := congrArg artinGaloisDef_1418 g₁
  have flat : ∀ {x : ConvexMeasureNs1340 W (j + 1)}, Eqv x → Le x x →
      ϱ • x (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ h_step_hyp_29182 • x (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) = ϱ • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0)) ⊞₂ h_step_hyp_29182 • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1)) := fun hx le => by
    rw [h_step_hyp_2410, h_step_hyp_29100]
    exact (le.matrix_linear_eq_lem_26 h_lt_hyp_82).polynomial_rings_eq_zero_lem_4 (hx.smul ϱ) (hx.smul h_step_hyp_29182) m h₀
  obtain ⟨integral_eq_lem_192, matrixLinearDef_1292⟩ := hq.CombinatoricsGraphNs350 h hG hq' g
  obtain ⟨h_step_hyp_31474, h_step_hyp_30686⟩ := hq.CombinatoricsGraphNs350 h hG hq' 1
  have up := hG.zmod_lt_lem_36 h j.le_succ
  rw [flat up.1.eqv up.2.1, g₀, g₁, IsPolynomialRingsExistsPred102, zmod_eq_lem_800, convex_measure_nonempty_lem_14, ← zmod_eq_lem_800 (j := j), ← zmod_eq_lem_800 (j := j), ← g₀] at matrixLinearDef_1292
  rw [← h_step_hyp_2410]
  rw [g₁] at integral_eq_lem_192
  exact O.zmod_eq_lem_280 h hG (integral_eq_lem_192.congr h hG (by rw [matrix_linear_eq_lem_6540, matrix_linear_eq_lem_6540, flat convex_measure_eq_zero_lem_496 convex_measure_eq_lem_2336])).convex_measure_mem_lem_12 h_step_hyp_31474.convex_measure_mem_lem_12
    (matrixLinearDef_1292.trans h_step_hyp_30686.symm)
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun _ _ hE => by
  simpa using hq.wittSubspaceDef_454 h hG hq' h_lt_hyp_82 1 (by simpa using O.Z.convex_measure_eq_lem_1926 hq.convex_measure_ne_zero_lem_166 hq'.convex_measure_ne_zero_lem_166 hγ) hE
theorem matrix_linear_le_lem_282 (O : ConvexMeasureNs1798 D η l G) (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.convex_measure_prop_lem_1486 h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ h_step_hyp_29182 • G.up (j + 1) L' = q L ⊞₂ h_step_hyp_29182 • G.up (j + 1) L' := by
  simpa using hq.wittSubspaceDef_454 h hG (O.matrix_linear_le_lem_282 h hG h_step_hyp_29182) h_lt_hyp_82 p (by simp) hL
private theorem Lift.matrix_linear_eq_of_matrix_zmod_lem_26 (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (hs : zmodZmodDef_58 p 0 (g 0 1) = 0) :
    q (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  have hy := O.matrix_linear_le_lem_282 h hG ϱ
  have le : Le (fun E => ϱ • G.up (j + 1) E) q := hy.mono h hG hq le_rfl fun _ _ => zero_le
  have smul : ∀ (c : ZMod (p ^ (j + 1))) a, matrix_linear_prop_of_mvpoly_poly_lem_16 (c • a) ![E₁, E₂] = fun ω => c * matrix_linear_prop_of_mvpoly_poly_lem_16 a ![E₁, E₂] ω := fun c a => by
    simp [matrix_linear_eq_lem_2770, mul_add, mul_assoc]
  have add : ∀ a b, matrix_linear_prop_of_mvpoly_poly_lem_16 (a + b) ![E₁, E₂] = fun ω => matrix_linear_prop_of_mvpoly_poly_lem_16 a ![E₁, E₂] ω + matrix_linear_prop_of_mvpoly_poly_lem_16 b ![E₁, E₂] ω := fun a b => by
    funext ω
    simp only [matrix_linear_eq_lem_2770, Pi.add_apply]
    ring
  refine (matrix_linear_prop_of_matrix_zmod_lem_10 {0} (fun g => MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂])) ∧
    q (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]) = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂)
    ?_ ?_ ?_ ?_ g hg (by simpa [Fin.forall_fin_two] using hs)).2
  · simpa [matrix_linear_eq_lem_2770] using hE
  · simp only [Fin.forall_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one,
      Matrix.updateRow_ne one_ne_zero, smul]
    refine fun g => ⟨fun β ⟨u, e⟩ => ⟨u.wittSubspaceDef_454 fun _ => β.mulLeft, ?_⟩,
      fun β ⟨u, e⟩ => ⟨(u.swap.wittSubspaceDef_454 fun _ => β.mulLeft).swap, ?_⟩⟩
    · rw [hq.tensor_liouville_prop_lem_2 h hG β u.computable_eq_lem_10, e]
    · rw [← e]
      exact congrArg _ (hy.tensor_liouville_prop_lem_2 h hG β u.snd)
  · rintro g l l' ne mem ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ : l = 1 ∧ l' = 0 := by revert l l'; decide
    rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add]
    refine ⟨(u.swap.matrix_linear_eq_lem_2346 id).swap, ?_⟩
    rw [← e, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (q _)]
    exact le _ _ u.swap
  · rintro g l l' ne ⟨u, e⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ l' = 1 ∨ l = 1 ∧ l' = 0 := by revert l l'; decide
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne one_ne_zero, add, smul]
      exact ⟨u.matrix_linear_eq_lem_2346 (p * ·), (hq.shift h hG le_rfl u).trans e⟩
    · rw [Matrix.updateRow_self, Matrix.updateRow_ne zero_ne_one, add, smul]
      refine ⟨(u.swap.matrix_linear_eq_lem_2346 (p * ·)).swap, ?_⟩
      rw [← e, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (q _)]
      simpa using le.polynomial_rings_eq_zero_lem_4 hy.convex_measure_eq_lem_1910.eqv hq.convex_measure_eq_lem_1910.eqv p u.swap
theorem Lift.matrix_linear_eq_of_matrix_abs_lem (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => zmodZmodDef_58 p 0 (g 0 0) = 0
      | (s : ZMod p) => zmodZmodDef_58 p 0 (g 0 1) = s * zmodZmodDef_58 p 0 (g 0 0)) :
    q (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ![E₁, E₂]) =
      convexMeasureDef_462 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  suffices key : ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))), IsUnit g'.det ∧ zmodZmodDef_58 p 0 (g' 0 1) = 0 ∧
      ∀ i, matrix_linear_prop_of_mvpoly_poly_lem_16 (g i) ![E₁, E₂] = matrix_linear_prop_of_mvpoly_poly_lem_16 (g' i) ![absZmodDef_14 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] by
    obtain ⟨g', unit, line, e⟩ := key
    rw [e, e]
    exact hq.matrix_linear_eq_of_matrix_zmod_lem_26 h hG (matrix_linear_prop_of_zmod_lem_22 hE s).1 g' ((Matrix.isUnit_iff_isUnit_det _).2 unit) line
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hg
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨Matrix.of fun i => ![g i 1, g i 0], ?_, hs, fun i => ?_⟩
    · convert hg.neg using 1
      simp [Matrix.det_fin_two]
    · simp [matrix_linear_eq_lem_2770, absZmodDef_14, absZmodDef_26, add_comm]
  | coe s =>
    refine ⟨Matrix.of fun i => ![g i 0, g i 1 - s.val * g i 0], ?_, ?_, fun i => ?_⟩
    · convert hg using 1
      simp [Matrix.det_fin_two]
      ring
    · change zmodZmodDef_58 p 0 (g 0 1 - (s.val : ZMod (p ^ (j + 1))) * g 0 0) = 0
      simp only [bij_zmod_eq_lem_6] at hs ⊢
      rw [map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, hs, sub_self]
    · funext ω
      simp [matrix_linear_eq_lem_2770, absZmodDef_14, absZmodDef_26]
      ring
set_option linter.unusedSectionVars false in
theorem Lift.convex_measure_prop_lem_1822 (hq : O.Lift ϱ γ q) (hq' : O.Lift h_step_hyp_29182 γ' q') {L L'} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    ConvexMeasureExactNs2 (q L) ∧ ConvexMeasureExactNs2 (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.val_fld_5902; omega
  refine ⟨(MatrixLinearExpansionNs.zmodZmodDef_58 hL.computable_eq_lem_10 hp (convex_measure_eq_lem_7244 hq.convex_measure_ne_zero_lem_166) (hq.sum_ne_zero_of_abs_lem L hL.computable_eq_lem_10)).2, ?_⟩
  have one : ∀ α, matrix_linear_prop_of_mvpoly_poly_lem_16 ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] = ![L, L'] α := by
    simp [Fin.forall_fin_two, matrix_linear_eq_lem_2770]
  have digit : ∀ α i, zmodZmodDef_18 i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      zmodZmodDef_58 p i ∘ ![L, L'] α := by
    simp [Fin.forall_fin_two, zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, bij_zmod_eq_lem_6, funext_iff]
  set c : Fin 2 → ℕ → ℝ → ℝ≥0 := ![IsConvexMeasureEqZeroPred18 η l j ϱ γ, IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ']
  have convex_measure_ne_zero_lem_166 : ∀ α i, ConvexMeasureNs1140 p (c α i) := Fin.forall_fin_two.2 ⟨convex_measure_eq_lem_7244 hq.convex_measure_ne_zero_lem_166, convex_measure_eq_lem_7244 hq'.convex_measure_ne_zero_lem_166⟩
  have sum_ne_zero_of_abs_lem := artin_galois_eq_lem_7100 (D := D) hL.matrix_linear_exists_lem_356 1 isUnit_one c convex_measure_ne_zero_lem_166 ![q L, q' L']
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.computable_eq_lem_10, hq'.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL.snd⟩)
    (by simpa only [one] using Fin.forall_fin_two.2 ⟨hq.sum_ne_zero_of_abs_lem L hL.computable_eq_lem_10, hq'.sum_ne_zero_of_abs_lem L' hL.snd⟩) hp
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat hL.matrix_linear_eq_of_zmod_lem_200
  have tail := D.convex_measure_prop_lem_1822 hp hL.matrix_linear_eq_of_zmod_lem_200 (fun a => c a.1 a.2) fun a => convex_measure_ne_zero_lem_166 a.1 a.2
  rw [flat.core_arithmetic_eq_lem_576 fun a => mem _ a (convex_measure_ne_zero_lem_166 _ _)] at tail
  rw [matrix_linear_eq_lem_3992 zero_ne_one (u := ![q L, q' L']) (by decide) (by simp)] at sum_ne_zero_of_abs_lem
  simp only [digit, fun α => flat.core_arithmetic_eq_lem_24696 (w := fun i => D.zmod_eq_of_measurable_lem_2 (c α i) (zmodZmodDef_58 p i ∘ ![L, L'] α))
    fun i hi => mem _ (α, ⟨i, hi⟩) (convex_measure_ne_zero_lem_166 α i)] at sum_ne_zero_of_abs_lem
  obtain ⟨law, norm, -⟩ := sum_ne_zero_of_abs_lem.schemes_curves_eq_lem_2
  change ConvexMeasureExactNs2 (![q L, q' L'] 0 ⊞₂ ![q L, q' L'] 1)
  rw [ConvexMeasureExactNs2, law, norm]
  exact tail
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
