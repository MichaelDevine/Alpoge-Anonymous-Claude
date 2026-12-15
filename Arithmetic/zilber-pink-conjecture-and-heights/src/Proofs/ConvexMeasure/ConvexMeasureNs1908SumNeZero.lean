module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs104BoxConvexMeasureNs2232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (core_arithmetic_ne_zero_lem_660 convex_measure_eq_lem_3600 convex_measure_eq_lem_2526 convex_measure_eq_lem_6604 convex_measure_ne_lem_56 convex_measure_prop_lem_398)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 (convex_measure_prop_lem_1116 convex_measure_le_lem_900 convex_measure_eq_lem_792 convex_measure_eq_lem_6624)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_3186 convex_measure_eq_lem_570 convex_measure_le_lem_968 convex_measure_eq_zero_lem_496 convex_measure_eq_lem_2336 convex_measure_eq_lem_4778)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_4758 convex_measure_eq_lem_4232 tau_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs506 ConvexMeasureNs1908

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {Γ Δ : Type} {n : ℕ}

theorem PolynomialRingsNs1658.sum_ne_zero_of_abs_lem {lam η : ℝ} {T : TowerConstants W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo h_step_hyp_1984 : (towerBound → ZMod q) → W.M.F} (h : PolynomialRingsNs1658 T j δ yo) (h' : Eqv h_step_hyp_1984) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) (hd : dist (yo X) (h_step_hyp_1984 X) ≤ e) : PolynomialRingsNs1658 T j (δ + 2 * e) h_step_hyp_1984 := by
  have d : ∀ X', MatrixLinearNs1134 X' → dist (yo X') (h_step_hyp_1984 X') ≤ e := fun X' hX' =>
    (convex_measure_eq_lem_3600 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.deriv_norm_integral_le_lem_2 X' hX' E hE hi, dist_triangle4 (a ⊞₂ h_step_hyp_1984 X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ h_step_hyp_1984 X'), core_arithmetic_ne_zero_lem_660 a (h_step_hyp_1984 X') (yo X'),
      core_arithmetic_ne_zero_lem_660 (T.q j E) (yo X') (h_step_hyp_1984 X'), d X' hX', dist_comm (yo X') (h_step_hyp_1984 X')]
  · set F := convexMeasureDef_912 η lam • IsMvpolyPolyIdealEqZeroPred12 W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (h_step_hyp_1984 (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (h_step_hyp_1984 E ⊞₂ F), convex_measure_le_lem_2110 (h_step_hyp_1984 fun ω => E ω + E' ω) y F, convex_measure_le_lem_2110 (yo E) (h_step_hyp_1984 E) F,
      d _ (convex_measure_eq_lem_792 hE), d E (convex_measure_iff_lem_102.1 hE).1, dist_comm y (h_step_hyp_1984 fun ω => E ω + E' ω)]

namespace ConvexMeasureNs1908
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
variable [W.IsDense]
private theorem polynomial_rings_eq_lem_4466 {q q' m : ℕ} (B : Box q q') (E : towerBound → ZMod m) :
    (∀ v, IsConvexMeasureEqPred184 (zmodDef_102 B v) (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y))) ∧ IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) :=
  ⟨convex_measure_eq_lem_5402 B (convex_measure_eq_lem_7102 _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem convex_measure_eq_lem_7166 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_lt_hyp_82 : θ + ϱ = 3 * l)
    {X₀ C : towerBound → Γ} {Z : towerBound → Δ} (h₀ : MatrixLinearNs1134 X₀) (hi : Indep X₀ Z) (hC : IsConvexMeasureEqPred184 C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v)) {g : convexMeasureDef_312} (g₀ : convex_measure_eq_lem_1760 g X₀ = X₀)
    (polynomialRingsDef_228 : convex_measure_eq_lem_1760 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) = l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) :
    g • absDef_484 C (IsConvexMeasureLePred26 θ y) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ = absDef_484 C (IsConvexMeasureLePred26 θ y) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ := by
  have key : g • (ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ IsConvexMeasureLePred26 θ y) = ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ IsConvexMeasureLePred26 θ y := by
    have split : IsConvexMeasureLePred26 θ (fun v => l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) = ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ IsConvexMeasureLePred26 θ y := by
      rw [IsConvexMeasureLePred26, convex_measure_eq_of_inj_zmod_lem_14 (inj_zmod_mem_lem hp) h₀ hi hy, Nat.cast_ofNat, convex_measure_eq_lem_570 h₀ hi (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6)
        (by rw [← h_lt_hyp_82]; exact le_self_add), ← h_lt_hyp_82, add_tsub_cancel_left]
    rw [← split, convex_measure_eq_lem_4742 hp (h₀.1.mvpoly_poly_eq_lem_28 hi.2.1) fun v =>
      convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 h₀.1).mono (convex_measure_eq_lem_7102 _ _)) _) ((hy v).mono (inj_eq_lem_156 _ _))]
    simp only [gy]
  have proj := convex_measure_eq_lem_5218 hi hC ((convex_measure_eq_lem_3042 h₀.1).smul ϱ) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h₀.1) ϱ)
    (convex_measure_prop_lem_1080 hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [convex_measure_eq_lem_4778, key, show convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X₀ C) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g X₀) (convex_measure_eq_lem_1760 g C) from rfl, g₀, polynomialRingsDef_228,
    convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 X₀ C) ?_ ?_, proj, convex_measure_eq_lem_3814, smul_comm g ϱ, convex_measure_eq_lem_5350 g h₀.1, g₀] at e
  · rw [convex_measure_eq_lem_5090, ← e, convex_measure_eq_lem_5090]
  · tac_step_22
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [mvpoly_poly_eq_lem_28, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {κ ℓ : ℝ}
  (ok : ConvexMeasureSitesNs2 (p ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : ConvexMeasureNs2232 s (p ^ n) q q')
include ok hj
omit hp in
theorem convex_measure_le_of_zmod_lem_56 {E E' : towerBound → ZMod (p ^ n)} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) (h' : ConvexMeasureNs1482 s E' V) :
    dist (s.idealNormIdealDiscrDef_2 • T.G j E) (s.idealNormIdealDiscrDef_2 • T.G j E') ≤ s.lam * κ := by
  have := ok.coreArithmeticDef_620.convex_measure_le_lem_3234 (convex_measure_eq_lem_2526 (T.convex_measure_le_lem_3974 j hj.le).eqv s.idealNormIdealDiscrDef_2) ((T.convex_measure_prop_lem_922 j hj.le).smul s.idealNormIdealDiscrDef_2) h.1 h'.1
    (convex_measure_ne_of_zmod_lem_6 h h')
  rwa [Sc.idealNormIdealDiscrDef_2, ok.convex_measure_eq_lem_5786] at this

include hp sz
section ConvexMeasureNs544
variable {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (hi : Indep B.X (mvpoly_poly_eq_lem_28 E B.Y)) {artinGaloisDef_1116 : W.M.F}
  (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E)
include hE hi core_arithmetic_eq_lem_9086
theorem zmod_eq_lem_982 (h_step_hyp_43178 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    ConvexMeasureNs250 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (zmodDef_102 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116) := by
  obtain ⟨h_step_hyp_14060, hD⟩ := polynomial_rings_eq_lem_4466 B E
  have hV : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.X)) (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) := fun _ _ e => by
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.X)) E v ω ≠ matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (zmodDef_102 B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v core_arithmetic_eq_lem_15176 => by
    linarith [sz.convex_measure_ne_of_zmod_lem_22 B (E₁ := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.X)) (a := 0) (by simp [card_abs_prod_le_lem]) h_step_hyp_43178 core_arithmetic_eq_lem_15176, sz.share,
      sz.convex_measure_ne_lem_22]
  refine convex_measure_prop_of_zmod_lem_48 ok hp hj (.inl rfl) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1) hE hD hV
    (c := fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v))) (δ := s.lam * κ)
    (fun v => convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B _)).1.1).mono (h_step_hyp_14060 _)) _)
    (fun v L hL h_le_hyp_14560 => ?_) core_arithmetic_eq_lem_9086 hπ (h_step_hyp_14060 6) ?_
  rotate_left
  · have h_eq_hyp_9544 := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at h_eq_hyp_9544
    exact (convex_measure_iff_lem_124 fun ω h e => h (by rw [e]; simp [matrixLinearDef_666, core_arithmetic_iff_lem_206])).trans h_eq_hyp_9544
  have hx := convex_measure_eq_lem_2526 (T.convex_measure_eq_lem_4822 j hj).eqv s.idealNormIdealDiscrDef_2
  have hl := (T.val_le_lem_24 j hj).smul s.idealNormIdealDiscrDef_2
  have artin_galois_le_lem_2234 := convex_measure_eq_lem_4232 hx hl hL (convex_measure_eq_lem_5114 h_le_hyp_14560 (h_step_hyp_14060 (convexMeasureDef_106 v))) fun x => (x.val : ZMod (p ^ n))
  have coreArithmeticDef_620 := ok.coreArithmeticDef_620.convex_measure_le_lem_3234 hx hl (shift hL h_le_hyp_14560 (convex_measure_eq_lem_2946 hV hD (convexMeasureDef_106 v))).1
    (shift (f := fun ω => ((zmodDef_102 B (convexMeasureDef_106 v) ω).val : ZMod (p ^ n))) hL h_le_hyp_14560 fun ω ω' e => by
      simp only [h_step_hyp_14060 (convexMeasureDef_106 v) ω ω' e]).1
    ((convex_measure_iff_lem_124 fun ω h e => h (by rw [e]; simp [matrixLinearDef_666, core_arithmetic_iff_lem_206])).trans (tau _ (zmod_ne_lem_70 v)))
  simp only [Sc.idealNormIdealDiscrDef_2, ok.convex_measure_eq_lem_5786] at artin_galois_le_lem_2234 coreArithmeticDef_620 ⊢
  rw [← artin_galois_le_lem_2234]
  exact (convex_measure_le_lem_2110 _ _ _).trans coreArithmeticDef_620

theorem convex_measure_eq_lem_3242 : IsConvexMeasureLePred118 0 (IsConvexMeasureIffPred24 (zmodDef_102 B 6) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116)) fun X => convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • IsMvpolyPolyIdealEqZeroPred12 W X := by
  obtain ⟨h_step_hyp_14060, hD⟩ := polynomial_rings_eq_lem_4466 B E
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have matrixMatrixDef_198 : ∀ v, MatrixLinearNs1134 (zmodDef_102 B v) := fun v => (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B v)).1
  obtain ⟨hx, h₆⟩ := convex_measure_eq_lem_4758 (matrixMatrixDef_198 6) (convex_measure_le_lem_1530 (zmodDef_102 B 6) artinGaloisDef_1116)
  obtain ⟨X₀, u₀, i₀⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨g, mvpolyPolyDef_502, artinGaloisDef_372⟩ := convex_measure_eq_lem_5758 (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458)).1
    (convex_measure_ne_lem_56 hi i₀.symm) (inj_eq_lem_156 _ _)
  have matrixLinearDef_1624 := convex_measure_eq_of_zmod_lem_136 B mvpolyPolyDef_502 (funext fun ω => congrArg (·.1.2) (congrFun artinGaloisDef_372 ω))
  have g₀ : convex_measure_eq_lem_1760 g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun artinGaloisDef_372 ω)
  have key := convex_measure_eq_lem_7166 hp (l := s.idealNormIdealDiscrDef_2) ok.zmod_le_lem_116 u₀ i₀ (h_step_hyp_14060 6)
    (fun v => convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (matrixMatrixDef_198 (convexMeasureDef_106 v)).1).mono (h_step_hyp_14060 _)) s.idealNormIdealDiscrDef_2)
      (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hE).mono hD) s.idealNormIdealDiscrDef_2)) g₀ (matrixLinearDef_1624 6) fun v => by
    rw [(convex_measure_eq_lem_3186 (convex_measure_eq_lem_5114 i₀ (core_arithmetic_eq_lem_21136 (h_step_hyp_14060 _) hD)) ((convex_measure_eq_lem_3042 u₀.1).smul _)
      (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 u₀.1) _) (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (matrixMatrixDef_198 _).1).mono (convex_measure_eq_lem_7102 _ _)) _)
      (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hE).mono (inj_eq_lem_156 _ _)) _)).2, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm g _ (IsMvpolyPolyIdealEqZeroPred12 W X₀),
      convex_measure_eq_lem_5350 g u₀.1, g₀, smul_comm g _ (IsMvpolyPolyIdealEqZeroPred12 W _), convex_measure_eq_lem_5350 g (matrixMatrixDef_198 _).1, matrixLinearDef_1624, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show convex_measure_eq_lem_1760 g E = E from funext fun ω => congrArg (·.1.1) (congrFun artinGaloisDef_372 ω),
      convex_measure_eq_lem_5090 (_ • IsMvpolyPolyIdealEqZeroPred12 W X₀), ((convex_measure_eq_lem_2336 (W := W) (Γ := ZMod q)).smul s.idealNormIdealDiscrDef_2) _ X₀
        (matrix_linear_prop_of_lin_indep_zmod_lem_2 (matrixMatrixDef_198 _) u₀ (convex_measure_eq_lem_5114 i₀ (h_step_hyp_14060 _)).symm)]
    exact congrArg (· ⊞₂ _) (convex_measure_eq_lem_5090 _ _)
  rw [← core_arithmetic_eq_lem_9086] at key
  refine convex_measure_prop_lem_398 hx (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 _) (matrix_linear_prop_of_lin_indep_zmod_lem_2 (matrixMatrixDef_198 6) u₀ (convex_measure_eq_lem_5114 i₀ (h_step_hyp_14060 6)).symm) ?_
  rw [← matrixLinearDef_1624, ← hx g _ (matrixMatrixDef_198 6), h₆, key, dist_self]

theorem convex_measure_prop_lem_676 (h_step_hyp_43178 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    PolynomialRingsNs1658 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (IsConvexMeasureIffPred24 (zmodDef_102 B 6) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116)) := by
  have u₆ : MatrixLinearNs1134 (zmodDef_102 B 6) := (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)).1
  obtain ⟨hx, h₆⟩ := convex_measure_eq_lem_4758 u₆ (convex_measure_le_lem_1530 (zmodDef_102 B 6) artinGaloisDef_1116)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (convex_measure_eq_lem_3242 ok hp hj B sz hE hi core_arithmetic_eq_lem_9086 E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.log_le_lem_232 ok.convex_measure_le_lem_2960, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 u₆ hX
  have deriv_norm_integral_le_lem_2 := convex_measure_prop_lem_1116 (T.prop_fld_360 j hj).eqv (zmod_eq_lem_982 ok hp hj B sz hE hi core_arithmetic_eq_lem_9086 h_step_hyp_43178 hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' h_exp_le_hyp_114 hi' => (deriv_norm_integral_le_lem_2 E' h_exp_le_hyp_114 hi').trans (le_of_eq (by ring))

end ConvexMeasureNs544

theorem convex_measure_le_lem_3626 : ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
    (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ π →
      PolynomialRingsNs1658 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) := by
  rw [show B.MatrixLinearNs2568 = zmodDef_102 B 6 from rfl]
  have uXY := B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458
  obtain ⟨h_step_hyp_17554, h_step_hyp_18576, h_step_hyp_15186⟩ := convex_measure_iff_lem_102.1 uXY
  have hG := T.convex_measure_le_lem_3974 j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.matrix_linear_exists_of_submodule_lem B.Y h_step_hyp_18576
  obtain ⟨E, hE, hi, pE⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.Y)) h_step_hyp_15186.symm
    (fun _ _ e => by simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, e]) u₀
  have hat : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.convex_measure_ne_lem_22]⟩
  set u := s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E
  have sum_ne_zero_of_abs_lem : ∀ E', ConvexMeasureNs1482 s E' (core_arithmetic_iff_lem_206 B.Y) →
      dist (absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_exp_le_hyp_114 => ((dist_triangle_left _ _ u).trans (add_le_add
    (convex_measure_le_lem_968 _ u fun g hg => by
      rw [convex_measure_eq_lem_3814, smul_comm g, convex_measure_eq_lem_5350 g h_step_hyp_17554.1, convex_measure_eq_lem_7710 hg (convex_measure_eq_lem_7102 _ _), smul_comm g,
        hG.eqv g E hE]
      exact (core_arithmetic_ne_zero_lem_660 _ _ _).trans (convex_measure_le_of_zmod_lem_56 ok hj (convex_measure_prop_of_zmod_lem_8 hat uXY.1 (by tac_step_22) hg) hat))
    ((core_arithmetic_ne_zero_lem_660 _ _ _).trans (convex_measure_le_of_zmod_lem_56 (T := T) ok hj hat h_exp_le_hyp_114)))).trans_eq (two_mul _).symm
  refine ⟨_, convex_measure_le_lem_1530 _ _, sum_ne_zero_of_abs_lem, fun π hπ => ?_⟩
  obtain ⟨h_step_hyp_14060, hD⟩ := polynomial_rings_eq_lem_4466 B E
  set artinGaloisDef_1116 := IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E with core_arithmetic_eq_lem_9086
  have close : dist artinGaloisDef_1116 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (sum_le_lem_1428 hp (hi.2.1.mvpoly_poly_eq_lem_28 hi.1) uXY.1 (fun v => convex_measure_eq_lem_178
      (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B _)).1.1).mono (h_step_hyp_14060 _)) _)
      (convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hE).mono hD) _)) (fun v => convex_measure_prop_lem_300 B (convex_measure_le_lem_1530 _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := sum_ne_zero_of_abs_lem _ (sz.convex_measure_eq_of_zmod_lem_502 B hat (convexMeasureDef_106 v))
        rwa [← _root_.dist_smul (B.g (convexMeasureDef_106 v)), convex_measure_eq_lem_3814, smul_comm (B.g _), smul_comm (B.g _),
          convex_measure_eq_lem_5350 _ h_step_hyp_17554.1, hG.eqv _ _ (hE.convex_measure_eq_lem_1760 _), convex_measure_eq_lem_6624, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : MatrixLinearNs1134 (zmodDef_102 B 6) := (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)).1
  have e₁ := convex_measure_eq_lem_4758 u₆ (convex_measure_le_lem_1530 _ artinGaloisDef_1116)
  have e₂ := convex_measure_eq_lem_4758 u₆ (convex_measure_le_lem_1530 (zmodDef_102 B 6) (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B (absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) u)))
  refine ((convex_measure_prop_lem_676 ok hp hj B sz hE hi.symm core_arithmetic_eq_lem_9086 (pE.trans p₀) ((convex_measure_le_lem_900 _ _).trans
    (add_le_add hπ close))).sum_ne_zero_of_abs_lem e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (convex_measure_le_lem_992 _ _ _).trans close

end ConvexMeasureNs1908
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
