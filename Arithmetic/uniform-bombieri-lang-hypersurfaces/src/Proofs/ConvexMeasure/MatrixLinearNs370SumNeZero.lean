module

public import Proofs.ConvexMeasure.ConvexMeasureNs1908BoxConvexMeasureNs2232

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs506 ConvexMeasureNs1908

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {Γ Δ : Type} {n : ℕ}

theorem PolynomialRingsNs1658.sum_ne_zero_of_abs_lem {lam η : ℝ} {T : TowerConstants W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo h_step_hyp_1984 : (towerBound → ZMod q) → W.M.F}
    (h : PolynomialRingsNs1658 T j δ yo) (h' : Eqv h_step_hyp_1984) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) (hd : dist (yo X) (h_step_hyp_1984 X) ≤ e) :
    PolynomialRingsNs1658 T j (δ + 2 * e) h_step_hyp_1984 := by
  have all : ∀ X', MatrixLinearNs1134 X' → dist (yo X') (h_step_hyp_1984 X') ≤ e := fun X' hX' => (convex_measure_eq_lem_3600 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((core_arithmetic_ne_zero_lem_660 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.deriv_norm_integral_le_lem_2 X' hX' E hE hi)
      ((core_arithmetic_ne_zero_lem_660 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((convex_measure_le_lem_2110 _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (convex_measure_eq_lem_792 hE))) (h.up E E' hE)
      ((convex_measure_le_lem_2110 _ _ _).trans (all E (convex_measure_iff_lem_102.1 hE).1))).trans_eq ?_)
    ring

namespace ConvexMeasureNs1908
variable [W.IsDense]
omit [NeZero p] in
theorem convex_measure_eq_lem_7166 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_lt_hyp_82 : θ + ϱ = 3 * l) {X₀ C : towerBound → Γ}
    {Z : towerBound → Δ} (h₀ : MatrixLinearNs1134 X₀) (hi : Indep X₀ Z) (hC : IsConvexMeasureEqPred184 C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, ConvexMeasureConeNs2 Z (y v))
    {g : convexMeasureDef_312} (g₀ : convex_measure_eq_lem_1760 g X₀ = X₀) (polynomialRingsDef_228 : convex_measure_eq_lem_1760 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) = l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) :
    g • absDef_484 C (IsConvexMeasureLePred26 θ y) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ = absDef_484 C (IsConvexMeasureLePred26 θ y) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ := by
  have IsArtinGaloisExistsPred252 : ∀ c : ℝ≥0, ConvexMeasureConeNs2 X₀ (c • IsMvpolyPolyIdealEqZeroPred12 W X₀) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h₀.1)
  have split : (IsConvexMeasureLePred26 θ fun v => l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v) = ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ IsConvexMeasureLePred26 θ y := by
    rw [IsConvexMeasureLePred26, convex_measure_eq_of_inj_zmod_lem_14 (inj_zmod_mem_lem hp) h₀ hi hy, Nat.cast_ofNat, ← h_lt_hyp_82, convex_measure_eq_lem_570 h₀ hi (convex_measure_prop_of_inj_zmod_lem (inj_zmod_mem_lem hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := convex_measure_eq_lem_4742 hp (h₀.1.mvpoly_poly_eq_lem_28 hi.2.1) (y := fun v => l • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ y v)
    (fun v => convex_measure_eq_lem_178 ((IsArtinGaloisExistsPred252 l).mono (convex_measure_eq_lem_7102 _ _)) ((hy v).mono (inj_eq_lem_156 _ _))) θ g
  simp only [gy, split] at keep
  have part : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X₀ C) = mvpoly_poly_eq_lem_28 X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun polynomialRingsDef_228 ω)
  have := convex_measure_le_lem_1268 (g := g) (Z := mvpoly_poly_eq_lem_28 X₀ C) (part ▸ by tac_step_22) (part ▸ fun ω ω' e => ?_)
    (ϱ • IsMvpolyPolyIdealEqZeroPred12 W X₀ ⊞₂ IsConvexMeasureLePred26 θ y)
  · rw [keep, dist_self, dist_le_zero, convex_measure_eq_lem_5218 hi hC ((convex_measure_eq_lem_3042 h₀.1).smul ϱ) (IsArtinGaloisExistsPred252 ϱ) (convex_measure_prop_lem_1080 hp hi.2.1 hy θ),
      convex_measure_eq_lem_3814, IsArtinGaloisExistsPred252 ϱ g g₀] at this
    rw [convex_measure_eq_lem_5090, this, convex_measure_eq_lem_5090]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {κ ℓ : ℝ} (ok : ConvexMeasureSitesNs2 (p ^ n) s.lam s.IsConvexMeasureLePred (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : ConvexMeasureNs2232 s (p ^ n) q q')
include ok hj
omit hp in
theorem convex_measure_le_of_zmod_lem_56 {E E' : towerBound → ZMod (p ^ n)} {V : towerBound → ℤ} (h : ConvexMeasureNs1482 s E V) (h' : ConvexMeasureNs1482 s E' V) :
    dist (s.idealNormIdealDiscrDef_2 • T.G j E) (s.idealNormIdealDiscrDef_2 • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.idealNormIdealDiscrDef_2, ok.convex_measure_eq_lem_5786] using ok.coreArithmeticDef_620.convex_measure_le_lem_3234 (convex_measure_eq_lem_2526 (T.convex_measure_le_lem_3974 j hj.le).eqv s.idealNormIdealDiscrDef_2)
    ((T.convex_measure_prop_lem_922 j hj.le).smul s.idealNormIdealDiscrDef_2) h.1 h'.1 (convex_measure_ne_of_zmod_lem_6 h h')

include hp sz
section ConvexMeasureNs544
variable {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (hi : Indep B.X (mvpoly_poly_eq_lem_28 E B.Y)) {artinGaloisDef_1116 : W.M.F}
  (core_arithmetic_eq_lem_9086 : artinGaloisDef_1116 = IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E)
include hE hi core_arithmetic_eq_lem_9086
theorem zmod_eq_lem_982 (h_step_hyp_43178 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    ConvexMeasureNs250 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (zmodDef_102 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116) := by
  have h_eq_hyp_8082 := convex_measure_eq_lem_5402 B (convex_measure_eq_lem_7102 B.X (mvpoly_poly_eq_lem_28 E B.Y)) (convex_measure_eq_lem_1398 (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _))
  have h_step_hyp_31576 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) := by tac_step_22
  have h_step_hyp_37640 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.X)) (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) := by tac_step_22
  have small : ∀ v : ℕ, v ≤ 6 →
      card_abs_prod_le_lem (fun ω => mvpolyPolyDef_42 (matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.X)) E v ω ≠ ((zmodDef_102 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v core_arithmetic_eq_lem_15176 => by
    have := sz.convex_measure_ne_of_zmod_lem_22 B (abs_eq_zero_lem_78 (A := fun ω => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 B.X) ω ≠ _) fun _ h => h rfl).le h_step_hyp_43178 core_arithmetic_eq_lem_15176
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.convex_measure_ne_lem_22]
  have h_eq_hyp_7400 := small 6 le_rfl
  rw [Nat.cast_ofNat] at h_eq_hyp_7400
  refine convex_measure_prop_of_zmod_lem_48 ok hp hj (.inl rfl) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1) hE h_step_hyp_31576 h_step_hyp_37640 (c := fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v)))
    (fun v => convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (hi.1.convex_measure_eq_lem_1760 _)).mono (h_eq_hyp_8082 _)) _) (fun v L hL iL => ?_) core_arithmetic_eq_lem_9086 hπ (h_eq_hyp_8082 6) h_eq_hyp_7400
  have hf := convex_measure_eq_lem_2526 (T.convex_measure_eq_lem_4822 j hj).eqv s.idealNormIdealDiscrDef_2
  have le := (T.val_le_lem_24 j hj).smul s.idealNormIdealDiscrDef_2
  have convexMeasureDef_126 := convex_measure_eq_lem_4232 hf le hL (convex_measure_eq_lem_5114 iL (h_eq_hyp_8082 (convexMeasureDef_106 v))) fun x => (x.val : ZMod (p ^ n))
  have sumDef_256 := ok.coreArithmeticDef_620.convex_measure_le_lem_3234 hf le (shift hL iL (convex_measure_eq_lem_2946 h_step_hyp_37640 h_step_hyp_31576 (convexMeasureDef_106 v))).1
    (shift (f := fun ω => ((zmodDef_102 B (convexMeasureDef_106 v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h_eq_hyp_8082 _ _ _ e]).1
    ((convex_measure_iff_lem_124 fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (zmod_ne_lem_70 v)))
  rw [show (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam from ok.convex_measure_eq_lem_5786] at sumDef_256
  exact le_trans (convexMeasureDef_126 ▸ convex_measure_le_lem_2110 _ _ _) sumDef_256

theorem convex_measure_eq_lem_3242 : IsConvexMeasureLePred118 0 (IsConvexMeasureIffPred24 (zmodDef_102 B 6) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116)) fun X => convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • IsMvpolyPolyIdealEqZeroPred12 W X := by
  have h_eq_hyp_8082 := convex_measure_eq_lem_5402 B (convex_measure_eq_lem_7102 B.X (mvpoly_poly_eq_lem_28 E B.Y)) (convex_measure_eq_lem_1398 (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _))
  have h_step_hyp_17554 : ∀ v, MatrixLinearNs1134 (zmodDef_102 B v) := fun v => (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B v)).1
  have IsArtinGaloisExistsPred252 : ∀ v, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B v)) := fun v =>
    convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (h_step_hyp_17554 v).1).mono (h_eq_hyp_8082 v)) _
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X (mvpoly_poly_eq_lem_28 E B.Y)) (s.idealNormIdealDiscrDef_2 • T.G j E) :=
    convex_measure_eq_lem_7566 (((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem hE).mono (by tac_step_22)) _
  obtain ⟨X₀, h₀, i₀⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨g, mvpolyPolyDef_502, matrix_linear_mem_lem_962⟩ := convex_measure_eq_lem_5758 (f := X₀) (convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458)).1 (i₀.convex_measure_eq_lem_18 hi).2
    (convex_measure_eq_lem_7102 _ _)
  have g₀ : convex_measure_eq_lem_1760 g X₀ = X₀ := convex_measure_eq_lem_7710 matrix_linear_mem_lem_962 (convex_measure_eq_lem_7102 _ _)
  have mvpolyPolyDef_420 : convex_measure_eq_lem_1760 g E = E := convex_measure_eq_lem_7710 matrix_linear_mem_lem_962 (by tac_step_22)
  have matrixLinearDef_1624 := convex_measure_eq_of_zmod_lem_136 B mvpolyPolyDef_502 (convex_measure_eq_lem_7710 matrix_linear_mem_lem_962 (by tac_step_22))
  have h_step_hyp_26298 : ∀ v, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodDef_102 B v) X₀) := fun v => matrix_linear_prop_of_lin_indep_zmod_lem_2 (h_step_hyp_17554 v) h₀ (convex_measure_eq_lem_5114 i₀ (h_eq_hyp_8082 v)).symm
  have keep := convex_measure_eq_lem_7166 hp ok.zmod_le_lem_116 h₀ i₀ (h_eq_hyp_8082 6) (fun v => convex_measure_eq_lem_178 (IsArtinGaloisExistsPred252 (convexMeasureDef_106 v)) mvpolyPolyAbsDef_50) g₀ (matrixLinearDef_1624 6) fun v => by
    rw [(convex_measure_eq_lem_3186 i₀ ((convex_measure_eq_lem_3042 h₀.1).smul _) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h₀.1) _) (IsArtinGaloisExistsPred252 _) mvpolyPolyAbsDef_50).2, convex_measure_eq_lem_3814, Sc.idealNormIdealDiscrDef_2, ← convex_measure_eq_lem_5054,
      smul_comm g, smul_comm g, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g h₀.1, convex_measure_eq_lem_5350 g (h_step_hyp_17554 _).1, (T.convex_measure_le_lem_3974 j hj.le).eqv g _ hE, g₀, mvpolyPolyDef_420, matrixLinearDef_1624,
      convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W X₀), convex_measure_eq_lem_2336 _ _ (h_step_hyp_26298 _), convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W X₀)]
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 (h_step_hyp_17554 6) (convex_measure_le_lem_1530 (zmodDef_102 B 6) artinGaloisDef_1116)
  refine convex_measure_prop_lem_398 eqv (convex_measure_eq_lem_2526 convex_measure_eq_zero_lem_496 _) (h_step_hyp_26298 6) ?_
  rw [← matrixLinearDef_1624, convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ artinGaloisDef_1116), base, core_arithmetic_eq_lem_9086, keep, dist_self]

theorem convex_measure_prop_lem_676 (h_step_hyp_43178 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : norm_integral_eq_of_measurable_lem (absDef_564 artinGaloisDef_1116) ≤ π) :
    PolynomialRingsNs1658 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (IsConvexMeasureIffPred24 (zmodDef_102 B 6) (absDef_484 (zmodDef_102 B 6) artinGaloisDef_1116)) := by
  have h_step_hyp_17554 := (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)).1
  refine ⟨(convex_measure_eq_lem_4758 h_step_hyp_17554 (convex_measure_le_lem_1530 _ artinGaloisDef_1116)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (convex_measure_eq_lem_3242 ok hp hj B sz hE hi core_arithmetic_eq_lem_9086 X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 h_step_hyp_17554 hX'
    rw [convex_measure_exists_lem_258 (convex_measure_le_lem_1530 _ artinGaloisDef_1116)]
    exact (convex_measure_prop_lem_1116 (T.prop_fld_360 j hj).eqv (zmod_eq_lem_982 ok hp hj B sz hE hi core_arithmetic_eq_lem_9086 h_step_hyp_43178 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.log_le_lem_232
    have := ok.convex_measure_le_lem_2960
    positivity
end ConvexMeasureNs544

theorem convex_measure_le_lem_3626 : ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
    (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ π →
      PolynomialRingsNs1658 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) := by
  have uXY := B.deriv_norm_eventually_lem sz.two sz.core_arithmetic_eq_lem_9458
  obtain ⟨h_step_hyp_17554, h_step_hyp_18576, h_step_hyp_15186⟩ := convex_measure_iff_lem_102.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.matrix_linear_exists_of_submodule_lem B.Y h_step_hyp_18576
  obtain ⟨E, hE, hi, pE⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B.Y)) h_step_hyp_15186.symm (by tac_step_22) h₀
  have hat : ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.convex_measure_ne_lem_22])⟩
  set z := absDef_484 (mvpoly_poly_eq_lem_28 B.X B.Y) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E)
  have abelianHeightsDef_16 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z := convex_measure_le_lem_1530 _ _
  have sum_ne_zero_of_abs_lem : ∀ E', ConvexMeasureNs1482 s E' (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_exp_le_hyp_114 => by
      have h₁ := convex_measure_le_lem_968 (mvpoly_poly_eq_lem_28 B.X B.Y) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_17554.1) _ g (convex_measure_eq_lem_7710 hg (convex_measure_eq_lem_7102 _ _)), smul_comm g,
          (T.convex_measure_le_lem_3974 j hj.le).eqv g _ hE]
        exact (core_arithmetic_ne_zero_lem_660 _ _ _).trans (convex_measure_le_of_zmod_lem_56 ok hj (convex_measure_prop_of_zmod_lem_8 hat uXY.1 (by tac_step_22) hg) hat)
      have h₂ := (core_arithmetic_ne_zero_lem_660 (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X) _ _).trans (convex_measure_le_of_zmod_lem_56 (T := T) ok hj hat h_exp_le_hyp_114)
      linarith [dist_triangle_left z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E') (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E)]
  refine ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, fun π hπ => ?_⟩
  set artinGaloisDef_1116 := IsConvexMeasureLePred26 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) fun v => s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_102 B (convexMeasureDef_106 v)) ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E with core_arithmetic_eq_lem_9086
  have h_eq_hyp_3028 := (convex_measure_iff_lem_102.1 (sz.convex_measure_eq_lem_2300 B 6)).1
  have close : dist artinGaloisDef_1116 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (sum_le_lem_1428 hp (uXY.1.mvpoly_poly_eq_lem_28 hE.1) uXY.1 (fun v => convex_measure_eq_lem_178 (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (h_step_hyp_17554.1.convex_measure_eq_lem_1760 _)).mono
      (convex_measure_eq_lem_1398 (convex_measure_eq_lem_5402 B (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) _) (convex_measure_eq_lem_7102 _ _))) _)
      (convex_measure_eq_lem_7566 (((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem hE).mono (inj_eq_lem_156 _ _)) _)) (fun v => convex_measure_prop_lem_300 B abelianHeightsDef_16 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := sum_ne_zero_of_abs_lem _ (sz.convex_measure_eq_of_zmod_lem_502 B hat (convexMeasureDef_106 v))
    rwa [← _root_.dist_smul (B.g (convexMeasureDef_106 v)), convex_measure_eq_lem_3814, smul_comm (B.g _), smul_comm (B.g _), convex_measure_eq_lem_5350 _ h_step_hyp_17554.1,
      (T.convex_measure_le_lem_3974 j hj.le).eqv _ _ (hE.convex_measure_eq_lem_1760 _), convex_measure_eq_lem_6624, dist_comm] at this
  have main := convex_measure_prop_lem_676 ok hp hj B sz hE hi.symm core_arithmetic_eq_lem_9086 (pE.trans p₀) ((convex_measure_le_lem_900 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := convex_measure_eq_lem_4758 h_eq_hyp_3028 (convex_measure_le_lem_1530 (zmodDef_102 B 6) (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))
  refine (main.sum_ne_zero_of_abs_lem eqv h_eq_hyp_3028 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (convex_measure_eq_lem_4758 h_eq_hyp_3028 (convex_measure_le_lem_1530 _ artinGaloisDef_1116)).2]
  exact (convex_measure_le_lem_992 _ _ _).trans close

end ConvexMeasureNs1908
end PlacedTensorLiouville.MatrixLinearNs370
