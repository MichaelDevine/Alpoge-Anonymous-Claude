module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308VarsConvexMeasureEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_7626 combinatorics_graph_eq_lem_4516 convex_measure_eq_lem_982)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308 (convex_measure_eq_lem_178 convex_measure_prop_lem_742)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {Γ Δ Θ : Type}

theorem core_arithmetic_eq_lem_21136 {Γ' : Type} {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Γ'} (hA : IsConvexMeasureEqPred184 A Z)
    (hB : IsConvexMeasureEqPred184 B Z) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem convex_measure_eq_lem_2168 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {A : towerBound → Γ}
    {B : towerBound → Δ} {Z : towerBound → Θ} (hA : Indep A (mvpoly_poly_eq_lem_28 B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (sum_le_lem_288 : ConvexMeasureConeNs14 a) (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b) (fb : ConvexMeasureConeNs2 B b) (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (fd : ConvexMeasureConeNs2 Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono core_arithmetic_eq_lem_17244 fun _ _ e => (Prod.mk.inj e).1
  exact (convex_measure_eq_lem_7626 (hA.convex_measure_eq_lem_18 hB).1 sum_le_lem_288 nb ((convex_measure_eq_lem_350 hAB sum_le_lem_288 fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) polynomial_rings_eq_lem_7266
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants W n lam η} {j : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)}

abbrev MatrixLinearNs1182 (T : TowerConstants W n lam η) (j : ℕ) (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem convex_measure_prop_lem_1318 {Z : towerBound → Θ} (h₁ : MatrixLinearNs1134 E₁) (hi : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ Z)) (s : ℤ) :
    MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ s) ∧ Indep (mvpolyPolyDef_42 E₁ E₂ s) (mvpoly_poly_eq_lem_28 E₂ Z) :=
  hi.wittSubspaceDef_454 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem convex_measure_eq_lem_7176 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem convex_measure_prop_lem_1560 (hj : j < n) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) :
    ConvexMeasureConeNs14 (MatrixLinearNs1182 T j E₁ E₂ s) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (MatrixLinearNs1182 T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 h s)
  have matrixMatrixDef_222 := (T.prop_fld_360 j hj).eqv.polynomial_rings_exists_lem hL
  have mvpolyPolyAbsDef_50 := convex_measure_eq_lem_7566 ((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h₂) (convexMeasureDef_912 η lam)
  refine ⟨(convex_measure_eq_lem_350 hi ((T.prop_fld_360 j hj).coreArithmeticDef_824 _ hL) matrixMatrixDef_222 mvpolyPolyAbsDef_50).2 (((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h₂).smul _),
    convex_measure_eq_lem_178 (matrixMatrixDef_222.mono fun _ _ e => ?_) (mvpolyPolyAbsDef_50.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [mvpolyPolyDef_42, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F} {X : towerBound → ZMod q} {Z : towerBound → Θ}

abbrev tensor_liouville_le_lem_2 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem convex_measure_prop_of_zmod_lem_132 (hj : j < n) (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z)
    {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) (artinGaloisDef_1418 : IsConvexMeasureEqPred184 E Z) (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂)
    (i₁ : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z))) (i₂ : Indep E₂ (mvpoly_poly_eq_lem_28 X Z)) {g : convexMeasureDef_312}
    (g₁ : convex_measure_eq_lem_1760 g E₁ = fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω))
    (g₂ : convex_measure_eq_lem_1760 g E₂ = fun ω => E₂ ω + E ω) (artinGaloisDef_372 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Z) = mvpoly_poly_eq_lem_28 X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p n (X ω) + s * E ω ≠ tensor_liouville_le_lem_2 p n (mvpolyPolyDef_12 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (MatrixLinearNs1182 T j E₁ E₂ s ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E)))
      (MatrixLinearNs1182 T j E₁ E₂ s ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E)) ≤ δ + κ := by
  set V := mvpolyPolyDef_12 X fun ω => f (Z ω)
  set L := mvpolyPolyDef_42 E₁ E₂ s
  set L' : towerBound → ZMod (p ^ n) := fun ω => L ω + tensor_liouville_le_lem_2 p n (V ω)
  set c := convexMeasureDef_912 η lam
  have hq := T.prop_fld_360 j hj
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have h_step_hyp_38450 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 X Z) := fun _ _ e => artinGaloisDef_1418 _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := convex_measure_prop_lem_1318 (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := convex_measure_eq_lem_6956 hX hi f
  have polynomial_rings_eq_lem_1896 := (h.eqv.polynomial_rings_exists_lem hV).mono (convex_measure_eq_lem_260 f)
  have h_eq_hyp_1988 := convex_measure_eq_lem_7566 ((hG.eqv.polynomial_rings_exists_lem hE).mono h_step_hyp_38450) c
  have h_step_hyp_13874 : Indep L V := iL.mono core_arithmetic_eq_lem_17244 fun _ _ e => convex_measure_eq_lem_260 f _ _ (Prod.mk.inj e).2
  have sum_ne_zero_of_abs_lem : dist (T.q j (convex_measure_eq_lem_1760 g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := h_step_hyp_13874.wittSubspaceDef_454 hL fun v => Equiv.addRight (tensor_liouville_le_lem_2 p n v)
    refine mod _ _ (hL.convex_measure_eq_lem_1760 g) hL' (le_of_eq_of_le (congrArg card_abs_prod_le_lem (funext fun ω => propext ?_)) wrap)
    rw [show convex_measure_eq_lem_1760 g L = mvpolyPolyDef_42 (convex_measure_eq_lem_1760 g E₁) (convex_measure_eq_lem_1760 g E₂) s from rfl, g₁, g₂]
    simp only [L', L, mvpolyPolyDef_42]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [MatrixLinearNs1182, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, polynomial_rings_eq_lem_1896 g artinGaloisDef_372, h_eq_hyp_1988 g artinGaloisDef_372, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    convex_measure_eq_lem_2168 (artinGaloisDef_372 ▸ iL.convex_measure_eq_lem_1760 g) (artinGaloisDef_372 ▸ i₂.convex_measure_eq_lem_1760 g) (hq.coreArithmeticDef_824 _ (hL.convex_measure_eq_lem_1760 g)) (hq.eqv.polynomial_rings_exists_lem (hL.convex_measure_eq_lem_1760 g))
      ((hG.coreArithmeticDef_824 _ (h₂.convex_measure_eq_lem_1760 g)).smul c) (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem (h₂.convex_measure_eq_lem_1760 g)) c) polynomial_rings_eq_lem_1896 h_eq_hyp_1988,
    convex_measure_eq_lem_2168 iL i₂ (hq.coreArithmeticDef_824 _ hL) (hq.eqv.polynomial_rings_exists_lem hL) ((hG.coreArithmeticDef_824 _ h₂).smul c)
      (convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h₂) c) polynomial_rings_eq_lem_1896 h_eq_hyp_1988, g₂,
    (T.prop_fld_906 j hj.le).smul c E₂ E (convex_measure_iff_lem_102.2 ⟨h₂, hE, i₂.mono core_arithmetic_eq_lem_17244 h_step_hyp_38450⟩)]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (convex_measure_eq_lem_1760 g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    convex_measure_eq_lem_7224 (T.q j (convex_measure_eq_lem_1760 g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.deriv_norm_integral_le_lem_2 V hV L hL h_step_hyp_13874]

omit [NeZero q] in
theorem convex_measure_le_lem_4026 (hj : j < n) (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂)
    (i₁ : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z))) (i₂ : Indep E₂ (mvpoly_poly_eq_lem_28 X Z)) {g : convexMeasureDef_312}
    (g₁ : convex_measure_eq_lem_1760 g E₁ = fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω))
    (mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g X = X) {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) ⊞₂ absDef_484 X u) (T.q j E₁ ⊞₂ absDef_484 X u) ≤
      dist (g • (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u)) (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.prop_fld_360 j hj
  have hG := T.convex_measure_le_lem_3974 j hj.le
  have matrixMatrixDef_222 := hq.eqv.polynomial_rings_exists_lem h₁
  have mvpolyPolyAbsDef_50 := convex_measure_eq_lem_7566 (hG.eqv.polynomial_rings_exists_lem h₂) (convexMeasureDef_912 η lam)
  have h_step_hyp_2116 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z)) (convexMeasureDef_912 η lam • T.G j E₂) :=
    mvpolyPolyAbsDef_50.mono fun _ _ e => (Prod.mk.inj e).1
  have matrixLinearDef_580 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have convexMeasureDef_642 : mvpolyPolyDef_42 E₁ E₂ 0 = E₁ := funext fun ω => by simp [mvpolyPolyDef_42]
  have split : absDef_484 (mvpoly_poly_eq_lem_28 E₁ X) (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ absDef_484 X u := by
    rw [MatrixLinearNs1182, convexMeasureDef_642, ← (convex_measure_eq_lem_3186 i₁ (hq.coreArithmeticDef_824 _ h₁) matrixMatrixDef_222 h_step_hyp_2116 matrixLinearDef_580).2,
      convex_measure_eq_lem_5218 i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.coreArithmeticDef_824 _ h₁) matrixMatrixDef_222
        (convex_measure_eq_lem_178 h_step_hyp_2116 matrixLinearDef_580),
      convex_measure_eq_lem_982 i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.coreArithmeticDef_824 _ h₂).smul _) mvpolyPolyAbsDef_50 hu]
  have mvpolyPolyDef_312 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E₁ X) = mvpoly_poly_eq_lem_28 (fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvpolyPolyDef_502 ω)
  have h_step_hyp_3792 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E₁ X) (convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E₁ X)) := by
    rw [mvpolyPolyDef_312]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E₁ X)) (mvpoly_poly_eq_lem_28 E₁ X) := by rw [mvpolyPolyDef_312]; intro ω ω' e; simp_all
  have IsSumEqZeroPred6 := convex_measure_le_lem_2418 h_step_hyp_3792 back (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, convex_measure_eq_lem_3814, hq.eqv g E₁ h₁, g₁, convex_measure_le_lem_1530 X u g mvpolyPolyDef_502] at IsSumEqZeroPred6

theorem convex_measure_prop_of_zmod_lem_54 (hj : j < n) (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : ConvexMeasureNs832 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u)
    (hs : CombinatoricsGraphNs2 L ν ϑ R τ D (mvpoly_poly_eq_lem_28 X Z) (fun i => yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → dist (MatrixLinearNs1182 T j E₁ E₂ s) ((MatrixLinearNs1182 T j E₁ E₂ s).convex_measure_le_lem_8 a) ≤ τ)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ R ∧ L.integralDef_50 χ ≠ ∞ ∧
      ϑ * (L.integralDef_50 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.artin_galois_eventually_lem_124 (s : AlgebraicClosure (ZMod p)) χ) (MatrixLinearNs1182 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p n (X ω) + c i * ε (Z ω) ≠
      tensor_liouville_le_lem_2 p n (mvpolyPolyDef_12 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : towerBound → ZMod q) (hX' : MatrixLinearNs1134 X') :
    ConvexMeasureNs250 (δ + κ + 4 * τ + D) (T.q j) X' (tensor_liouville_le_lem_2 p n) (IsConvexMeasureIffPred24 X (absDef_484 X u) X') := by
  obtain ⟨F, hF, h_step_hyp_48996⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  set F₁ : towerBound → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : towerBound → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F₁ F₂) := hF
  have h_step_hyp_3442 : Indep (mvpoly_poly_eq_lem_28 F₁ F₂) (mvpoly_poly_eq_lem_28 X Z) := h_step_hyp_48996
  obtain ⟨h₁, h₂, h₁₂⟩ := convex_measure_iff_lem_102.1 hF'
  have i₁ : Indep F₁ (mvpoly_poly_eq_lem_28 F₂ (mvpoly_poly_eq_lem_28 X Z)) := (h_step_hyp_3442.symm.convex_measure_eq_lem_18 h₁₂).2.mono core_arithmetic_eq_lem_17244
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (mvpoly_poly_eq_lem_28 X Z) := h_step_hyp_3442.mono (fun _ _ e => (Prod.mk.inj e).2) core_arithmetic_eq_lem_17244
  obtain ⟨g, diffOnDiffProdDef, artinGaloisDef_372⟩ := combinatorics_graph_eq_lem_4516 hF' h_step_hyp_3442 fun v => Equiv.addRight (tensor_liouville_le_lem_2 p n v.1, ε v.2)
  have g₁ : convex_measure_eq_lem_1760 g F₁ = fun ω => F₁ ω + tensor_liouville_le_lem_2 p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun diffOnDiffProdDef ω)
  have g₂ : convex_measure_eq_lem_1760 g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun diffOnDiffProdDef ω)
  obtain ⟨χ, hχ, fin, dg, sum_ne_zero_of_abs_lem⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem F₁ F₂ hF'
  set G := convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => MatrixLinearNs1182 T j F₁ F₂ (c i)) (fun i => (MatrixLinearNs1182 T j F₁ F₂ (c i)).convex_measure_le_lem_8 a)
    (MatrixLinearNs1182 T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF h_step_hyp_48996
    (fun i => ⟨(convex_measure_prop_lem_1560 hj hF' _).1, (convex_measure_prop_lem_1560 hj hF' _).2, (convex_measure_eq_lem_1712 a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (convex_measure_prop_lem_1560 hj hF' 0).1 (convex_measure_prop_lem_1560 hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact sum_ne_zero_of_abs_lem (c i))
    (by have := sum_ne_zero_of_abs_lem 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (mvpolyPolyDef_12 X fun ω => f i (Z ω))
      set x := MatrixLinearNs1182 T j F₁ F₂ (c i)
      linarith [convex_measure_le_lem_2070 g (x.convex_measure_le_lem_8 a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        convex_measure_eq_lem_7224 (x.convex_measure_le_lem_8 a) (V ⊞₂ y) x (V ⊞₂ G), convex_measure_eq_lem_7224 V y V G, dist_comm x (x.convex_measure_le_lem_8 a),
        clip F₁ F₂ (c i) hF', convex_measure_prop_of_zmod_lem_132 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          artinGaloisDef_372 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X u)
  refine convex_measure_prop_lem_742 (T.prop_fld_360 j hj).eqv eqv (E := F₁)
    (convex_measure_iff_lem_102.2 ⟨h₁, hX, i₁.mono core_arithmetic_eq_lem_17244 fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [convex_measure_le_lem_4026 (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) artinGaloisDef_372) hu]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
