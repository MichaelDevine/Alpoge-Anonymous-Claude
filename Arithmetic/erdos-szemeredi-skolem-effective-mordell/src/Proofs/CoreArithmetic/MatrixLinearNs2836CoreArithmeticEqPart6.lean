module
public import Proofs.PolynomialRings.PolynomialRingsNs806PolynomialRings614
public import Proofs.CoreArithmetic.CoreArithmeticNs758MatrixDetEq

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open CoreArithmeticNs758 PolynomialRingsNs806

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}

private theorem core_arithmetic_eq_zero_lem_460 {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem core_arithmetic_ne_zero_lem_482 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : ConvexMeasureNs1584 F B) (a : Fin g) :
    algebraMap B K (π.mvpolyPolyIdealDef a) ≠ 0 ∧ F.scale (algebraMap B K (π.mvpolyPolyIdealDef a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.val_fld_3212 + g * F.val_fld_4926) *
        algebraMap B K (π.mvpolyPolyIdealDef a) := by
  have hm : algebraMap B K (π.prop_fld_930.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.polynomial_rings_eq_lem_3164, ← IsScalarTower.algebraMap_apply]
  unfold ConvexMeasureNs1584.mvpolyPolyIdealDef polynomialRingsDef_886
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (matrix_eq_lem_1790 R K g F B π).1 π.base⟩
    have := π.val_fld_2844.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem core_arithmetic_ne_zero_lem_352 {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : ConvexMeasureNs1584 F B) (hg : 0 < g) (hc : F.val_fld_4926 = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (matrix_eq_lem_1790 R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.val_fld_2844.map (algebraMap B K)
  rw [π.polynomial_rings_eq_lem_3164, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem deg_mem_lem_2 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : ConvexMeasureNs1584 F B) {𝒟 : MatrixLinearStruct340 F B T}
    (hs : π.CombinatoricsGraphNs192 𝒟) {Γ : 𝒟.DegDegStruct} (hΓ : IsDegIffPred4 Γ) (hg : 0 < g)
    (hc : F.val_fld_4926 = 1) (a : Fin g) {d : ℤ} {v : convexMeasureDef_208 B F.coord} (core_arithmetic_eq_lem_15176 : v ∈ Γ.degree d) :
    𝒟.val_fld_3152 a v ∈ Γ.degree (d + matrixLinearDef_1494 F a) := by
  rw [hΓ.2] at core_arithmetic_eq_lem_15176 ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have mvpoly_poly_supp_mem_lem_114 := (matrix_eq_lem_1790 R K g F B π).2 π.base a (v : K)
  rw [core_arithmetic_eq_lem_15176, Derivation.leibniz, core_arithmetic_eq_zero_lem_460, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (core_arithmetic_ne_zero_lem_482 π a).2] at mvpoly_poly_supp_mem_lem_114
  have h2 := core_arithmetic_ne_zero_lem_352 π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (core_arithmetic_ne_zero_lem_482 π a).1)
  rw [mvpoly_poly_supp_mem_lem_114]
  simp only [← zpow_natCast]
  have matrix_linear_eq_lem_5150 : (2 : K) ^ ((F.val_fld_3212 + (g - 1) * F.val_fld_4926 : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.val_fld_3212 + g * F.val_fld_4926 : ℕ)) : ℤ) *
        2 ^ (d + matrixLinearDef_1494 F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold matrixLinearDef_1494
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.mvpolyPolyIdealDef a) * ((𝒟.val_fld_3152 a v : convexMeasureDef_208 B F.coord) : K)) * matrix_linear_eq_lem_5150

private theorem sum_eq_lem_2500 {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem core_arithmetic_eq_of_sum_lem_82 {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.MatrixLinearNs112 k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem core_arithmetic_prop_lem_524 (P : MatrixLinearNs2852 ρ h (FractionRing ρ.Red)) (Γ : P.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct)
    (hΓ : letI := P.algebra; IsDegIffPred4 (𝒟 := P.schemesCurvesDef_320) Γ) (hg : 0 < g)
    (hc : F.val_fld_4926 = 1) (t : kˣ) (φ : P.convexMeasureDef_26.MatrixLinearNs2736 Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ matrixLinearDef_1494 F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ matrixLinearDef_1494 F a)) •
        P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a v) := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.deg_eq_fld_2]; trivial
    induction core_arithmetic_eq_lem_15176 using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.sum_eq_fld b (P.convexMeasureDef_26.schemesCurvesDef_320.red x)
      have hfr : ∀ a, P.convexMeasureDef_26.schemesCurvesDef_320.field a (P.convexMeasureDef_26.schemesCurvesDef_320.red x) =
          P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a x) := fun a => P.convexMeasureDef_26.schemesCurvesDef_320.prop_fld_162 a x
      rw [φ.deg_mem_fld d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.convexMeasureDef_26.schemesCurvesDef_320.field a (P.convexMeasureDef_26.schemesCurvesDef_320.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + matrixLinearDef_1494 F a)) •
            P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a x)) := fun a _ => by
        rw [hfr, φ.deg_mem_fld _ _ (by
          letI := P.algebra
          exact deg_mem_lem_2 P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have h_step_hyp_36960 : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 b x)) := by
            rw [smul_smul, h_step_hyp_36960, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ matrixLinearDef_1494 F a)) * h_step_hyp_36960
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a (x + y)) =
          P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a x) + P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.convexMeasureDef_26.schemesCurvesDef_320.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.convexMeasureDef_26.schemesCurvesDef_320.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.convexMeasureDef_26.schemesCurvesDef_320.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.convexMeasureDef_26.schemesCurvesDef_320.dual P.convexMeasureDef_26.schemesCurvesDef_320.origin a
  have h_step_hyp_26672 : ∀ a' : Fin g, ∑ i, P.convexMeasureDef_26.schemesCurvesDef_320.red (u i) * P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    sum_eq_lem_2500 P.convexMeasureDef_26.schemesCurvesDef_320.red u _ _ (hw a')
  apply P.convexMeasureDef_26.schemesCurvesDef_320.injective
  refine (core_arithmetic_eq_of_sum_lem_82 (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ matrixLinearDef_1494 F a'))
    (fun a' i => P.convexMeasureDef_26.schemesCurvesDef_320.red (P.convexMeasureDef_26.schemesCurvesDef_320.val_fld_3152 a' (w i))) (fun i => P.convexMeasureDef_26.schemesCurvesDef_320.red (u i))
    a b h_step_hyp_26672 fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.convexMeasureDef_26.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.convexMeasureDef_26.Total).map_zero.symm

private theorem core_arithmetic_eq_lem_20592 (P : MatrixLinearNs2852 ρ h (FractionRing ρ.Red))
    {Γ : P.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct} {t : kˣ} (φ : P.convexMeasureDef_26.MatrixLinearNs2736 Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.mvpolyPolySuppDef_80 (P.convexMeasureDef_26.schemesCurvesDef_320.base (algebraMap R (matrixLinearDef_4 K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.convexMeasureDef_26.schemesCurvesDef_320.base (algebraMap R (matrixLinearDef_4 K h) r) := by
  letI := P.algebra
  have hb : P.convexMeasureDef_26.schemesCurvesDef_320.base (algebraMap R (matrixLinearDef_4 K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.schemesCurvesDef_320.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have matrix_linear_eq_lem_10524 := φ.prop_fld_1528 (ρ.red r)
  rw [φ.prop_fld_902 n _ (ρ.prop_fld_2044 n r hr)] at matrix_linear_eq_lem_10524
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at matrix_linear_eq_lem_10524
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at matrix_linear_eq_lem_10524
  | erw [map_smul, Algebra.smul_def] at matrix_linear_eq_lem_10524
  exact matrix_linear_eq_lem_10524

private theorem core_arithmetic_eq_zero_lem_810 {E : Type} (ι : E → F.val_fld_2828)
    (P : MatrixLinearNs2852 ρ h (FractionRing ρ.Red)) {Γ : P.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct} {t : kˣ}
    (φ : P.convexMeasureDef_26.MatrixLinearNs2736 Γ t) (e : E) (a : Fin g) :
    φ.mvpolyPolySuppDef_80 (P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.val_fld_3212 + g * F.val_fld_4926 else 0)) *
        P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e a) := by
  have hM := core_arithmetic_eq_lem_20592 P φ
    ((matrix_eq_lem_1790 R K g F (matrixLinearDef_4 K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold polynomialRingsDef_614 ConvexMeasureNs1584.mvpolyPolyIdealDef polynomialRingsDef_886
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.val_fld_2844
    rw [P.patch.polynomial_rings_eq_lem_3164] at hu ⊢
    have hW := core_arithmetic_eq_lem_20592 P φ ((matrix_eq_lem_1790 R K g F (matrixLinearDef_4 K h) P.patch).1 P.patch.base)
    have hXY : P.convexMeasureDef_26.schemesCurvesDef_320.base (Ring.inverse (algebraMap R (matrixLinearDef_4 K h) (F.minor P.patch.base))) *
        P.convexMeasureDef_26.schemesCurvesDef_320.base (algebraMap R (matrixLinearDef_4 K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.val_fld_3212 + g * F.val_fld_4926)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.convexMeasureDef_26.schemesCurvesDef_320.base (algebraMap R (matrixLinearDef_4 K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have h_eq_hyp_3738 := congrArg φ.mvpolyPolySuppDef_80 hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at h_eq_hyp_3738
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left h_eq_hyp_3738, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem core_arithmetic_lt_lem_782 : IsPolynomialRingsEqPred1196 := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-matrixLinearDef_1494 F a)) := fun a => by
    rw [← core_arithmetic_prop_lem_524 P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -matrixLinearDef_1494 F i +
      (((if (i : ℕ) = 0 then F.val_fld_3212 + g * F.val_fld_4926 else 0 : ℕ)) : ℤ) = 1 := by
    unfold matrixLinearDef_1494
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.mvpolyPolySuppDef_80 (P.convexMeasureDef_26.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, core_arithmetic_eq_zero_lem_810 ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
