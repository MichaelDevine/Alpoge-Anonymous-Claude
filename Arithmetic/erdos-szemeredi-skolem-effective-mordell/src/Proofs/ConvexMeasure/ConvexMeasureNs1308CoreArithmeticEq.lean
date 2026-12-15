module

public import Proofs.ConvexMeasure.ConvexMeasureNs1308VarsConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
open CoreArithmeticNs3666

variable {Γ Δ Θ : Type}

theorem core_arithmetic_eq_lem_21136 {Γ' : Type} {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Γ'} (hA : IsConvexMeasureEqPred184 A Z) (hB : IsConvexMeasureEqPred184 B Z) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem convex_measure_eq_lem_2168 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {A : towerBound → Γ} {B : towerBound → Δ} {Z : towerBound → Θ}
    (hA : Indep A (mvpoly_poly_eq_lem_28 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sum_le_lem_288 : ConvexMeasureConeNs14 a) (fa : ConvexMeasureConeNs2 A a) (nb : ConvexMeasureConeNs14 b)
    (fb : ConvexMeasureConeNs2 B b) (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z y) (fd : ConvexMeasureConeNs2 Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have h_step_hyp_35278 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B Z) b := fb.mono convex_measure_eq_lem_7102
  have h_eq_hyp_1952 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B Z) y := polynomial_rings_eq_lem_7266.mono inj_eq_lem_156
  have h_finite_hyp_108 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B Z) d := fd.mono inj_eq_lem_156
  rw [← (convex_measure_eq_lem_3186 hA sum_le_lem_288 fa h_step_hyp_35278 (convex_measure_eq_lem_178 h_eq_hyp_1952 h_finite_hyp_108)).2, ← (convex_measure_eq_lem_3186 hA sum_le_lem_288 fa h_eq_hyp_1952 (convex_measure_eq_lem_178 h_step_hyp_35278 h_finite_hyp_108)).2,
    convex_measure_eq_lem_5090 y (b ⊞₂ d), ← (convex_measure_eq_lem_3186 hB nb fb fd polynomial_rings_eq_lem_7266).2, convex_measure_eq_lem_5090 d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants W n lam η}
  {j : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)}

abbrev MatrixLinearNs1182 (T : TowerConstants W n lam η) (j : ℕ) (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem convex_measure_prop_lem_1318 {Z : towerBound → Θ} (h₁ : MatrixLinearNs1134 E₁) (hi : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ Z)) (s : ℤ) :
    MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ s) ∧ Indep (mvpolyPolyDef_42 E₁ E₂ s) (mvpoly_poly_eq_lem_28 E₂ Z) :=
  hi.wittSubspaceDef_454 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem convex_measure_eq_lem_7176 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨u, i⟩ := convex_measure_prop_lem_1318 h₁ (hi.mono core_arithmetic_eq_lem_17244 (core_arithmetic_eq_lem_21136 core_arithmetic_eq_lem_17244 core_arithmetic_eq_lem_17244)) s
  exact convex_measure_iff_lem_102.2 ⟨u, h₂, i.mono core_arithmetic_eq_lem_17244 convex_measure_eq_lem_7102⟩

theorem convex_measure_prop_lem_1560 (hj : j < n) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) :
    ConvexMeasureConeNs14 (MatrixLinearNs1182 T j E₁ E₂ s) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (MatrixLinearNs1182 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 h s)
  have matrixMatrixDef_222 := (T.prop_fld_360 j hj).eqv.polynomial_rings_exists_lem u
  have mvpolyPolyAbsDef_50 := convex_measure_eq_lem_7566 ((T.convex_measure_le_lem_3974 j hj.le).eqv.polynomial_rings_exists_lem h₂) (convexMeasureDef_912 η lam)
  refine ⟨(convex_measure_eq_lem_350 i ((T.prop_fld_360 j hj).coreArithmeticDef_824 _ u) matrixMatrixDef_222 mvpolyPolyAbsDef_50).2 (((T.convex_measure_le_lem_3974 j hj.le).coreArithmeticDef_824 _ h₂).smul _),
    convex_measure_eq_lem_178 (matrixMatrixDef_222.mono fun _ _ e => ?_) (mvpolyPolyAbsDef_50.mono inj_eq_lem_156)⟩
  simp only [mvpolyPolyDef_42, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (towerBound → ZMod q) → W.M.F} {X : towerBound → ZMod q} {Z : towerBound → Θ}

abbrev tensor_liouville_le_lem_2 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem convex_measure_prop_of_zmod_lem_132 (hj : j < n) (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    (artinGaloisDef_1418 : IsConvexMeasureEqPred184 E Z) (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) (i₁ : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z))) (i₂ : Indep E₂ (mvpoly_poly_eq_lem_28 X Z))
    {g : convexMeasureDef_312} (g₁ : convex_measure_eq_lem_1760 g E₁ = fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) (g₂ : convex_measure_eq_lem_1760 g E₂ = fun ω => E₂ ω + E ω)
    (artinGaloisDef_372 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 X Z) = mvpoly_poly_eq_lem_28 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p n (X ω) + s * E ω ≠ tensor_liouville_le_lem_2 p n (mvpolyPolyDef_12 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (MatrixLinearNs1182 T j E₁ E₂ s ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E)))
      (MatrixLinearNs1182 T j E₁ E₂ s ⊞₂ (yo (mvpolyPolyDef_12 X fun ω => f (Z ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := convex_measure_eq_lem_6956 hX hi f
  obtain ⟨hL, iL⟩ := convex_measure_prop_lem_1318 h₁ i₁ s
  set V := mvpolyPolyDef_12 X fun ω => f (Z ω)
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 X Z) := convex_measure_eq_lem_260 f
  have h_step_hyp_48936 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 X Z) := fun _ _ e => artinGaloisDef_1418 _ _ (Prod.mk.inj e).2
  have idealDef_208 : Indep (mvpolyPolyDef_42 E₁ E₂ s) V := iL.mono core_arithmetic_eq_lem_17244 fun _ _ e => polynomial_rings_eq_lem_1896 _ _ (Prod.mk.inj e).2
  have q := T.prop_fld_360 j hj
  have G := T.convex_measure_le_lem_3974 j hj.le
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) (yo V) := (h.eqv.polynomial_rings_exists_lem hV).mono polynomial_rings_eq_lem_1896
  have fd : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) (convexMeasureDef_912 η lam • T.G j E) := convex_measure_eq_lem_7566 ((G.eqv.polynomial_rings_exists_lem hE).mono h_step_hyp_48936) _
  have flat := (T.prop_fld_906 j hj.le).smul (convexMeasureDef_912 η lam) E₂ E (convex_measure_iff_lem_102.2 ⟨h₂, hE, i₂.mono core_arithmetic_eq_lem_17244 h_step_hyp_48936⟩)
  rw [convex_measure_eq_lem_2168 iL i₂ (q.coreArithmeticDef_824 _ hL) (q.eqv.polynomial_rings_exists_lem hL) ((G.coreArithmeticDef_824 _ h₂).smul _) (convex_measure_eq_lem_7566 (G.eqv.polynomial_rings_exists_lem h₂) _) polynomial_rings_eq_lem_7266 fd,
    convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, polynomial_rings_eq_lem_7266 g artinGaloisDef_372, fd g artinGaloisDef_372, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  have shift := h.deriv_norm_integral_le_lem_2 V hV _ hL idealDef_208
  have hL' : MatrixLinearNs1134 fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + tensor_liouville_le_lem_2 p n (V ω) := (idealDef_208.wittSubspaceDef_454 hL fun c => Equiv.addRight (tensor_liouville_le_lem_2 p n c)).1
  have sum_ne_zero_of_abs_lem := mod _ _ (hL.convex_measure_eq_lem_1760 g) hL' (le_of_eq_of_le (congrArg card_abs_prod_le_lem (funext fun ω => ?_)) wrap)
  · have det_eq_lem_342 := convex_measure_eq_lem_7224 (T.q j (convex_measure_eq_lem_1760 g (mvpolyPolyDef_42 E₁ E₂ s))) (yo V) (T.q j fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + tensor_liouville_le_lem_2 p n (V ω)) (yo V)
    rw [dist_self] at det_eq_lem_342 ⊢
    linarith [dist_triangle (T.q j (convex_measure_eq_lem_1760 g (mvpolyPolyDef_42 E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + tensor_liouville_le_lem_2 p n (V ω)) ⊞₂ yo V) (T.q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + tensor_liouville_le_lem_2 p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : convex_measure_eq_lem_1760 g (mvpolyPolyDef_42 E₁ E₂ s) ω = mvpolyPolyDef_42 E₁ E₂ s ω + (tensor_liouville_le_lem_2 p n (X ω) + s * E ω) := by
      simp only [mvpolyPolyDef_42, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem convex_measure_le_lem_4026 (hj : j < n) (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) (i₁ : Indep E₁ (mvpoly_poly_eq_lem_28 E₂ (mvpoly_poly_eq_lem_28 X Z)))
    (i₂ : Indep E₂ (mvpoly_poly_eq_lem_28 X Z)) {g : convexMeasureDef_312} (g₁ : convex_measure_eq_lem_1760 g E₁ = fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) (mvpolyPolyDef_502 : convex_measure_eq_lem_1760 g X = X)
    {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) ⊞₂ absDef_484 X u) (T.q j E₁ ⊞₂ absDef_484 X u) ≤
      dist (g • (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u)) (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.prop_fld_360 j hj
  have G := T.convex_measure_le_lem_3974 j hj.le
  have mvpolyPolyAbsDef_50 : ConvexMeasureConeNs2 E₂ (convexMeasureDef_912 η lam • T.G j E₂) := convex_measure_eq_lem_7566 (G.eqv.polynomial_rings_exists_lem h₂) _
  have zero : mvpolyPolyDef_42 E₁ E₂ 0 = E₁ := funext fun ω => by simp [mvpolyPolyDef_42]
  have h_step_hyp_10400 : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E₁ X) = mvpoly_poly_eq_lem_28 (fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvpolyPolyDef_502 ω)
  have proj := convex_measure_le_lem_2418 (g := g) (Z := mvpoly_poly_eq_lem_28 E₁ X) (h_step_hyp_10400 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (h_step_hyp_10400 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (MatrixLinearNs1182 T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [MatrixLinearNs1182, zero, ← (convex_measure_eq_lem_3186 i₁ (q.coreArithmeticDef_824 _ h₁) (q.eqv.polynomial_rings_exists_lem h₁) (mvpolyPolyAbsDef_50.mono convex_measure_eq_lem_7102) (hu.mono inj_eq_lem_156)).2,
    convex_measure_eq_lem_1420 i₁ i₂ convex_measure_eq_lem_7102 (q.coreArithmeticDef_824 _ h₁) (q.eqv.polynomial_rings_exists_lem h₁) ((G.coreArithmeticDef_824 _ h₂).smul _) mvpolyPolyAbsDef_50 hu, convex_measure_eq_lem_3814, q.eqv g _ h₁, g₁,
    convex_measure_le_lem_1530 X u g mvpolyPolyDef_502]

theorem convex_measure_prop_of_zmod_lem_54 (hj : j < n) (h : PolynomialRingsNs1658 T j δ yo) (hX : MatrixLinearNs1134 X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : ConvexMeasureNs832 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X Z) u)
    (hs : CombinatoricsGraphNs2 L ν ϑ R τ D (mvpoly_poly_eq_lem_28 X Z) (fun i => yo (mvpolyPolyDef_12 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → dist (MatrixLinearNs1182 T j E₁ E₂ s) ((MatrixLinearNs1182 T j E₁ E₂ s).convex_measure_le_lem_8 a) ≤ τ)
    (polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) → ∃ χ : FilteredRingGrading L.S, ConvexMeasureExactNs χ R ∧ L.integralDef_50 χ ≠ ∞ ∧ ϑ * (L.integralDef_50 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.artin_galois_eventually_lem_124 (s : AlgebraicClosure (ZMod p)) χ) (MatrixLinearNs1182 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p n (X ω) + c i * ε (Z ω) ≠ tensor_liouville_le_lem_2 p n (mvpolyPolyDef_12 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : towerBound → ZMod q) (hX' : MatrixLinearNs1134 X') :
    ConvexMeasureNs250 (δ + κ + 4 * τ + D) (T.q j) X' (tensor_liouville_le_lem_2 p n) (IsConvexMeasureIffPred24 X (absDef_484 X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) (hX.1.mvpoly_poly_eq_lem_28 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) (h₂.1.mvpoly_poly_eq_lem_28 i₂.2.1)
  have h₁₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := convex_measure_iff_lem_102.2 ⟨h₁, h₂, i₁.mono core_arithmetic_eq_lem_17244 convex_measure_eq_lem_7102⟩
  have i₁₂ := (i₁.convex_measure_eq_lem_18 i₂).1
  obtain ⟨g, mvpolyPolyDef_420, artinGaloisDef_372⟩ := combinatorics_graph_eq_lem_4516 h₁₂ i₁₂ fun z => Equiv.addRight (tensor_liouville_le_lem_2 p n z.1, ε z.2)
  have g₁ : convex_measure_eq_lem_1760 g E₁ = fun ω => E₁ ω + tensor_liouville_le_lem_2 p n (X ω) := congrArg (Prod.fst ∘ ·) mvpolyPolyDef_420
  have g₂ : convex_measure_eq_lem_1760 g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) mvpolyPolyDef_420
  obtain ⟨χ, range, fin, dg, sum_ne_zero_of_abs_lem⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem E₁ E₂ h₁₂
  have IsSumEqZeroPred6 := hs (mvpoly_poly_eq_lem_28 E₁ E₂) (fun i => MatrixLinearNs1182 T j E₁ E₂ (c i)) (fun i => (MatrixLinearNs1182 T j E₁ E₂ (c i)).convex_measure_le_lem_8 a)
    (MatrixLinearNs1182 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(convex_measure_prop_lem_1560 hj h₁₂ _).1, (convex_measure_prop_lem_1560 hj h₁₂ _).2,
      (convex_measure_eq_lem_1712 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (convex_measure_prop_lem_1560 hj h₁₂ 0).1
    (convex_measure_prop_lem_1560 hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ sum_ne_zero_of_abs_lem (c i)) (by simpa using sum_ne_zero_of_abs_lem 0) fun i => by
      set v := yo (mvpolyPolyDef_12 X fun ω => f i (Z ω))
      have inner := convex_measure_eq_lem_7224 v y v (convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω))
      have ncard_abs_lt_of_card_lem := convex_measure_eq_lem_7224 ((MatrixLinearNs1182 T j E₁ E₂ (c i)).convex_measure_le_lem_8 a) (v ⊞₂ y) (MatrixLinearNs1182 T j E₁ E₂ (c i))
        (v ⊞₂ convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (FilteredRingGrading.convex_measure_le_lem_8 _ _)] at ncard_abs_lt_of_card_lem
      linarith [convex_measure_le_lem_2070 g ((MatrixLinearNs1182 T j E₁ E₂ (c i)).convex_measure_le_lem_8 a ⊞₂ (v ⊞₂ y))
        (MatrixLinearNs1182 T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ convexMeasureDef_912 η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        convex_measure_prop_of_zmod_lem_132 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ artinGaloisDef_372 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := convex_measure_eq_lem_4758 hX (convex_measure_le_lem_1530 X u)
  refine convex_measure_prop_lem_742 (T.prop_fld_360 j hj).eqv eqv (E := E₁) (X := X) (convex_measure_iff_lem_102.2 ⟨h₁, hX, i₁.mono core_arithmetic_eq_lem_17244
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (convex_measure_le_lem_4026 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) artinGaloisDef_372) hu).trans IsSumEqZeroPred6

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
