import Proofs.SchemesCurves.PArtinGaloisLt
import Proofs.MatrixLinear.PMatrixLinearMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 Matrix MvPowerSeries Finset
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p N N' : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {φ φ' : κ →+* κ}
  {x : T.X} {I : MatrixLinearNs1568 m} {τ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ}
theorem abs_eq_lem_1346 (R : ConvexMeasureNs1340 r) (L : List (κ →+* κ)) (h : ∀ φ ∈ L, MatrixLinearNs556 r r φ p) : MatrixLinearNs556 r r L.prod (p ^ L.length) := by
  induction L with
  | nil => exact ⟨fun j => core_arithmetic_eq_lem_11858 (m.matrix_linear_mem_lem_1776 j), submodule_surj_iff_lem.2 Function.surjective_id, Set.image_id _⟩
  | cons φ L ih =>
    have a := h φ (.head _)
    have b := ih fun φ k => h φ (.tail _ k)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨fun j => core_arithmetic_eq_lem_13248 R a (b.1 j), artin_galois_eq_lem_7092 a.2.1 b.2.1, (Set.image_comp φ _ _).trans (by rw [b.2.2, a.2.2])⟩
theorem abs_mem_lem_2 (L : List (κ →+* κ)) (h : ∀ a ∈ L, Commute a φ) (k : φ ∈ L) (y : κ) : L.prod y ∈ φ.range := by
  induction L with
  | nil => cases k
  | cons a L ih =>
    obtain rfl | k := List.mem_cons.1 k
    · exact ⟨_, rfl⟩
    obtain ⟨t, e⟩ := ih (fun b q => h b (.tail _ q)) k
    exact ⟨a t, (RingHom.congr_fun (h a (.head _)) t).symm.trans (congrArg a e)⟩
theorem val_exists_lem_50 {s s' g g'} {Φ Φ' : T.R ≃ₐ[AlgebraicNumbers] T.R} (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s' g' Φ') : PolynomialRingsNs1260 (s' * s) (g' * g) (Φ'.trans Φ) :=
  fun x f => by rw [AlgEquiv.trans_apply, b, b', T.polynomialRingsDef_124, mul_smul, mul_smul]

theorem IsCoreArithmeticEqPred10 (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) (k : IsMvpolyPolyPropPred34 m V x I τ) : ∃ (L : Type) (_ : Field L) (η : PolynomialRingsNs8 T V →+* L) (e : κ →+* L),
    (∀ F, η F = 0 → V.valuation (constantCoeff F).1 < 1) ∧ (∀ Φ φ, SchemesCurvesNs522 Φ r r φ τ → ∃ σ : m.A V ⊤ →+* PolynomialRingsNs8 T V,
      ∀ a, MvPowerSeries.map V.subtype (σ a) = τ (Φ a.1) ∧ e (φ (r a)) = η (σ a)) ∧ SchemesCurvesNs522 .refl r r 1 τ ∧
    ∀ c D, V.valuation (T.ev x (complexAnalyticDef_2 m c I)) = 1 → MatrixLinearRingNs4 p r c I D → ∀ y F i, e y = η F → e (D i y) = η (pderiv i F) := by
  have i := (mvpolyPolyAbsDef_78 T m V p G x).2 I τ k
  obtain ⟨L, _, η, h1, h2⟩ := IsConvexMeasureLePred (Fin (T.n + 1)) V
  obtain ⟨σ, s⟩ := lift ((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.A V ⊤).subtype) fun a => (i a).1
  obtain ⟨e, he⟩ := polynomialRingsDef_528 R (η.comp σ) fun a => (h1 _).trans (s a ▸ (i a).2)
  replace he : ∀ a, e (r a) = η (σ a) := he
  refine ⟨L, _, η, e, fun F z => (h1 F).1 z 0, fun Φ φ c => (lift (((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (Φ : T.R →+* T.R)).comp
    (m.A V ⊤).subtype) fun a => (c a).1).imp fun σ' s' a => ⟨s' a, ?_⟩, fun a => ⟨(i a).1, fun b b' q => (i (a * b' - b)).2.2
      ((R.1 _).1 (by rw [map_sub, map_mul, ← q]; exact sub_self _))⟩, fun c D u d y F j q => ?_⟩
  · obtain ⟨b, b', z, q⟩ := mvpoly_poly_exists_lem_126 R (φ (r a))
    refine mul_right_cancel₀ ((map_ne_zero e).2 z) ?_
    rw [← map_mul, q, he, he, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, h1, map_sub, map_mul, s, s, s']
    simpa using (c a).2 b b' q
  have artin_galois_eq_lem_276 : ∀ a, e (D j (r a)) = η (pderiv j (σ a)) := fun a => by
    obtain ⟨N, b, q, q'⟩ := d.reg j a ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ rfl
    refine mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero e).2 fun z => (val_lt_lem_210 k.1.1 ((R.1 ⟨_, combinatorics_graph_mem_lem_292 G c I⟩).1 z)).ne u)) ?_
    rw [← map_pow, ← map_mul, q, map_pow, he, he, ← map_pow, ← map_mul]
    exact congrArg η (inj_coeff_exists_lem V (by rw [map_mul, map_pow, ← matrix_det_eq_lem_20, s, s, s, ← deriv_eq_lem_210]; exact (q' x τ (coeff_ne_zero_of_val_lem u).1 k.2.2).symm))
  obtain ⟨a, b, z, t⟩ := mvpoly_poly_exists_lem_126 R y
  have := h2 j (F * σ b - σ a) (by rw [map_sub, map_mul, ← q, ← he, ← he, ← map_mul, t, sub_self])
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, ← artin_galois_eq_lem_276, ← he, ← q, ← t] at this
  exact mul_left_cancel₀ ((map_ne_zero e).2 z) (by linear_combination -this)

theorem core_arithmetic_eq_lem_9282 (mvpolyPolyAbsDef_78 : AbsStruct34) (cm : IsMatrixLinearEqPred1446) (matrix_linear_exists_lem_470 : IsMatrixLinearExistsPred316) : IsMatrixLinearExistsPred74 := by
  rintro T m - V p κ - _ - r - G - R - can x s δ Φ φ ⟨pf, ⟨pt, fx⟩, v, l, ⟨v1, v2⟩, tg⟩
  obtain ⟨I, τ, k⟩ := (mvpolyPolyAbsDef_78 T m V p G x).1 pt
  obtain ⟨L, _, η, e, h1, h2, h3, h4⟩ := IsCoreArithmeticEqPred10 mvpolyPolyAbsDef_78 G R k
  have c : ∀ j, SchemesCurvesNs522 (Φ j) r r (φ j) τ := fun j => (pf j).reg 1 (one_mem _) 1 (one_mem _) _ x I τ (by simpa using (pf j).pb) k
    (by simpa [fx] using pt)
  have co : ∀ i j, Commute (φ i) (φ j) := fun i j => RingHom.ext fun y => by
    have a := fun i j => h2 _ _ (cm T m m V p κ κ r r G G R R m κ r _ _ _ _ x I τ _ _ I τ (pf i).pb k (c i) ((fx i).1.symm ▸ k) (c j))
    obtain ⟨⟨σ, a1⟩, σ', a2⟩ := a i j, a j i
    have : ∀ a, φ i (φ j (r a)) = φ j (φ i (r a)) := fun a => e.injective ((a1 a).2.trans (.trans (congrArg η (inj_coeff_exists_lem V (by
      rw [(a1 a).1, (a2 a).1]
      exact congrArg τ (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
        rw [val_exists_lem_50 (pf i).pb (pf j).pb, val_exists_lem_50 (pf j).pb (pf i).pb, mul_comm, ((fx j).2 i).eq])))) (a2 a).2.symm))
    obtain ⟨a, b, rfl⟩ := R.2 y
    simp only [RingHom.mul_def, RingHom.comp_apply, map_div₀, this]
  have artinGaloisDef_1108 := abs_eq_lem_1346 R (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun j => (pf j).artinGaloisDef_1108)
  rw [List.length_ofFn] at artinGaloisDef_1108
  refine ⟨co, artinGaloisDef_1108, fun j₁ j₂ => ?_⟩
  have d0 : idealDerivDef_2 r 0 _ := core_arithmetic_eq_lem_13248 R artinGaloisDef_1108 (abs_eq_lem_1480 (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V j₁) (m.matrix_linear_mem_lem_1776 _)) (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V j₂) (m.matrix_linear_mem_lem_1776 _)))
  have polynomial_rings_eq_lem_3886 := fun j => abs_mem_lem_2 (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun i => co i j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    (r (zmodZmodDef_140 m V j₁) / r (zmodZmodDef_140 m V j₂))
  generalize (List.ofFn φ).prod _ = y at d0 polynomial_rings_eq_lem_3886
  obtain ⟨-, ⟨c₀, hc, u⟩, t⟩ := k
  obtain ⟨D, d⟩ := matrix_linear_exists_lem_470 T m m V p κ κ r r G G R R can c₀ hc I ⟨_, combinatorics_graph_mem_lem_292 G c₀ I⟩ rfl fun z => (val_lt_lem_210 pt.1 ((R.1 _).1 z)).ne u
  have := artin_galois_lt_lem_126 G R
  have := Fact.mk G.1
  choose σ s1 using fun j => h2 _ _ (c j)
  obtain ⟨σ₀, s0⟩ := h2 _ _ h3
  have mp : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Fin T.n → CoreArithmeticNs1920 (T.n + 1) A) (w : Fin (T.n + 1) → A),
      f (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) w).det = (∑ j, adjugate (of fun i b => f (M j i b)) +
        vecMulVec (Pi.single 0 1) fun i => f (w i)).det := fun f M w => by
    rw [f.map_det, map_add, map_sum]
    exact congrArg det (congrArg₂ _ (sum_congr rfl fun j _ => f.map_adjugate _) (Matrix.ext fun i b => by
      simp [vecMulVec_apply, Pi.single_apply, apply_ite f]))
  refine (d.ker y).1 (congrFun (eq_zero_of_mulVec_eq_zero (M := ∑ j, adjugate (of fun i b => D i (φ j (r (zmodZmodDef_140 m V (I b))))) +
    vecMulVec (Pi.single 0 1) fun i => r (zmodZmodDef_140 m V (I i))) (fun z => ?_) ?_))
  · have sumDef_200 := (polynomial_rings_eq_of_matrix_lem_20 (pt.1 _) (m.artin_galois_mem_lem_456 pt.1 _ (schemes_curves_mem_lem_16 G I)) (polynomial_rings_eq_of_matrix_lem_20 (m.artin_galois_mem_lem_456 pt.1 _ (m.matrix_linear_mem_lem_1684 V (K := ⊤) c₀))
      (mul_mem (pt.1 (I 0)) (m.artin_galois_mem_lem_456 pt.1 _ (schemes_curves_mem_lem_16 G I))) (by rwa [← map_mul, ← map_mul])).2).1
    have matrix_det_le_of_prod_lem_2 : ∀ i f, v i f = ∑ b, v i (m.z (I b)) * constantCoeff (pderiv b (τ f)) := fun i => deriv_sum_eq_lem_66 G hc (coeff_ne_zero_of_val_lem u).1 t (v i).toAddMonoidHom (v1 i) fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (map_smul (v i) a 1).trans (smul_eq_zero_of_right _ (by simpa using v1 i 1 1))
    have norm_sum_le_lem_4 := fun f => deriv_eq_zero_of_mvpoly_poly_lem G hc (coeff_ne_zero_of_val_lem u).1 t (f := f)
    refine (h1 (∑ j, adjugate (of fun i b => pderiv i (σ j (zmodZmodDef_140 m V (I b)))) + vecMulVec (Pi.single 0 1) fun i => σ₀ (zmodZmodDef_140 m V (I i))).det
      (by rw [← map_zero e, ← z, mp, mp]; simp only [of_apply, h4 _ _ u d _ _ _ (s1 _ _).2, ← (s0 _).2]; rfl)).ne
      ((congrArg _ (mp (V.subtype.comp constantCoeff) _ _)).trans ?_)
    simp only [RingHom.comp_apply, ← constantCoeff_map, of_apply, ← matrix_det_eq_lem_20, (s1 _ _).1, (s0 _).1, t.1]
    refine matrixDef (P := of (Fin.cons (fun b => T.ev x (m.z (I b))) fun i b => v i (m.z (I b)))) (l := fun j => Fin.cons 1 (l j))
      (fun z => ?_) sumDef_200 (fun j => Matrix.ext fun i b => ?_) (fun j i => i.cases (fun _ => map_one _) fun i n =>
        (tg j i).2.trans (if_neg fun q => n (congrArg _ q))) fun j => ((tg j j).2.trans (if_pos rfl)).trans_lt (matrixLinearDef_1624 G)
    · obtain ⟨w, polynomial_rings_lt_lem_158, q⟩ := exists_vecMul_eq_zero_iff.2 z
      replace q : ∀ b, w 0 * T.ev x (m.z (I b)) + ∑ i : Fin T.n, w i.succ * v i (m.z (I b)) = 0 := fun b =>
        (Fin.sum_univ_succ _).symm.trans (congrFun q b)
      have := congrFun (v2 (w 0) (fun i => w i.succ) fun j => by
        rw [norm_sum_le_lem_4 _ (m.matrix_linear_mem_lem_1776 j), sum_congr rfl fun i _ => congrArg (w i.succ * ·) (matrix_det_le_of_prod_lem_2 i _)]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_eq_zero fun b _ => by rw [← sum_mul, ← add_mul]; exact mul_eq_zero_of_left (q b) _)
      exact polynomial_rings_lt_lem_158 (funext (Fin.cases (by simpa [this, (mvpoly_poly_tot_deg_iff_lem_10.1 sumDef_200).1] using q 0) this))
    rw [diagonal_mul, mul_apply]
    refine i.cases ((norm_sum_le_lem_4 _ fun t x => ?_).symm.trans (((pf j).pb x _).trans (by rw [(fx j).1]; exact (one_mul _).symm)))
      fun i => (matrix_det_le_of_prod_lem_2 i _).symm.trans ((tg j i).1 _)
    simp only [(pf j).pb _, T.polynomialRingsDef_124, smul_comm (s j) t]
    exact m.matrix_linear_mem_lem_1776 _ t _
  rw [add_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct, d.coeff_eq_lem_692 0 y d0, sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨w, rfl⟩ := polynomial_rings_eq_lem_3886 j
  obtain ⟨θ, core_arithmetic_exists_lem_50⟩ := artin_galois_lt_lem_314 (pf j).artinGaloisDef_1108.2.1 (pf j).ins.1 (pf j).ins.2
  have sp := d.span κ (.id κ) θ.toLinearMap.toAddMonoidHom θ.leibniz
  rw [show (fun i => D i (φ j w)) = (of fun i b => D i (φ j (r (zmodZmodDef_140 m V (I b))))) *ᵥ fun b => φ j (D b w) from funext fun i =>
    d.span κ (φ j) ((D i).toLinearMap.toAddMonoidHom.comp (φ j).toAddMonoidHom) (fun a b => (congrArg (D i) (map_mul (φ j) a b)).trans
      ((D i).leibniz _ _)) w, mulVec_mulVec, adjugate_mul, show (of fun i b => D i (φ j (r (zmodZmodDef_140 m V (I b))))).det = 0 from
    exists_vecMul_eq_zero_iff.1 ⟨fun i => θ (r (zmodZmodDef_140 m V (I i))), fun z =>
    core_arithmetic_exists_lem_50 (Derivation.ext fun y => (sp y).trans (sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun z i) _)),
    funext fun b => (sp _).symm.trans (θ.map_algebraMap ⟨_, _, rfl⟩)⟩, zero_smul, zero_mulVec]

theorem IsSuppAbsLePred (mvpolyPolyAbsDef_78 : AbsStruct34) (cm : IsMatrixLinearEqPred1446) (dp : IsMatrixLinearExistsPred74) (convexMeasureDef_652 : IsPolyDiffExistsPred) : IsSubmoduleAbsExistsPred60 := by
  rintro T m - V p κ - _ - r - G - R - can cp x s δ Φ φ F d D S CoreArithmeticNs646 hD it hS j l
  obtain ⟨-, g, H⟩ := dp T m m V p κ κ r r G G R R can x s δ Φ φ F
  obtain ⟨χ, c1, c2, matrix_linear_eq_lem_12938, -⟩ := convexMeasureDef_652 T m m V p κ κ r r G G R R can cp cp _ g H
  choose P PolynomialRingsNs244 BinaryPolynomial using fun j => hD _ (c1.1 j) (matrix_linear_eq_lem_12938 j)
  by_cases z : r (zmodZmodDef_140 m V l) = 0
  · simp [z, G.1.ne_zero]
  have q := c2 _ (abs_eq_lem_1480 (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V j) (m.matrix_linear_mem_lem_1776 _)) (core_arithmetic_eq_lem_11858 (a := zmodZmodDef_140 m V l) (m.matrix_linear_mem_lem_1776 _)))
  have z' := (map_ne_zero χ).2 z
  have := (R.1 _).2 (it (P j * zmodZmodDef_140 m V l - P l * zmodZmodDef_140 m V j) (fun t y => by
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul, PolynomialRingsNs244 _ t y, zmodZmodDef_140, val_exists_lem_30]; ring) fun y hy => by
      obtain ⟨pt, sum_le_lem_864, matrix_linear_le_of_matrix_lem_2⟩ := hS y hy
      obtain ⟨I, τ, k⟩ := (mvpolyPolyAbsDef_78 T m V p G y).1 pt
      obtain ⟨L, _, η, e, h1, h2, h3, -⟩ := IsCoreArithmeticEqPred10 mvpolyPolyAbsDef_78 G R k
      obtain ⟨Ξ, x1, core_arithmetic_le_lem_5742⟩ : ∃ Ξ, SchemesCurvesNs522 Ξ r r (List.ofFn φ).prod τ ∧ ∀ f, T.ev y (Ξ f) = T.ev y f := by
        have : ∀ a ∈ List.ofFn φ, ∃ s g Ξ, PolynomialRingsNs1260 s g Ξ ∧ s • g • y = y ∧ SchemesCurvesNs522 Ξ r r a τ := List.forall_mem_ofFn_iff.2 fun j => by
          obtain ⟨γ, a, γ', a', b⟩ := matrix_linear_le_of_matrix_lem_2 j
          have : PolynomialRingsNs1260 (s j) (γ' * δ j * γ) (((T.ρ γ'⁻¹).trans (Φ j)).trans (T.ρ γ⁻¹)) := fun x f => by
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, artin_galois_eq_lem_146, (F.pf j).pb, artin_galois_eq_lem_146, inv_inv, inv_inv, T.polynomialRingsDef_124, mul_smul, mul_smul]
          exact ⟨_, _, _, this, b, (F.pf j).reg γ a γ' a' _ y I τ this k (b.symm ▸ pt)⟩
        generalize List.ofFn φ = L at this
        induction L with
        | nil => exact ⟨.refl, h3, fun _ => rfl⟩
        | cons a L ih =>
          obtain ⟨⟨s, g, Ξ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, h_step_hyp_16826, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := this a (.head _), ih fun a k => this a (.tail _ k)
          exact ⟨_, cm T m m V p κ κ r r G G R R m κ r _ _ _ _ y I τ _ _ I τ mvpoly_poly_eq_lem_1986 k polynomial_rings_eq_lem_3516 (polynomial_rings_eq_lem_4406.symm ▸ k) polynomial_rings_exists_lem_690, fun f => by
            rw [AlgEquiv.trans_apply, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, core_arithmetic_le_lem_4402]⟩
      obtain ⟨⟨σ, s1⟩, σ₀, s0⟩ := h2 _ _ x1, h2 _ _ h3
      let ε := (IsLocalRing.residue V).comp ((constantCoeff (σ := Fin (T.n + 1))).comp σ₀)
      have e0 : ∀ a, (constantCoeff (σ₀ a)).1 = T.ev y a.1 := fun a => (congrArg constantCoeff (s0 a).1).trans (k.2.2.1 _)
      have e1 : ∀ a, constantCoeff (σ a) = constantCoeff (σ₀ a) := fun a => Subtype.ext
        ((congrArg constantCoeff (s1 a).1).trans ((k.2.2.1 _).trans ((core_arithmetic_le_lem_5742 _).trans (e0 a).symm)))
      have e2 : ∀ a, ε a = 0 ↔ V.valuation (T.ev y a.1) < 1 := fun a => e0 a ▸ mvpoly_poly_val_iff_lem_6 _
      have matrix_linear_eq_lem_9940 : ∀ i, ε (zmodZmodDef_140 m V i) ^ p = ε (zmodZmodDef_140 m V i) := fun i => by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, e2]; simpa [zmodZmodDef_140] using sum_le_lem_864 i
      have a := (mvpoly_poly_val_iff_lem_6 _).2 (h1 (σ₀ (P j) ^ p * σ (zmodZmodDef_140 m V l) - σ₀ (P l) ^ p * σ (zmodZmodDef_140 m V j)) (by
        rw [map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero p z') ((map_ne_zero _).2 z)] at q
        simp only [map_sub, map_mul, map_pow, ← (s0 _).2, ← (s1 _).2, RingHom.one_def, RingHom.id_apply, ← BinaryPolynomial]
        linear_combination e (r D) ^ p * (by simpa only [map_mul, map_pow] using congrArg e q :
          e (χ (r (zmodZmodDef_140 m V j))) ^ p * _ = _ * e (χ (r (zmodZmodDef_140 m V l))) ^ p)))
      have := Fact.mk G.1
      have := val_lt_of_mvpoly_poly_lem_10 G.1 (matrixLinearDef_1624 G)
      rw [← e2, ← pow_eq_zero_iff G.1.ne_zero, map_sub, map_mul, map_mul, sub_pow_char, mul_pow, mul_pow, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940]
      simp only [map_sub, map_mul, map_pow, e1] at a
      exact a)
  rw [map_sub, map_mul, map_mul, ← BinaryPolynomial, ← BinaryPolynomial, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' CoreArithmeticNs646, mul_comm _ (r (zmodZmodDef_140 m V j)),
    ← div_eq_div_iff z' z] at this
  rw [← q, map_div₀, this]

end PureShimura.SchemesCurvesNs.P
