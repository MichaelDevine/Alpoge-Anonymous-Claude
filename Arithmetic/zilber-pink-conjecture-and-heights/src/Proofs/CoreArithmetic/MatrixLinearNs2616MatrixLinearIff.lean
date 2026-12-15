import Proofs.CoreArithmetic.MatrixLinearNs2616CoreArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open MvPowerSeries IsLocalRing PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PolynomialRingsNs1434 (CoreArithmeticNs3880 MatrixLinearNs2076)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j : ℕ} {e f : T.R} {w : ValuationSubring T.Ω} {A : Subgroup T.G}
  {g β γ η η' : T.G} {s t : ℂˣ} {Φ Φ' : LinearRecurrenceNs94 T} {x y : T.X} {I I' : MatrixLinearNs1568 m} {τ τ' : WittSubspaceNs304 T}

theorem matrix_linear_iff_lem_630 {σ : Type} {F : MvPowerSeries σ ℂ} (h : V.valuation (constantCoeff F) = 1) : ¬ CoreArithmeticNs3798 V F := fun k => (k 0).ne h
theorem val_mem_lem_16 (W : ConvexMeasureNs1494 m V τ w) (h : PolynomialRingsNs1006 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  subsetEqualIndicator (W.2 f h).1 fun k => matrix_linear_iff_lem_630 u ((W.2 f h).2.1 k)
theorem core_arithmetic_eq_zero_lem_306 (Ψ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ) (h : ∀ i, PolynomialRingsNs1006 V (Ψ (m.z i))) (a : f ∈ m.A V ⊤) : PolynomialRingsNs1006 V (Ψ f) := coeff_iff_lem_66.2 (m.core_arithmetic_le_lem_2526
  (S := (matrixLinearDef_1556 V _).comap (Ψ : T.R →+* PolynomialRingsNs8 T ℂ)) (fun c k => show Ψ _ ∈ matrixLinearDef_1556 V _ by rw [AlgHom.commutes]; exact coeff_iff_lem_66.1 (polynomial_rings_eq_lem_674 k))
    (fun i => coeff_iff_lem_66.1 (h i)) a)
theorem matrix_linear_ne_zero_lem_358 (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (c : IsMvpolyPolyPropPred34 m V x I τ) : ∃ w, ConvexMeasureNs1494 m V τ w ∧ ∀ f f' u, PolynomialRingsNs1006 V (u * τ f) → PolynomialRingsNs1006 V (u * τ f') →
    ¬ CoreArithmeticNs3798 V (u * τ f') → (w.valuation (T.ι f / T.ι f') < 1 ↔ CoreArithmeticNs3798 V (u * τ f)) := by
  replace mvpolyPolyAbsDef_78 := (mvpolyPolyAbsDef_78 T m V p G x).2 I τ c
  have ⟨_, _, _, _, K⟩ := G.2
  have := NoZeroDivisors.to_isDomain (PolynomialRingsNs8 T (ResidueField V))
  have := NoZeroDivisors.to_isDomain (PolynomialRingsNs8 T ℂ)
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.artin_galois_mem_lem_254⟩
  have i : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot (τ : T.R →+* PolynomialRingsNs8 T ℂ)).2
    (Ideal.eq_bot_of_comap_eq_bot (R := m.A ⊤ ⊤) (eq_bot_iff.2 fun a h => by
      obtain ⟨b, d, k, l⟩ := K.cont_eq_lem (m.artin_galois_mem_lem_1256 a.2)
      have : τ (b • d.1) = 0 := l ▸ h
      rw [map_smul, smul_eq_zero] at this
      exact Subtype.ext (l.trans (by rw [this.resolve_right fun z => k ((mvpolyPolyAbsDef_78 d).2.1 (z ▸ convex_measure_eq_zero_lem_678)), zero_smul]; rfl))))
  let a := algebraMap (PolynomialRingsNs8 T ℂ) (FractionRing (PolynomialRingsNs8 T ℂ))
  have i' : Function.Injective a := IsFractionRing.injective _ _
  have := RingHom.ker_isPrime (IsBijCoeffIffPred (σ := Fin (T.n + 1)) V)
  obtain ⟨W, k⟩ := TensorLiouvilleNs16.T.norm_iff_lem (f := a.comp (matrixLinearDef_1556 V _).subtype) (i'.comp Subtype.val_injective) (RingHom.ker (IsBijCoeffIffPred V))
  replace k : ∀ F, PolynomialRingsNs1006 V F → a F ∈ W ∧ (W.valuation (a F) < 1 ↔ CoreArithmeticNs3798 V F) := fun F h =>
    (k ⟨F, coeff_iff_lem_66.1 h⟩).imp_right fun e => e.trans (schemes_curves_iff_lem_200 _).symm
  let l : T.Ω →+* _ := IsFractionRing.lift (g := a.comp (τ : T.R →+* PolynomialRingsNs8 T ℂ)) (i'.comp i)
  have e : ∀ f, l (T.ι f) = a (τ f) := IsFractionRing.lift_algebraMap _
  have r : ∀ f, PolynomialRingsNs1006 V (τ f) → T.ι f ∈ W.comap l ∧ ((W.comap l).valuation (T.ι f) < 1 ↔ CoreArithmeticNs3798 V (τ f)) := fun f h => by
    rw [TensorLiouvilleNs16.T.val_iff_lem_178, ValuationSubring.mem_comap, e]; exact k _ h
  refine ⟨W.comap l, ⟨fun b => (r _ (mvpolyPolyAbsDef_78 b).1).imp_right fun e => e.trans (mvpolyPolyAbsDef_78 b).2, r⟩, fun f f' u h h' n => ?_⟩
  rw [TensorLiouvilleNs16.T.val_iff_lem_178, map_div₀, e, e, ← mul_div_mul_left _ _ ((map_ne_zero_iff a i').2 fun z : u = 0 => n (by simpa [z] using convex_measure_eq_zero_lem_678)),
    ← map_mul, ← map_mul, map_div₀, subsetEqualIndicator (k _ h').1 (mt (k _ h').2.1 n), div_one]
  exact (k _ h).2
theorem core_arithmetic_le_lem_3978 (G : ArtinGaloisNs636 m V p) (b : PolynomialRingsNs1260 s g Φ) (k : ∀ f, constantCoeff (τ f) = T.ev x f) {μ : PolynomialRingsNs8 T ℂ} (u : constantCoeff μ = t)
    (c : IsMvpolyPolyPropPred34 m V (t • s • g • x) I' τ') (d : T.PolynomialRingsNs64 j f) (h : PolynomialRingsNs1006 V (τ' f)) : ((∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i)) * μ)) → PolynomialRingsNs1006 V (τ (Φ f) * μ ^ j)) ∧
      ((∀ i, τ (Φ (m.z i)) * μ ∈ IsMvpolyPolyExistsPred176 V _) → τ (Φ f) * μ ^ j ∈ IsMvpolyPolyExistsPred176 V _) := by
  let ψ : T.R →+* PolynomialRingsNs8 T ℂ := τ.comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)
  let σ : T.R →ₐ[AlgebraicNumbers] PolynomialRingsNs8 T ℂ := { absDef_436 ψ μ with commutes' := fun a => (matrix_linear_iff_lem_500 ψ μ (matrix_linear_mem_lem_526 a)).trans (by simp [ψ]) }
  have e : ∀ f, constantCoeff (σ f) = T.ev (t • s • g • x) f := fun f => (Polynomial.hom_eval₂ _ ψ constantCoeff μ).trans (by
    rw [u, show constantCoeff.comp ψ = (T.ev (s • g • x) : T.R →+* ℂ) from RingHom.ext fun f => (k _).trans (b x f)]; exact artin_galois_eq_lem_920 f _ t)
  obtain ⟨k, ⟨a, l, v⟩, r⟩ := c
  have z : ∀ i, σ (m.z i) = τ (Φ (m.z i)) * μ := fun i => (matrix_linear_iff_lem_500 ψ μ (m.matrix_linear_mem_lem_1776 i)).trans (by rw [pow_one]; rfl)
  rw [show τ (Φ f) * μ ^ j = _ from (matrix_linear_iff_lem_500 ψ μ d).symm.trans (core_arithmetic_prop_lem_12 T m V p G a l _ I' τ' (coeff_ne_zero_of_val_lem v).1 r _ σ e f)]
  have q := hasSubst_of_constantCoeff_zero (a := fun b => σ (m.z (I' b)) - C (T.ev (t • s • g • x) (m.z (I' b)))) fun b => by simp [e]
  exact ⟨fun y => (polynomial_rings_prop_lem_1916 q fun i => polynomial_rings_mem_lem_66 (z _ ▸ y _) (polynomial_rings_eq_lem_674 (k.1 _))).1 h,
    fun y => core_arithmetic_mem_lem_346 q (fun i => sub_mem (z _ ▸ y _) (polynomial_rings_mem_lem_252 (k.1 _))) h⟩
theorem convex_measure_eq_of_diff_lem_40 (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s β Φ') (l : β * γ * g⁻¹ ∈ m.Γ) (i : m.κ) : T.ρ γ (Φ (m.z i)) = Φ' (m.z i) := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
  rw [artin_galois_eq_lem_146, b, b', ← artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 i) l]; simp only [T.polynomialRingsDef_124, mul_smul, inv_smul_smul, smul_inv_smul]
theorem trans (ge : PolynomialRingsNs1888) (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s β Φ') (q : β * η = η' * g) (k : CoreArithmeticNs2718 m V (.zpowers η))
    (k' : CoreArithmeticNs2718 m V (.zpowers η')) (c : IsMvpolyPolyPropPred34 m V x I τ) (c' : IsMvpolyPolyPropPred34 m V (η • x) I' τ') (o : m.ArtinGaloisNs1088 V (s • g • x)) (W : ConvexMeasureNs1494 m V τ w)
    (h : ∀ i, PolynomialRingsNs1006 V (τ' (Φ' (m.z i))) ∧ ∀ l, CoreArithmeticNs3798 V (τ' (polynomial_rings_eq_lem_78 p Φ' i l))) :
    (∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i)))) ∧ CoreArithmeticNs1380 m V p Φ w ∧ SchemesCurvesNs286 m V p Φ' (matrixLinearDef_962 (T.ρ η⁻¹) w) := by
  replace k := k _ (inv_mem (Subgroup.mem_zpowers η))
  replace k' := k' _ (Subgroup.mem_zpowers η')
  have a := log_card_sum_le_lem G (norm_le_lem_766 η) c.2.2.1 ((one_smul ℂˣ (η • x)).symm ▸ c') (k.2 x I τ c)
  let Θ := Φ'.trans (T.ρ η⁻¹)
  have hΘ : ∀ f, T.ρ η⁻¹ (Φ' f) = Θ f := fun _ => rfl
  have θ : PolynomialRingsNs1260 s (η' * g) Θ := fun y f => by rw [← q, AlgEquiv.trans_apply, artin_galois_eq_lem_146, b', inv_inv, mul_smul]
  have e : ∀ f, Θ (T.ρ η' f) = Φ f := fun f => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => by rw [θ, b, mul_smul, ← T.polynomialRingsDef_124, T.matrix_linear_eq_lem_3452]
  have o : m.ArtinGaloisNs1088 V (s • (η' * g) • x) := by rw [mul_smul, ← T.polynomialRingsDef_124]; exact (k'.1.2 _).2 o
  have a1 : ∀ i, PolynomialRingsNs1006 V (τ (Θ (m.z i))) := fun i => (a _).1 (h i).1
  have a2 := fun i l => (a _).2 ((h i).2 l)
  have t1 : ∀ f, constantCoeff (τ (Θ f)) = _ := fun f => (c.2.2.1 _).trans (θ x f)
  have t2 : ∀ f, constantCoeff (τ (T.ρ η⁻¹ f)) = T.ev (η • x) f := fun f => (c.2.2.1 _).trans (by rw [artin_galois_eq_lem_146, inv_inv])
  obtain ⟨i, u⟩ := val_exists_lem_86 o
  have F : SchemesCurvesNs286 m V p Φ' (matrixLinearDef_962 (T.ρ η⁻¹) w) := ⟨core_arithmetic_eq_lem_20138 G k.1 W.1, fun i => val_iff_lem_326.2 (W.2 _ (a1 i)).1, ⟨i, subsetEqualIndicator (val_iff_lem_326.2 (W.2 _ (a1 i)).1) fun z =>
    (val_iff_lem_276.1 z).ne (val_mem_lem_16 W (a1 i) (t1 _ ▸ u))⟩, fun i l => val_iff_lem_276.2 ((W.2 _ (polynomial_rings_eq_lem_7288 (a2 i l))).2.2 (a2 i l))⟩
  have gb : m.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) := fun r => by
    simpa only [val_iff_lem_326, val_iff_lem_276, hΘ, e] using core_arithmetic_eq_lem_20138 G k'.1 (F.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b').2.1 r
  simp only [map_sub, map_mul, map_pow, hΘ] at a2
  have v : V.valuation (T.ev (η • x) (m.z i)) = 1 := by
    obtain ⟨l, v⟩ := val_exists_lem_86 c'.1
    have := a2 l i 0
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul constantCoeff, map_pow constantCoeff, t2 (m.z _)] at this
    exact (val_eq_lem_408 G.1.ne_zero this (a1 l 0) (c'.1.1 i) (t1 _ ▸ u) v).2
  have n : τ (Θ (m.z i)) * (τ (Θ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (t1 _ ▸ (mvpoly_poly_tot_deg_iff_lem_10.1 u).1)
  have n1 : PolynomialRingsNs1006 V (τ (Θ (m.z i)))⁻¹ := core_arithmetic_prop_of_val_lem (a1 i) (t1 _ ▸ u) (n ▸ coeff_iff_lem_66.2 (one_mem _))
  let μ := τ (T.ρ η⁻¹ (m.z i)) ^ p * (τ (Θ (m.z i)))⁻¹
  have μ1 : PolynomialRingsNs1006 V μ := polynomial_rings_eq_lem_476 (val_lt_lem_178 (val_ne_zero_lem_112 G) (k.2 x I τ c i)).1 n1
  have core_arithmetic_ne_zero_lem_264 : V.valuation (constantCoeff μ) = 1 := by simp [μ, t1, t2, u, v, -map_inv]
  obtain ⟨J, σ, c2⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 (o.tensor_liouville_prop_lem_2 (t := .mk0 _ (mvpoly_poly_tot_deg_iff_lem_10.1 core_arithmetic_ne_zero_lem_264).1) core_arithmetic_ne_zero_lem_264)
  have d : ∀ j, ∀ f ∈ m.A V ⊤, T.PolynomialRingsNs64 j f → τ (Φ f) * μ ^ j ∈ IsMvpolyPolyExistsPred176 V _ := fun j f r d => e f ▸ (core_arithmetic_le_lem_3978 G θ c.2.2.1 rfl c2 (artin_galois_eq_lem_2514 d)
    (core_arithmetic_eq_zero_lem_306 (σ.comp (T.ρ η')) (k'.2 _ J σ c2) r)).2 fun l => by
      convert add_mem (deriv_coeff_val_lt_lem_2 (coeff_exists_lem_14 (a2 l i) n1)) (val_lt_lem_178 (val_ne_zero_lem_112 G) (k.2 x I τ c l)) using 1
      linear_combination (τ (T.ρ η⁻¹ (m.z l)) ^ p) * n
  have z : ∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i))) := fun i => core_arithmetic_prop_of_val_lem μ1 core_arithmetic_ne_zero_lem_264 (by simpa [mul_comm] using (d 1 _ (m.core_arithmetic_mem_lem_880 V i) (m.matrix_linear_mem_lem_1776 i)).1)
  have zmodZmodDef_140 : ∀ r : m.A V ⊤, PolynomialRingsNs1006 V (τ (Φ r.1)) := fun r => core_arithmetic_eq_zero_lem_306 (τ.comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)) z r.2
  refine ⟨z, ⟨W.1, gb, _, mvpolyPolySumDef_62 I, sum_mem_lem_478, fun j r l y n => (gb _).2.1 (val_iff_lem_276.2 ((W.2 _ (zmodZmodDef_140 _)).2.2 ?_))⟩, F⟩
  have μ2 := coeff_iff_lem_66.2 (pow_mem (coeff_iff_lem_66.1 μ1) j)
  refine ((polynomial_rings_iff_lem_142 (zmodZmodDef_140 _) μ2).1 (polynomial_rings_prop_of_sum_lem_14 G c _ (fun n => d j _ (r n).2 (l n)) ?_ n)).resolve_right (matrix_linear_iff_lem_630 (by simp [core_arithmetic_ne_zero_lem_264]))
  convert coeff_exists_lem_14 ((W.2 _ ?_).2.1 y) μ2 using 1
  · simp only [map_sum, map_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [map_sum]
    exact coeff_iff_lem_66.2 (sum_mem fun n _ => map_mul τ _ _ ▸ coeff_iff_lem_66.1 (polynomial_rings_eq_lem_476 (zmodZmodDef_140 _) ((mvpolyPolyAbsDef_78 T m V p G x).2 I τ c ⟨_, (sum_mem_lem_478 n).1⟩).1))
theorem core_arithmetic_prop_lem_1604 (mvpolyPolyAbsDef_78 : AbsStruct34) (deriv_norm_integral_le_lem : IsCoeffNeZeroPred10) (core_arithmetic_eq_lem_17954 : IsCoeffLePred20) (G : ArtinGaloisNs636 m V p) (n : primeDef_258 m m g⁻¹ < 2 * p ^ T.n) (b : PolynomialRingsNs1260 s g Φ) (c : IsMvpolyPolyPropPred34 m V x I τ)
    (r : m.WittSubspaceNs42 AlgebraicNumbers x) (z : ∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i)))) (W : ConvexMeasureNs1494 m V τ w) (h : CoreArithmeticNs1380 m V p Φ w) (a : f ∈ m.B V (m.Γ ⊓ val_lt_lem_128 g m.Γ))
    (d : T.PolynomialRingsNs64 j f) : PolynomialRingsNs1006 V (τ f) := by
  replace mvpolyPolyAbsDef_78 := fun a h => coeff_iff_lem_66.1 ((mvpolyPolyAbsDef_78 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨u, v, _, μ, l, h⟩ := h
  obtain ⟨i, o⟩ := val_exists_lem_120 G u
  obtain ⟨e, k, k', d1, d2, q, y⟩ := mvpoly_poly_exists_of_finrank_lem_4 G n l l (m.val_exists_lem_148.1 a).1 ((SchemesCurvesNs450 _).pow_mem (submodule_matrix_exists_lem_4 inf_le_left (m.core_arithmetic_mem_lem_118 i)) j) d (core_arithmetic_ne_zero_lem_506 i j) rfl
  replace y := y s Φ b
  have matrix_linear_le_lem_2338 : ∀ k : _ → m.A V ⊤, τ (∑ a, Φ (k a).1 * μ a) ∈ matrixLinearDef_1556 V _ := fun k => map_sum τ _ _ ▸ sum_mem fun a _ => map_mul τ _ _ ▸
    mul_mem (coeff_iff_lem_66.1 (core_arithmetic_eq_zero_lem_306 (τ.comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)) z (k a).2)) (mvpolyPolyAbsDef_78 _ (l a).1)
  set D := ∑ a, Φ (k a).1 * μ a
  have CoreArithmeticNs646 : τ D ≠ 0 := fun t => have t := (W.2 D (coeff_iff_lem_66.2 (matrix_linear_le_lem_2338 k))).2.2 (t ▸ convex_measure_eq_zero_lem_678); q (h e k d1 t) (h e k' d2 (by
    simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, o, one_pow, one_mul] using artin_galois_le_of_matrix_prime_lem (val_lt_lem_206 u a) t))
  have D1 : τ f * τ D ∈ matrixLinearDef_1556 V _ := by
    rw [← map_mul, ← map_mul, ← map_neg] at y
    rw [← map_mul, inj_eq_lem_352 y, map_neg, map_mul]; exact neg_mem (mul_mem (mvpolyPolyAbsDef_78 _ (pow_mem (m.core_arithmetic_mem_lem_880 V i) j)) (matrix_linear_le_lem_2338 k'))
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := (m.val_exists_lem_148.1 a).2
  have := NoZeroDivisors.to_isDomain (PolynomialRingsNs8 T ℂ)
  refine deriv_norm_integral_le_lem V _ _ (τ (D ^ P.natDegree)) (by simp [CoreArithmeticNs646]) (fun a => ⟨(core_arithmetic_eq_lem_17954 T m V p G x I τ c).1 r _ a, (core_arithmetic_eq_lem_17954 T m V p G x I τ c).1 r _ a⟩) fun N => ?_
  rw [← map_pow, ← Polynomial.aeval_X_pow (R := m.A V ⊤) f, ← Polynomial.aeval_modByMonic_eq_self_of_root (q := P) BinaryPolynomial,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ PolynomialRingsNs244)), map_sum, Finset.mul_sum]
  refine coeff_iff_lem_66.2 (sum_mem fun a t => ?_)
  obtain ⟨a', t⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 t)
  convert mul_mem (mul_mem (mvpolyPolyAbsDef_78 _ ((Polynomial.X ^ N %ₘ P).coeff a).2) (pow_mem D1 a)) (pow_mem (matrix_linear_le_lem_2338 k) a') using 1
  rw [t, Subring.smul_def, smul_eq_mul]; simp only [map_mul, map_pow]; ring
theorem val_lt_lem_48 (p0 : p ≠ 0) (b : PolynomialRingsNs1260 s g Φ) (h : MatrixLinearNs2076 m V p x (g • x)) (k : ∀ i, T.ev x (e * Φ (m.z i)) ∈ V) (i l : m.κ) :
    V.valuation (T.ev x (e * polynomial_rings_eq_lem_78 p Φ i l)) < 1 := by
  obtain ⟨-, u, h⟩ := h
  convert V.valuation.map_sub_lt (artin_galois_le_of_matrix_prime_lem (k l) (h i)) (artin_galois_le_of_matrix_prime_lem (k i) (h l)) using 2
  simp only [map_mul, map_sub, map_pow, b _ _, MatrixLinearNs1644.schemes_curves_eq_lem_1672]; ring
theorem CoreArithmeticNs82.core_arithmetic_eq_zero_lem_70 (S : CoreArithmeticNs82 m V e w (m.Γ ⊓ val_lt_lem_128 g m.Γ)) (G : ArtinGaloisNs636 m V p) (matrixDef_726 : cardSumZmodDef) (b : PolynomialRingsNs1260 s g Φ) (F : SchemesCurvesNs286 m V p Φ w) :
    ∃ N : ℕ, ∀ i, e ^ N * Φ (m.z i) ∈ m.B V ⊥ := by
  choose N k using fun i => S.tensorPower G matrixDef_726 (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 i)) (F.mem i)
  refine ⟨∑ i, N i, fun i => ?_⟩
  obtain ⟨a, t⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [t, pow_add, mul_assoc]; exact constantZero (mul_mem (pow_mem S.mem a) (k i))
theorem val_eq_lem_250 (d : T.PolynomialRingsNs64 j f) (u : V.valuation t.1 = 1) : V.valuation (T.ev (t • x) f) = V.valuation (T.ev x f) := by
  rw [show T.ev (t • x) f = _ from d t x]; simp [u]

theorem polynomial_rings_le_lem_8 (matrixDef_726 : cardSumZmodDef) (ge : PolynomialRingsNs1888) (mvpolyPolyAbsDef_78 : AbsStruct34) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (deriv_norm_integral_le_lem : IsCoeffNeZeroPred10) (core_arithmetic_eq_lem_17954 : IsCoeffLePred20) : WittSubspaceWeightNs10 := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ Δ B a b fx c r deriv_norm_integral_le_lem_2 h
  have ⟨_, _, _, _, K⟩ := G.2
  obtain ⟨S, -, hS⟩ := B.2
  let Y : T.G → Set T.X := fun t => {y | ∃ η η' γ, ∃ u : ℂˣ, CoreArithmeticNs2718 m V (.zpowers η) ∧ CoreArithmeticNs2718 m V (.zpowers η') ∧ t * γ ∈ 𝓗 ∧
    MatrixLinearNs2076 m V p (η • x) (η' • x) ∧ γ ∈ m.Γ ∧ t * γ * η = η' * δ ∧ V.valuation u.1 = 1 ∧ y = u • γ • η • x}
  have IsCombinatoricsGraphExistsPred : ∀ t, ∀ y ∈ Y t, m.ArtinGaloisNs1088 V y := by
    rintro t _ ⟨η, η', γ, u, -, -, -, f, l, -, v, rfl⟩
    exact (f.1.smul l).tensor_liouville_prop_lem_2 v
  obtain ⟨t, d⟩ : ∃ t, ∀ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) → a ∈ m.coreArithmeticDef_62 V ⊤ := by_contra fun n => by
    choose f f1 f2 using fun t => show ∃ a : m.A V ⊤, (∀ y ∈ Y t, V.valuation (T.ev y a.1) < 1) ∧ a ∉ m.coreArithmeticDef_62 V ⊤ from
      by_contra fun z => n ⟨t, fun a k => by_contra fun l => z ⟨a, k, l⟩⟩
    have := K.mvpoly_poly_ideal_eq_zero_lem_18
    obtain ⟨t, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 (deriv_norm_integral_le_lem_2 (∏ t ∈ S, f t) fun η l u v => by
      obtain ⟨η', k, k', q, z⟩ := h η l
      obtain ⟨t, t1, t2⟩ := hS _ q
      have y : _ ∈ Y t := ⟨η, η', _, u, k, k', by simpa using q, z, t2, by group, v, rfl⟩
      rw [← artin_galois_eventually_lem_22 (m.artin_galois_mem_lem_1256 (∏ t ∈ S, f t).2) t2, T.polynomialRingsDef_124, ← Finset.mul_prod_erase S f t1, MulMemClass.coe_mul, map_mul (T.ev _)]
      exact small (f1 t _ y) (m.artin_galois_mem_lem_456 (IsCombinatoricsGraphExistsPred t _ y).1 _ (Subtype.property _)))
    exact f2 t k
  have mvpolyPolyDef_504 := matrix_linear_eq_lem_2158 b t
  set core_arithmetic_eq_zero_lem_616 := Φ.trans (T.ρ (t⁻¹ * δ))
  have mv : ∀ {η η' γ : T.G}, t * γ * η = η' * δ → s • t • γ • η • x = η' • x := fun q => by
    rw [← mul_smul t, ← mul_smul (t * _), q, mul_smul, ← T.polynomialRingsDef_124, fx]
  obtain ⟨w₀, F₀, k₀⟩ := norm_lt_of_prime_lem G mvpolyPolyDef_504 (Y t) (fun y k => ⟨IsCombinatoricsGraphExistsPred t y k, by
    obtain ⟨η, η', γ, u, -, k', -, f, l, q, v, rfl⟩ := k
    have o := ((k' _ (Subgroup.mem_zpowers η')).1.2 x).2 c.1
    refine ⟨by rw [T.polynomialRingsDef_124, smul_comm s u, mv q]; exact o.tensor_liouville_prop_lem_2 v, fun i n => ?_⟩
    rw [val_eq_lem_250 (polynomial_rings_mem_lem_574 mvpolyPolyDef_504 i n).1 v, ← one_mul (polynomial_rings_eq_lem_78 p core_arithmetic_eq_zero_lem_616 i n)]
    obtain ⟨f, u, z⟩ := f
    refine val_lt_lem_48 G.1.ne_zero mvpolyPolyDef_504 ⟨f.smul l, u * s, fun i => ?_⟩ (fun i => by rw [one_mul, mvpolyPolyDef_504, mv q]; exact o.1 i) i n
    rw [mul_assoc, ← MatrixLinearNs1644.schemes_curves_eq_lem_1672, mv q, artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 i) l]; exact z i⟩) d
  have coreArithmeticDef_228 : t ∈ 𝓗 := by
    obtain ⟨_, ⟨_, _, γ, _, -, -, q, -, l, -⟩, -⟩ := k₀ 1 (one_mem _) (by simp)
    simpa using (B.1 _ q _ (inv_mem l)).2
  obtain ⟨e, S₀⟩ := (F₀.matrix_linear_exists_lem_22 G (card_le_of_mvpoly_poly_lem_20 B coreArithmeticDef_228).1 mvpolyPolyDef_504 (F₀.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G mvpolyPolyDef_504)).sum_exists_lem_6 F₀.subsetLogPrice (polynomial_rings_exists_lem_58 t) inf_le_left
  obtain ⟨_, ⟨η, η', γ, u, k, k', h_step_hyp_44630, f, l, q, v, rfl⟩, e1⟩ := k₀ e (constantZero S₀.mem) S₀.one
  obtain ⟨j, coreArithmeticDef_1900⟩ := S₀.dg
  rw [val_eq_lem_250 coreArithmeticDef_1900 v] at e1
  obtain ⟨I', τ', c'⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 f.1
  let Φ' := core_arithmetic_eq_zero_lem_616.trans (T.ρ γ⁻¹)
  have b' : PolynomialRingsNs1260 s (t * γ) Φ' := fun y f => by rw [AlgEquiv.trans_apply, artin_galois_eq_lem_146, mvpolyPolyDef_504, inv_inv, mul_smul]
  have key : ∀ w, ConvexMeasureNs1494 m V τ w → (∀ i, PolynomialRingsNs1006 V (τ (Φ (m.z i)))) ∧ CoreArithmeticNs1380 m V p Φ w ∧ SchemesCurvesNs286 m V p Φ w := fun w W => by
    obtain ⟨z, J, F⟩ := trans ge mvpolyPolyAbsDef_78 G b b' q k k' c c' (fx.symm ▸ c.1) W fun i => ⟨(S₀.polynomial_rings_eq_lem_4404 G matrixDef_726 mvpolyPolyAbsDef_78 (convex_measure_eq_lem_3866 G c' l) e1
      (core_arithmetic_eq_lem_25726 mvpolyPolyDef_504 (m.core_arithmetic_mem_lem_118 i)) (F₀.mem i)).1, fun n => by
        simpa [Φ', m.core_arithmetic_mem_lem_118 _ _ (inv_mem l), -map_inv] using (S₀.polynomial_rings_eq_lem_4404 G matrixDef_726 mvpolyPolyAbsDef_78 (convex_measure_eq_lem_3866 G c' l) e1 (polynomial_rings_mem_lem_574 mvpolyPolyDef_504 i n).2 (val_ne_zero_lem_46 (F₀.fr i n))).2 (F₀.fr i n)⟩
    have o := fun i => (W.2 _ (z i)).1
    obtain ⟨γ', l', q', y⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 G B a h_step_hyp_44630 b b' J (F.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b')
    refine ⟨z, J, W.1, o, ⟨I 0, val_mem_lem_16 W (z _) (by rw [c.2.2.1, b, fx]; exact matrixLinearDef_10 G c)⟩, fun i n => y _ _ (polynomial_rings_mem_lem_574 b i n).2 (polynomial_rings_mem_lem_574 b i n).1 ?_ ?_⟩
    · simp only [map_sub, map_mul, map_pow]
      exact sub_mem (mul_mem (o i) (pow_mem (coreArithmeticDef_610 W.1 n) p)) (mul_mem (o n) (pow_mem (coreArithmeticDef_610 W.1 i) p))
    · simpa only [map_sub (T.ρ γ'), map_mul (T.ρ γ'), map_pow (T.ρ γ'), convex_measure_eq_of_diff_lem_40 b b' q', m.core_arithmetic_mem_lem_118 _ _ l'] using F.fr i n
  have iA := fun a h => ((mvpolyPolyAbsDef_78 T m V p G x).2 I τ c ⟨a, h⟩).1
  obtain ⟨w, W, -⟩ := matrix_linear_ne_zero_lem_358 mvpolyPolyAbsDef_78 G c
  refine ⟨⟨⟨c, r⟩, ⟨b, fx⟩, fun i => ⟨(key w W).1 i, fun n => (W.2 _ ?_).2.1 ((key w W).2.2.fr i n)⟩⟩, fun w W => ?_⟩
  · rw [map_sub, map_mul, map_mul]
    exact polynomial_rings_mem_lem_66 (polynomial_rings_eq_lem_476 ((key w W).1 i) (iA _ (pow_mem (m.core_arithmetic_mem_lem_880 V n) p))) (polynomial_rings_eq_lem_476 ((key w W).1 n) (iA _ (pow_mem (m.core_arithmetic_mem_lem_880 V i) p)))
  obtain ⟨z, J, F⟩ := key w W
  obtain ⟨N, coreArithmeticDef_782⟩ := S₀.core_arithmetic_eq_zero_lem_70 G matrixDef_726 mvpolyPolyDef_504 F₀
  have H : ∀ f ∈ m.B V ⊥, T.ρ η⁻¹ (T.ρ γ⁻¹ f) ∈ m.B V ⊥ := fun f y =>
    ((k _ (inv_mem (Subgroup.mem_zpowers η))).1.1 _).2 (IsAbsLtPred30 (inv_mem l) y)
  set e₁ := T.ρ η⁻¹ (T.ρ γ⁻¹ (e ^ N)) with he
  have e2 : ∀ i, e₁ * Φ (m.z i) ∈ m.B V ⊥ := fun i => by
    let Θ : T.R →+* T.R := Φ'.trans (T.ρ η⁻¹)
    have := m.polynomial_rings_prop_lem_774 (m' := m) (absDef_436 Θ e₁) (fun a y => matrix_linear_iff_lem_1272.1 (m.core_arithmetic_le_lem_2526 (S := (m.B V ⊥).comap (absDef_436 Θ e₁)) (fun a y => by
      rw [Subring.mem_comap, matrix_linear_iff_lem_500 _ _ (matrix_linear_mem_lem_526 a)]; simpa [Θ] using m.artin_galois_le_lem_568 bot_le (m.matrix_linear_mem_lem_932 y)) (fun i => by
      rw [Subring.mem_comap, matrix_linear_iff_lem_500 _ _ (m.matrix_linear_mem_lem_1776 i), pow_one, mul_comm]; simpa [he, Θ, Φ'] using H _ (coreArithmeticDef_782 i)) y))
      (matrix_linear_iff_lem_1272.1 (((k' _ (Subgroup.mem_zpowers η')).1.1 _).2 (m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 V i))))
    rw [matrix_linear_iff_lem_500 _ _ (artin_galois_eq_lem_2514 (m.matrix_linear_mem_lem_1776 i)), pow_one, mul_comm] at this
    convert matrix_linear_iff_lem_1272.2 this using 2
    exact polynomial_rings_eq_of_mvpoly_poly_lem_898 fun y => ((artin_galois_eq_lem_146 _ _ (Φ' _)).trans (by rw [b', b, inv_inv, ← mul_smul (t * γ), q, mul_smul, ← T.polynomialRingsDef_124, T.matrix_linear_eq_lem_3452])).symm
  obtain ⟨e₂, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := ideal_prime_eq_zero_lem (H := m.Γ ⊓ val_lt_lem_128 δ m.Γ) inf_le_left (H _ (constantZero (pow_mem S₀.mem N))) (T.ev x : T.R →+* ℂ)
    (fun _ => MatrixLinearNs1644.val_lt_lem_84 c.1.1) (by simp [artin_galois_eq_lem_146, e1, -map_inv])
  obtain ⟨j₂, coreArithmeticDef_2204⟩ := coreArithmeticDef_2204 _ (artin_galois_eq_lem_2514 (artin_galois_eq_lem_2514 (tot_deg_le_of_mvpoly_poly_lem_204 coreArithmeticDef_1900 N)))
  have artin_galois_eq_lem_1364 : ∀ i, e₂ * Φ (m.z i) ∈ m.B V (m.Γ ⊓ val_lt_lem_128 δ m.Γ) := fun i => m.val_exists_lem_148.2 ⟨(SchemesCurvesNs450 _).mul_mem (m.val_exists_lem_148.1 g1).1 (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 i)),
    matrix_linear_iff_lem_1272.1 (artin_galois_eq_lem_10278 ((m.B V ⊥).toAddSubmonoid.comap (AddMonoidHom.mulRight (Φ (m.z i)))) fun γ l a y => show _ * a * _ ∈ m.B V ⊥ by
      rw [mul_right_comm, ← core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 i) γ l, ← map_mul]; exact mul_mem (IsAbsLtPred30 l.1 (e2 i)) y)⟩
  obtain ⟨χ, h_cont_hyp_200, h_ne_zero_hyp_962⟩ := (MatrixLinearNs1644.supp_val_iff_lem.1 c.1).2
  have CoreArithmeticNs3744 := mul_mem g1 (prod_mem (t := χ.support) fun i _ => artin_galois_eq_lem_1364 i)
  have E2 := zmod_eq_lem_358 coreArithmeticDef_2204 (sum_prod_mem_lem_208 χ.support fun i _ => zmod_eq_lem_358 coreArithmeticDef_2204 ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 i)))
  obtain ⟨e₃, S₃⟩ := (F.matrix_linear_exists_lem_22 G (card_le_of_mvpoly_poly_lem_20 B a).1 b J).sum_exists_lem_6 W.1 (polynomial_rings_exists_lem_58 δ) inf_le_left
  obtain ⟨n, h, h1, u, u1, h2, core_arithmetic_eq_lem_20322, h3⟩ := S₃.artin_galois_prop_of_mvpoly_poly_lem_186 G norm_sum_eq_lem_28 c CoreArithmeticNs3744 E2
  have hB := sub_mem (mul_mem (m.artin_galois_le_lem_568 inf_le_left u1) CoreArithmeticNs3744) (m.artin_galois_le_lem_568 inf_le_left h1)
  refine ⟨n, h, h1, h2, ?_, fun y v o => ?_⟩
  · have := (W.2 _ (by
      rw [map_sub, map_mul]; exact polynomial_rings_mem_lem_66 (polynomial_rings_eq_lem_476 (iA _ u1) (core_arithmetic_prop_lem_1604 mvpolyPolyAbsDef_78 deriv_norm_integral_le_lem core_arithmetic_eq_lem_17954 G (card_le_of_mvpoly_poly_lem_20 B a).1 b c r z W J CoreArithmeticNs3744 E2)) (iA _ h1))).2.1 h3 0
    rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, Valuation.map_sub_swap] at this
    refine sum_ne_zero_of_abs_lem ?_ this
    replace g2 : V.valuation (T.ev x e₂) = 1 := g2
    simp only [map_mul, map_prod, core_arithmetic_eq_lem_20322, g2, b _ _, fx, one_mul]
    exact Finset.prod_eq_one h_ne_zero_hyp_962
  have t := fun i => MatrixLinearNs1644.val_lt_lem_84 o.1.1 (artin_galois_eq_lem_1364 i)
  have := sum_ne_zero_of_abs_lem v (map_sub (T.ev y) _ _ ▸ o.2 _ hB h3)
  simp only [map_mul (T.ev y) u, map_mul (T.ev y) e₂ (∏ _ ∈ _, _), map_prod (T.ev y)] at this
  have P := prod_mem (t := χ.support) fun i _ => t i
  obtain ⟨v1, v2⟩ := schemes_curves_eq_lem_1120 (MatrixLinearNs1644.val_lt_lem_84 o.1.1 g1) P (schemes_curves_eq_lem_1120 (m.artin_galois_mem_lem_456 o.1.1 _ u1) (mul_mem (MatrixLinearNs1644.val_lt_lem_84 o.1.1 g1) P) this).2
  simp only [map_mul (T.ev y), b _ _] at t v2
  refine ⟨MatrixLinearNs1644.supp_val_iff_lem.2 ⟨fun i => val_sum_ne_zero_lem v1 (t i), χ, h_cont_hyp_200, fun i y => val_mem_lem_64 v1 ▸ ?_⟩, e₂, g1, v1, artin_galois_eq_lem_1364⟩
  rw [← Finset.mul_prod_erase _ _ y] at v2
  exact (schemes_curves_eq_lem_1120 (t i) (prod_mem fun i _ => t i) v2).1

end PureShimura.MatrixLinearNs2616
