import Proofs.MatrixLinear.CoreArithmeticNs1206PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv IsFinrankEqZeroPred ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 AbelianHeightsNs314 CoreArithmeticNs1252 ConvexMeasureNs58 IsValExistsPred)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : CoreArithmeticNs226 p} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {f f' : T.R}

theorem matrix_linear_eq_lem_7206 {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : CoreArithmeticNs1252 v C h y) (b : CoreArithmeticNs1252 v C h' y) : CoreArithmeticNs1252 v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem val_lt_lem_294 (matrix_linear_le_of_matrix_lem_2 : ∀ x, IsArtinGaloisExistsPred334 v C (o.pr x) ↔ ∃ t : ℂˣ, m.ArtinGaloisNs1088 v.V (t • x)) (K : CoreArithmeticNs2718 m v.V Δ) (polynomialRingsDef_452 : m.ArtinGaloisNs1088 v.V x) (convexMeasureDef_866 : m.WittSubspaceNs42 AlgebraicNumbers x) {O}
    (h : IsMatrixLinearExistsPred618 v o m A O) (a : y ∈ O) (i : IsArtinGaloisExistsPred334 v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.ArtinGaloisNs1088 v.V z ∧ o.pr z = y ∧ T.PolynomialRingsNs64 j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → mvpoly_poly_eq_lem_4 (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (matrix_linear_le_of_matrix_lem_2 z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((polynomial_rings_exists_lem_664 t z).symm ▸ a)
  exact ⟨_, j, f, b, P, polynomial_rings_exists_lem_664 t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 polynomialRingsDef_452)
    (fun i => by rw [← inv_inv η, ← artin_galois_eq_lem_146]; exact linear_recurrence_le_lem convexMeasureDef_866 _) w⟩
theorem matrix_det_eq_lem_252 (K : CoreArithmeticNs2718 m v.V Δ) (polynomialRingsDef_452 : m.ArtinGaloisNs1088 v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.PolynomialRingsNs64 j f) (d' : T.PolynomialRingsNs64 j' f')
    (h : ¬ PolynomialRingsNs2168 v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 polynomialRingsDef_452
  have l := (v.V.valuation_le_one_iff _).2 (val_lt_lem_84 P b)
  have l' := (v.V.valuation_le_one_iff _).2 (val_lt_lem_84 P b')
  rw [val_eq_lem_268 (zmod_eq_lem_358 d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem schemes_curves_eq_lem_1218 (lv : F.CanonicalHeights) : IsConvexMeasureEqPred192 := by
  intro matrixDetMatrixDef_20 mvpoly_poly_ideal_mem_lem_2 schemes_curves_eq_lem_2736 core_arithmetic_eq_lem_16304 core_arithmetic_eq_lem_19024 polynomial_rings_prop_lem_342 matrix_linear_iff_lem_120 matrix_linear_eq_lem_2624 matrix_linear_eq_lem_6756 matrix_linear_eq_lem_8890 h_step_hyp_44524 mvpoly_poly_tot_deg_exists_lem_44 S al D c 𝔱 abs_lt_lem_418 n n0
  have M0 : 0 < 3 * n := by omega
  have LinearRecurrenceNs110 := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 (S.C D) M0 LinearRecurrenceNs110
  obtain ⟨x, rfl, convexMeasureDef_866⟩ := (polynomial_rings_prop_lem_342 _ _ _ _ o m M0 LinearRecurrenceNs110 is).1 _ (matrix_linear_iff_lem_120 D c 𝔱 abs_lt_lem_418).1
  obtain ⟨I, -⟩ := m.core_arithmetic_eq_lem_19028 x
  have := (matrix_linear_iff_lem_120 D _ 𝔱 abs_lt_lem_418).2.1.to_subtype
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (matrix_linear_eq_lem_8890 S al D _ 𝔱 _ T o m abs_lt_lem_418 M0 LinearRecurrenceNs110 is) (h_step_hyp_44524 S al D _ 𝔱 _ T o m abs_lt_lem_418 M0 LinearRecurrenceNs110 is)) fun r _ hr ⟨mvpoly_poly_le_of_submodule_lem, den⟩ => ?_
  choose W _ _ _ mvpoly_poly_le_of_submodule_lem using fun U : {U | IsFinrankEqZeroPred (o.pr x) 𝔱 U} => mvpoly_poly_le_of_submodule_lem U U.2 x rfl convexMeasureDef_866 I
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_linear_prop_of_prime_lem_28 mvpoly_poly_le_of_submodule_lem) (core_arithmetic_eq_lem_14050 den (matrix_linear_exists_of_prime_lem_12 matrix_linear_eq_lem_6756 al M0 LinearRecurrenceNs110 is hr))) (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (prime_eq_lem_224 (polynomial_rings_prop_lem_342 _ _ _ _ o m M0 LinearRecurrenceNs110 is).2)
    (prime_eq_lem_224 (matrix_linear_eq_lem_2624 _ _ _ _ o m M0 LinearRecurrenceNs110 is).2.1)) (core_arithmetic_eq_lem_14050 (mvpoly_poly_tot_deg_exists_lem_44 S al D _ 𝔱 _ T o m abs_lt_lem_418 M0 LinearRecurrenceNs110 is) (core_arithmetic_eq_lem_10130 ((mvpoly_poly_ideal_mem_lem_2 T m m).2 x convexMeasureDef_866)))))
    fun p v hp ⟨⟨mvpoly_poly_le_of_submodule_lem, den, K⟩, ⟨⟨G, matrix_linear_le_of_matrix_lem_2, op, _, op'⟩, matrixLinearDef_900⟩, measurableDef_2, polynomialRingsDef_452⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o m M0 LinearRecurrenceNs110 is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl polynomialRingsDef_452
  have top : ∀ η ∈ Δ, IsMatrixMemPred4 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.matrix_linear_eq_zero_lem_210 D.mem (ext_iff_mulVec.2 fun z => by rw [L.matrix_eq_lem_1910, L.matrix_linear_iff_lem_1120.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : CoreArithmeticNs1920 D.n ℚ → Prop}, (∃ α, IsMatrixMemPred4 r (3 * n) U α ∧ Q α) → ∃ j α, ArtinGaloisNs3002 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.matrix_linear_iff_lem_1120.2 fun x k => by rw [L.matrix_eq_lem_1910, h x k, neg_zero]), e⟩
  have two : ∀ U, IsFinrankEqZeroPred (o.pr x) 𝔱 U → ∀ A, ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 v.V A → ∀ O O', IsMatrixLinearExistsPred618 v o m A O → IsMatrixLinearExistsPred618 v o m A O' → (∃ y ∈ D.submoduleAbsDef U (o.pr x), y ∈ O) →
      (∃ y ∈ D.submoduleAbsDef U (o.pr x), y ∈ O') → ∃ α, IsMatrixMemPred4 r (3 * n) U α ∧ mvpoly_poly_eq_lem_4 α (o.pr x) ∈ O ∧ mvpoly_poly_eq_lem_4 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (matrix_linear_eq_lem_2624 _ _ _ _ o m M0 LinearRecurrenceNs110 is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K polynomialRingsDef_452 convexMeasureDef_866 h a ((mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K polynomialRingsDef_452 convexMeasureDef_866 h' a' ((mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := matrix_det_eq_lem_252 K polynomialRingsDef_452 b b' d d' fun t => by
      have i := (schemes_curves_eq_lem_2736 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).2 Δ j j' g f (val_iff_lem_46 bot_le b) f' (val_iff_lem_46 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (mvpoly_poly_le_of_submodule_lem ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := matrix_det_eq_lem_252 K₀ polynomialRingsDef_452 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.ArtinGaloisNs1088 v.V z → ⟨f, (core_arithmetic_eq_lem_16304 T m _ p G).1.le b⟩ ∈ m.coreArithmeticDef_62 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (core_arithmetic_eq_lem_19024 T m _ p G).1 f (val_iff_lem_46 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, tac_step_4⟩ := G.2
      exact (tac_step_4.mvpoly_poly_ideal_eq_zero_lem_18.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, matrix_linear_eq_lem_7206 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := matrixLinearDef_900 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, IsMatrixLinearExistsPred618 v o m m.Γ O → IsMatrixLinearExistsPred618 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (val_iff_lem_46 l.2.1)
    exact (two U rk A l (measurableDef_2 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, matrix_linear_eq_lem_7206 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := matrixLinearDef_900 M 0 cp
  have E := measurableDef_2 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := val_lt_lem_294 matrix_linear_le_of_matrix_lem_2 K₀ polynomialRingsDef_452 convexMeasureDef_866 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := matrix_det_eq_lem_252 K₀ polynomialRingsDef_452 b b c c fun t => by
      have b := val_iff_lem_46 bot_le (mul_mem b b)
      have := (core_arithmetic_eq_lem_19024 T m _ p G).1 _ b (((core_arithmetic_eq_lem_19024 T m _ p G).2 Δ x K₀ (artin_galois_le_of_val_lem lv is g) polynomialRingsDef_452 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end PureShimura.MatrixLinearNs832.CoreArithmeticNs1206
