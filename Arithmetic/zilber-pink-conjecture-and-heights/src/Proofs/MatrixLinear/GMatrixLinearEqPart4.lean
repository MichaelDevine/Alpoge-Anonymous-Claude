import Proofs.PolynomialRings.GMatrixLinear1426

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs14.G
open Matrix Complex MvPolynomial PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.ArtinGaloisNs1350
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
variable {D D' : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {Y : PolynomialRingsNs2228} {sum_le_lem_556 : IsAnalyticNormEventuallyPred} {T : CombinatoricsGraphNs618} (K : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).PolynomialRingsNs1332 T)

theorem matrix_linear_eq_lem_4934 (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem witt_eq_of_prime_lem_20 (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem matrix_linear_iff_lem_902 {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ core_arithmetic_exists_lem_64.ConvexMeasureSitesNs M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, (K.g.symm g).1.1 = matrixMatrixDef_106 γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (core_arithmetic_exists_lem_64.convex_measure_mem_lem_12.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := core_arithmetic_exists_lem_64.convex_measure_mem_lem_12.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def core_arithmetic_eq_zero_of_matrix_lem_2 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, mvpoly_poly_coeff_le_lem_62⟩
theorem matrix_linear_eq_lem_996 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : core_arithmetic_eq_zero_of_matrix_lem_2 y = ⟨y, h⟩ := dif_pos h
def coreArithmeticDef_730 (J : matrixLinearDef_1426 (D := D) (D' := D) 1 1) (n : c.N = matrixLinearDef_510 D.L D.y₀) : ArtinGaloisNs300 T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((SchemesCurvesNs400 D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (witt_eq_of_prime_lem_20 K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact witt_eq_of_prime_lem_20 K x'⟩, fun ⟨s, e⟩ => by rw [e, matrix_linear_eq_lem_4934]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (core_arithmetic_eq_lem_4480 (K.g.symm g)).core_arithmetic_eq_lem_134,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (witt_eq_of_prime_lem_20 K x), T.polynomialRingsDef_124, matrix_linear_eq_lem_4934, ← matrix_linear_eq_lem_4934 K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => matrix_linear_iff_lem_902 K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, core_arithmetic_eq_zero_of_matrix_lem_2 y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, matrix_linear_eq_lem_996 h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (matrix_linear_eq_lem_996 ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [matrix_linear_eq_lem_996 h])),
      k.trans (congrArg (· ^ _) (det_eq_lem_164 c Y _ _))⟩⟩
  polynomial_rings_iff_lem_218 M i f p := by
    have q : ∀ {f} (m : f ∈ D.IsNormAbsExistsPred8), (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).ArtinGaloisNs1316 (core_arithmetic_exists_lem_64.ConvexMeasureSitesNs M) (T.k * i) (mk m) ↔ D.ArtinGaloisNs1316 M (T.k * i) f := fun m =>
      polynomial_rings_iff_lem_106 c Y sum_le_lem_556 core_arithmetic_exists_lem_64 J m fun y => by rw [matrix_linear_ne_zero_lem_240, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.polynomial_rings_iff_lem_218 _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (matrix_linear_iff_lem_902 K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [matrix_linear_eq_lem_996 h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.artin_galois_prop_lem_1672
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [matrix_linear_eq_lem_996 y.2])
    refine (q (core_arithmetic_mem_lem_1202 (artin_galois_lt_of_sum_lem Finset.univ fun z => (CoreArithmeticNs3660 D).smul_mem (matrix_linear_mem_lem_1170 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((core_arithmetic_eq_lem_20770 _ h).trans (hF _ _)).symm))).1 fun (g : SchemesCurvesNs400 D) m => (mvpoly_poly_mem_lem_130 c Y sum_le_lem_556 g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (det_eq_lem_164 c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.matrix_linear_eq_lem_3452 (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (matrix_linear_iff_lem_902 K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem prod_exists_lem (J₁ n) {α β j} (h : MatrixLinearNs2386 D D' α β) (J : matrixLinearDef_1426 α j) (C : D'.LinearRecurrenceNs6) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (coreArithmeticDef_730 K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((coreArithmeticDef_730 K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (mvpoly_poly_eq_lem_4 α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C p d wt
  obtain ⟨m, ε, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, E, val_fld_5106⟩ := K.finrankDef_12 _ _ _ _ _ e b k
  replace log_sum_prod_exists_lem := fun y i => (log_sum_prod_exists_lem y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ArtinGaloisNs2080.P.deriv_val_exists_of_mvpoly_poly_lem ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.convex_measure_mem_lem_12, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (witt_eq_of_prime_lem_20 K x)).trans
      ((m.matrix_linear_mem_lem_1776 i _ _).trans ?_)⟩, abelian_heights_eq_lem_2914, val_fld_1812⟩, ζ, (matrix_linear_mem_lem_1776.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (matrix_linear_eq_lem_996 q)).trans (log_sum_prod_exists_lem ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [log_sum_prod_exists_lem, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have convexMeasureDef_642 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, linear_recurrence_eq_lem_228⟩ := val_fld_5106 σ _ _ (fun b t => ArtinGaloisNs2080.P.polynomial_rings_exists_lem_56 (matrix_linear_ne_zero_lem_38 _ (.inr ⟨b, t, rfl⟩)) a) (core_arithmetic_eq_lem_2488 c Y sum_le_lem_556 h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := polynomial_rings_eq_lem_5364 ((C.ex M σ p d (ArtinGaloisNs2080.P.polynomial_rings_exists_lem_56 (matrix_linear_ne_zero_lem_38 _ (.inl rfl)) a)).2 _ _ v t (MatrixLinearNs806.core_arithmetic_dvd_lem_168 t' r)).2.2 ((map_ne_zero σ).2 (convexMeasureDef_642 y)) (convexMeasureDef_642 y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := linear_recurrence_eq_lem_228 N A t (fun γ m => (h.convex_measure_mem_lem_12.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem core_arithmetic_eq_lem_17774 (Y : PolynomialRingsNs2228) : IsComplexAnalyticEqPred156 := fun absDef_436 sum_le_lem_556 matrix_linear_eq_zero_of_norm_lem_2 => by
  have norm_abs_exists_lem_4 : ∀ {D D' : PolynomialRingsNs280} {α β}, MatrixLinearNs2386 D D' α β → ∃ j, matrixLinearDef_1426 α j ∧ (D = D' → α ≍ (1 : CoreArithmeticNs1920 D.n ℚ) → j = 1) := fun h =>
    h.core_arithmetic_eq_lem_134.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := matrix_linear_eq_zero_of_norm_lem_2 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : PolynomialRingsNs280, matrixLinearDef_1426 (D := D) (D' := D) 1 1 := fun D => (norm_abs_exists_lem_4 core_arithmetic_exists_lem_64).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : PolynomialRingsNs280} {α β j}, MatrixLinearNs2386 D D' α β → matrixLinearDef_1426 α j → ∀ (C : D'.LinearRecurrenceNs6) {M w}, 0 < M → 3 ∣ M → AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w → ∀ e,
      ∃ (c : ComplexAnalyticNs30 D) (T : CombinatoricsGraphNs618), c.N = matrixLinearDef_510 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((matrix_linear_eq_lem_14106 c Y sum_le_lem_556).PolynomialRingsNs1332 T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_linear_le_lem_368 D) (Y.matrix_linear_le_lem_368 D')
    obtain ⟨_, θ, -, -, m⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C p d wt
    obtain ⟨T, k⟩ := absDef_436 (matrix_linear_eq_lem_14106 c Y sum_le_lem_556) _ ⟨⟨_, w, _, e, θ, m.toComplexAnalyticNs18, rfl⟩, mvpoly_poly_exists_lem_2 c Y sum_le_lem_556 h J C⟩
    have := (Y.complex_analytic_eq_lem_634 D D' α ⊤ _ h.prime_spectrum_ideal_norm_ideal_le_lem_2 CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_prop_lem_2132).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.finrankDef_12 ⊤ D.y₀ = matrixLinearDef_510 D.L D.y₀ by rw [PolynomialRingsNs280.finrankDef_12, show matrixLinearDef_666 (⊤ : MatrixLinearNs1520 D.n) = ⊤ from top_unique fun _ _ => L.matrix_linear_mem_lem_2534, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ mvpoly_poly_coeff_le_lem_62)).1.trans this), k⟩
  refine ⟨fun D l D' C α M convexMeasureDef_642 h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, MatrixLinearNs2386 D (D' i) (α i) β)
    choose j J _ using fun i => norm_abs_exists_lem_4 (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, convexMeasureDef_642⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, convexMeasureDef_642⟩)
    exact ⟨T, coreArithmeticDef_730 K (J₁ D) n, fun i => (prod_exists_lem K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key core_arithmetic_exists_lem_64 (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := prod_exists_lem K (J₁ D) n core_arithmetic_exists_lem_64 (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [matrix_linear_ne_zero_lem_240, mul_comm])⟩

end PureShimura.MatrixLinearNs14.G
