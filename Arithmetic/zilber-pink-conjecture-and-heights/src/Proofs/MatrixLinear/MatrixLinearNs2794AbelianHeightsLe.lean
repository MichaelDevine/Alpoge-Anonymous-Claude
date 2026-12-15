import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.BMono
import Proofs.ArtinGalois.MatrixLinearNs192CoreArithmeticEq
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2794
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436
open PureShimuraBounds (PolynomialRingsNs712 PolynomialRingsNs410 ArtinGaloisNs818)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le core_arithmetic_le_lem_4468)
open CoreArithmeticNs1418.U (A)
theorem abelian_heights_le_lem_14 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (hF : ∀ R, PureShimuraBounds.ContainsSpecialLinear R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((PureShimuraBounds.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨artin_galois_eq_lem_2998, d, t⟩ : ContainsSpecialLinear x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998)).trans (CoreArithmeticNs1418.U.core_arithmetic_le_lem_980 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (PureShimuraBounds.B.abs_le_lem_1766 artin_galois_eq_lem_2998 (f (f (A.coreArithmeticDef_56 (k := 0) t))) 8)
  have complex_analytic_eq_lem_432 : A 6 x 20 (g₀ + g' + 65536) :=
    A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 ((Nat.le_of_add_right_le l).trans a0)) (Le.coreArithmeticDef_56 (l'.trans a0))) Le.abelian_heights_le_lem_14)
  have core_arithmetic_le_lem_6554 : A 6 x 38 (E 9 (g₀ + g' + 65536)) := PureShimuraBounds.B.abs_le_lem_1766 artin_galois_eq_lem_2998 complex_analytic_eq_lem_432 9
  have am : A 6 x 40 M := hM.trans_le (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.core_arithmetic_eq_lem_178 (Le.add (Le.coreArithmeticDef_56 core_arithmetic_le_lem_6554) (Le.coreArithmeticDef_56 (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 h) (Le.coreArithmeticDef_56 (a0.mono (by omega)))) (Le.coreArithmeticDef_56 (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 a0.mono) (Le.coreArithmeticDef_56 am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 d)) (Le.coreArithmeticDef_56 a1))).core_arithmetic_le_lem_54 (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have polynomial_rings_le_lem_1128 : A 6 x 52 _ := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.coreArithmeticDef_56 a3) (Le.coreArithmeticDef_56 am.mono)) (Le.coreArithmeticDef_56 ar.mono))).core_arithmetic_le_lem_54 (r := 8)
  have absSumDef_22 : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans complex_analytic_eq_lem_432.mono
  have matrixLinearDef_184 : A 6 x 42 b := hb.trans (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.mul (Le.add (Le.mul (Le.coreArithmeticDef_56 ar) (Le.coreArithmeticDef_56 ar)) Le.abelian_heights_le_lem_14)
    (Le.pow (Le.coreArithmeticDef_56 am) (Le.add (Le.coreArithmeticDef_56 absSumDef_22) (Le.coreArithmeticDef_56 absSumDef_22)))))
  have polynomial_rings_exists_lem_148 : A 6 x 58 _ := ad 15 ((A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 polynomial_rings_le_lem_1128) (Le.add (Le.coreArithmeticDef_56 matrixLinearDef_184.mono) (Le.core_arithmetic_eq_lem_126 le_rfl)))).core_arithmetic_le_lem_54 (r := 6))
  exact ((A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 polynomial_rings_exists_lem_148) (Le.coreArithmeticDef_56 a1.mono))).core_arithmetic_le_lem_54 (r := 6)).mono
open Matrix PureShimura MixedShimura
variable {n R R' : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}
theorem ht {x : Fin n → ℚ} (h : AbelianHeightsNs252 R x) (l : R ≤ R') : AbelianHeightsNs252 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem core_arithmetic_prop_lem_2 {V} (h : CutOutInWeight D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem core_arithmetic_lt_lem_330 {C C' : ℕ → ℕ} (h : OptimalBound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨core_arithmetic_prop_lem_2 z.1 (l δ), z.2⟩⟩⟩
theorem ExpStruct28 (h : ConvexMeasurePermNs D R) (l : R ≤ R') : ConvexMeasurePermNs D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem IsArtinGaloisLtPred2 (h : WittSubspaceNs16 D μ₀ Γ R) (l : R ≤ R') : WittSubspaceNs16 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem polynomial_rings_exists_lem_10 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => polynomial_rings_exists_lem_10 (h.2.2 j) l⟩
theorem polynomialRingsDef_692 {g : ℕ} {B : CoreArithmeticNs3622 g} (h : MatrixLinearNs2200 B R) (l : R ≤ R') : MatrixLinearNs2200 B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => polynomial_rings_exists_lem_10 (h.2.2.2 x y z) l⟩
theorem polynomial_rings_eq_lem_2330 {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {e : CoreArithmeticNs40 D μ₀ r B 𝔲} (h : IsMatrixExistsPred86 e R) (l : R ≤ R') : IsMatrixExistsPred86 e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨ExpStruct28 a l, b.trans l, polynomialRingsDef_692 c l, fun x y => polynomial_rings_exists_lem_10 (d x y) l, fun x y z => polynomial_rings_exists_lem_10 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem sum_ne_zero_of_abs_lem (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D R) (l : R < R') : PureShimuraBounds.B.MatrixLinearExpansionNs D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (norm_le_lem_130 R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : CoreArithmeticStruct268) (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (al : OptimalSubvarieties.IsMvpolyPolyFinrankLePred10 6) {g M : ℕ} (lv : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M) (r : ℕ) :
    (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 (OptimalSubvarieties.absDef_574 g r) (OptimalSubvarieties.co M) 𝒯) ∧ MatrixLinearNs2372.F.IsAbsExistsPred300 (OptimalSubvarieties.absDef_574 g r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (OptimalSubvarieties.co M)) (OptimalSubvarieties.MatrixLinearNs192.TensorLiouvilleNs24 M) := by
  have tac_step_4 := (go g M lv).good
  obtain ⟨⟨𝒯, finrankDef_12⟩, -⟩ := u.b.val_fld_2890 g r M _ _ tac_step_4
  obtain ⟨D₀, ε, -, d⟩ := ArtinGaloisNs298.PolynomialRingsNs58.core_arithmetic_prop_of_matrix_norm_lem u.l.val_fld_3830 (u.b.val_fld_5832 g r M _ _ tac_step_4) finrankDef_12
  have matrix_linear_le_lem_1054 : MatrixLinearNs2372.F.IsAbsExistsPred300 _ (MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred32 D₀.θ Set.univ) _ := (u.G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 ε d] at matrix_linear_le_lem_1054
  exact ⟨⟨𝒯, finrankDef_12⟩, matrix_linear_le_lem_1054⟩
theorem matrix_linear_eq_lem_4992 (u : CoreArithmeticStruct268) (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (al : OptimalSubvarieties.IsMvpolyPolyFinrankLePred10 6) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) : IsCoreArithmeticLePred454 :=
    fun core_arithmetic_eq_lem_21204 sat primeDef_258 bal h_step_hyp_29640 F matrixLinearDef_1292 hF emb polynomial_rings_iff_lem_290 mp up deriv_norm_integral_le_lem_2 n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := core_arithmetic_le_lem_4074 matrixLinearDef_1292
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (ExpStruct28 h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := polynomial_rings_iff_lem_290 n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, witt_subspace_eq_lem_336, cs, matrixLinearDef_486⟩ := bal B.D g m₀ c₀ _ (sum_ne_zero_of_abs_lem norm_le_lem_130 s1.2.2.1.1 (lt _)) s2
  choose! τ mvpoly_poly_le_of_submodule_lem using on g' _ m _ _ c B.D.mem
  replace s1 := polynomial_rings_eq_lem_2330 s1 ((lt _).le.trans (core_arithmetic_le_lem_4468 8 _))
  have abelianHeightsDef_526 := (lt (s + 65536)).le.trans ((lt _).le.trans (core_arithmetic_le_lem_4468 8 _))
  generalize hR : CoreArithmeticNs1418.E 8 (F (F (s + 65536))) = R at s1 abelianHeightsDef_526 witt_subspace_eq_lem_336 cs
  obtain ⟨M, hM⟩ : ∃ M, M = (CoreArithmeticNs1418.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, ArtinGaloisNs298.ConvexMeasureSitesNs k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, core_arithmetic_le_lem_4728, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs mvpoly_poly_le_of_submodule_lem q0 witt_subspace_eq_lem_336 matrixLinearDef_486 (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, finrankDef_12⟩, matrix_linear_le_lem_1054⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have mvpolyPolyDef_182 : Monotone fun δ => F (δ + R + M) := fun _ _ l => matrixLinearDef_1292.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := core_arithmetic_eq_lem_21204 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 finrankDef_12 matrix_linear_le_lem_1054 m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) mvpolyPolyDef_182 (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (deriv_norm_integral_le_lem_2 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs mvpoly_poly_le_of_submodule_lem q0 witt_subspace_eq_lem_336 matrixLinearDef_486 (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs mvpoly_poly_le_of_submodule_lem q0 witt_subspace_eq_lem_336 matrixLinearDef_486 (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := h_step_hyp_29640 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, PureShimuraBounds.B.polynomial_rings_iff_lem_218 p.2.1 w, p.2.2⟩⟩
  exact core_arithmetic_lt_lem_330 (primeDef_258 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (abelianHeightsDef_526.trans r1)) (ExpStruct28 s1.1 r1) core_arithmetic_le_lem_4728 (IsArtinGaloisLtPred2 h₂ (by omega))
    (fun _ _ l => mvpolyPolyDef_182 (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (mvpolyPolyDef_182 l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => abelian_heights_le_lem_14 matrixLinearDef_1292 hF hR.symm s1.2.1 cs.1 hM (ArtinGaloisNs298.PolynomialRingsNs58.mvpoly_poly_card_exists_lem_20 _ _ _)
end MixedShimuraBounds.MatrixLinearNs2794
