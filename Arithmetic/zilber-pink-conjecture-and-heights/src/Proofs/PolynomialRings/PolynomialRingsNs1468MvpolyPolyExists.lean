import Proofs.PolynomialRings.PolynomialRingsNs1468TensorPower
import Proofs.PolynomialRings.PolynomialRingsNs1468MatrixLinearEq
import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinearEq
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs1468
open MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs192 MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (E SchemesCurvesNs450 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 PolynomialRingsNs232)
open OptimalSubvarieties.PolynomialRingsNs58 (computable_eq_lem_108)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
attribute [local irreducible] CoreArithmeticNs1418.E PureShimuraBounds.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem mvpoly_poly_exists_of_card_lem_6 (G : OptimalSubvarieties.PolynomialRingsStruct232) (fx : SchemesCurvesNs450) (tac_step_4 : CoreArithmeticNs2920) (p1 : CurveReduction.PolynomialRingsNs244) (mvpolyPolyDef_182 : F.ArtinGaloisNs80 Y θ 𝒯) (hV : F.Subvariety Y (polynomial_rings_iff_lem_218 θ) V) {R v e w : ℕ}
    (ev : F.dim Y (polynomial_rings_iff_lem_218 θ) V = v) (hd : ArtinGaloisNs3186 θ v e V) (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (matrix_linear_eq_lem_12938 : 1 + (v + 1) * e ≤ R) (combinatoricsGraphDef_634 : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ MatrixLinearNs2108 (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ mvpolyPolyIdealDef_20 j V, aeval (tensorPower θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_of_mvpoly_poly_lem G mvpolyPolyDef_182 hV hd
  obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := artin_galois_le_lem_3398 mvpolyPolyDef_182 j
  choose f f1 f2 linear_recurrence_eq_lem_228 using polynomial_rings_eq_lem_4406
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.linear_recurrence_le_lem θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), ArtinGaloisNs40 e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).core_arithmetic_prop_lem_12 (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := mvpoly_poly_eq_lem_1986 _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, witt_subspace_eq_lem_336, ⟨T, t1, fun z => matrix_linear_le_lem_2088 ((core_arithmetic_exists_lem_182 _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((core_arithmetic_exists_lem_182 _).2 u)⟩
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using nd
  obtain ⟨s, -, hs⟩ := mvpoly_poly_card_le_lem_40 (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen prop_fld_1252 fx (polynomial_rings_eq_lem_4068 mvpolyPolyDef_182 fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ mvpolyPolyIdealDef_20 j Y | True → eval (tensorPower θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [abs_eq_zero_lem_316 mvpolyPolyDef_182 fun l => complex_analytic_exists_of_deriv_inj_lem θ (witt_subspace_eq_lem_336 _) _, complex_analytic_exists_of_deriv_inj_lem _ (h.map _).rename_isHomogeneous _])
  have sumDef_106 := fun i => computable_eq_lem_108 hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := core_arithmetic_exists_lem_182 c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨sumDef_106 l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (matrix_linear_ne_zero_lem_334 c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := matrix_linear_eq_of_matrix_lem_4 tac_step_4 G.f.val_fld_3554 p1 h_le_hyp_9428 f1 (fun c => y c none) I hw c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 (y := fun i => F.linear_recurrence_le_lem θ c₀ (p i))
    (fun i c => ⟨linear_recurrence_eq_lem_228 c _ (m i trivial) (n0 i), (matrix_linear_ne_zero_lem_334 c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (tensorPower θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (tensorPower θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (sum_prod_le_of_norm_lem _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => sumDef_106 i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem matrix_linear_prop_of_matrix_lem (fx : SchemesCurvesNs450) (mvpolyPolyDef_182 : F.ArtinGaloisNs80 Y θ 𝒯) {PolynomialRingsNs272 CoreArithmeticNs3754 : Set P → Prop} (s1 : F.IsAbsExistsPred300 Y (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272) (s2 : F.IsAbsExistsPred300 Y (polynomial_rings_iff_lem_218 θ) CoreArithmeticNs3754)
    {s μ ω ω' : ℕ} {h_step_hyp_12926 h_exists_hyp_290} (h : PolynomialRingsNs922 Y θ PolynomialRingsNs272 CoreArithmeticNs3754 j s h_step_hyp_12926 h_exists_hyp_290) (hV : F.Subvariety Y (polynomial_rings_iff_lem_218 θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (matrix_det_deriv_eq_lem_18 : MixedShimuraBounds.IsNcardAbsLePred30 (mvpolyPolyIdealDef_20 j Y) (tensorPower θ) h_step_hyp_12926 ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (h_eq_hyp_8082 : mvpolyPolyIdealDef_20 j V ⊆ Z)
    (derivDef_74 : ∀ W ⊆ Z, F.Subvariety (mvpolyPolyIdealDef_20 j Y) (polynomial_rings_iff_lem_218 (tensorPower θ)) W → F.dim (mvpolyPolyIdealDef_20 j Y) (polynomial_rings_iff_lem_218 (tensorPower θ)) W ≤ μ + j * F.dim Y (polynomial_rings_iff_lem_218 θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.Subvariety Y (polynomial_rings_iff_lem_218 θ) W → W ⊆ V → F.defect Y (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W < F.defect Y (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := matrix_det_deriv_eq_lem_18
  obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := artin_galois_le_lem_3398 mvpolyPolyDef_182 j
  have no := (fx.val_fld_4112 _ _ _ _ _ prop_fld_1252).1
  have mvpolyPolySumDef_62 := (fx.val_fld_2810 _ _ _ (fx.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1).2.2.2.1
  have mn' := (fx.val_fld_2810 _ _ _ no).2.2.2.1
  have mvpolyPolySuppDef_90 : ∀ W, F.Subvariety (mvpolyPolyIdealDef_20 j Y) (polynomial_rings_iff_lem_218 (tensorPower θ)) W → ∃ p ∈ W, h_step_hyp_12926 (h_exists_hyp_290 p) ∧ W ⊆ h_exists_hyp_290 p := fun W u =>
    let ⟨p, a, b⟩ := gen prop_fld_1252 fx u h.card_le_of_mvpoly_poly_lem_20.1 fun S m => (h.sub S m).1
    have c := (h.card_le_of_mvpoly_poly_lem_20.2 p (computable_eq_lem_108 u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have polynomial_rings_eq_lem_934 := polynomial_rings_eq_lem_4068 (j := j) mvpolyPolyDef_182 fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := mvpolyPolySuppDef_90 _ polynomial_rings_eq_lem_934
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ matrix_linear_le_lem_2040.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (tensorPower θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (tensorPower θ q) Q = 0 := fun W m => by
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := Finset.mem_filter.1 m
    have abelian_heights_eq_lem_2914 := matrix_linear_le_lem_2040.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := ArtinGaloisNs298.A.card_prop_lem_8 fx prop_fld_1252 abelian_heights_eq_lem_2914.1 c0 (ArtinGaloisNs298.A.ArtinGaloisNs3186.mono (core_arithmetic_le_lem_1400 W abelian_heights_eq_lem_2914) l)
    by_contra hc
    exact log_sum_prod_exists_lem (c2.superset ⟨computable_eq_lem_108 polynomial_rings_eq_lem_934.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using ex
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_786 (IsHomogeneous.prod _ Θ k linear_recurrence_eq_lem_500) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 linear_recurrence_eq_lem_320)
    (S := {y | ∃ W, (F.Subvariety Y (polynomial_rings_iff_lem_218 θ) W ∧ W ⊆ V ∧ F.defect Y (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 W < F.defect Y (polynomial_rings_iff_lem_218 θ) PolynomialRingsNs272 V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have matrix_linear_eq_lem_7568 := polynomial_rings_eq_lem_4068 mvpolyPolyDef_182 fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := mvpolyPolySuppDef_90 _ matrix_linear_eq_lem_7568
    obtain ⟨W', complexAnalyticDef_38, abelianHeightsDef_260, complexAnalyticDef_128⟩ := matrix_linear_exists_lem_1428 fx.val_fld_2810 no h_step_hyp_12926 matrix_linear_eq_lem_7568 ((Set.pi_mono fun i _ => (hW i).2.1).trans h_eq_hyp_8082)
    have coreArithmeticDef_1512 : W' ∈ matrix_linear_le_lem_2040.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨matrix_linear_le_lem_2040.mem_toFinset.2 abelianHeightsDef_260, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have artinGaloisDef_1596 := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans artinGaloisDef_1596⟩
      have matrix_linear_le_lem_238 := (h.card_le_of_mvpoly_poly_lem_20.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.card_le_of_mvpoly_poly_lem_20.2 p (computable_eq_lem_108 matrix_linear_eq_lem_7568.1 h1)).2 ⟨matrix_linear_le_lem_238.1, polynomial_rings_mem_lem_232 (h.sub _ matrix_linear_le_lem_238.1).1 (computable_eq_lem_108 matrix_linear_eq_lem_7568.1 h1) matrix_linear_le_lem_238.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (polynomial_rings_iff_lem_218 θ) (S i) : ℤ) + F.dim Y (polynomial_rings_iff_lem_218 θ) U - F.dim Y (polynomial_rings_iff_lem_218 θ) T) ≤
          ∑ i, ((F.dim Y (polynomial_rings_iff_lem_218 θ) (W i) : ℤ) + (F.dim Y (polynomial_rings_iff_lem_218 θ) U - F.dim Y (polynomial_rings_iff_lem_218 θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (matrix_linear_le_lem_542 (Y := Y) (𝓕 := polynomial_rings_iff_lem_218 θ) (hS i).1.1 (hS i).1.2).2
        have := mvpolyPolySumDef_62 _ _ ((hS i).2 ⟨a, b⟩)
        have := (matrix_linear_le_lem_542 (Y := Y) (𝓕 := polynomial_rings_iff_lem_218 θ) hT.1.1 artinGaloisDef_1596).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (polynomial_rings_iff_lem_218 θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have matrix_linear_eq_lem_9940 := sum_le_lem_674 mvpolyPolyDef_182 fx _ W (fun i => (hW i).1) le_rfl
      have matrix_linear_eq_lem_662 := (matrix_linear_le_lem_542 (Y := mvpolyPolyIdealDef_20 j Y) (𝓕 := polynomial_rings_iff_lem_218 (tensorPower θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := mvpolyPolySuppDef_90 _ abelianHeightsDef_260.1
      obtain ⟨S', a', b', matrix_linear_eq_lem_8308⟩ := (matrix_linear_le_lem_542 (Y := mvpolyPolyIdealDef_20 j Y) (𝓕 := polynomial_rings_iff_lem_218 (tensorPower θ)) a b).2
      have core_arithmetic_eq_lem_18972 := lo.trans (mn' _ _ ((h.card_le_of_mvpoly_poly_lem_20.2 p₀ (computable_eq_lem_108 polynomial_rings_eq_lem_934.1 g1)).2 ⟨a', b' m⟩))
      have h_eq_hyp_5750 := derivDef_74 W' abelianHeightsDef_260.2.1 abelianHeightsDef_260.1
      have witt_subspace_eq_lem_2668 := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero coreArithmeticDef_1512 (linear_recurrence_eq_lem_844 W' coreArithmeticDef_1512 _ (complexAnalyticDef_38 fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ linear_recurrence_eq_lem_486).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182,
    fun W a b c y m => matrix_linear_ne_zero_lem_334 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ matrix_linear_le_lem_2040] at polynomial_rings_le_lem_1078

theorem matrix_linear_le_lem_2194 {k R : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear R) (l : k ≤ 999 := by norm_num) : E k R ≤ PureShimuraBounds.A 3 R :=
  have : 65536 ≤ R := b
  (core_arithmetic_le_lem_6708 (by omega) (by omega)).trans ((show ack 6 R = PureShimuraBounds.A 1 R by unfold PureShimuraBounds.A; rfl).le.trans (core_arithmetic_le_lem_4240 (by norm_num) R))

theorem polynomial_rings_exists_lem_382 (G : OptimalSubvarieties.PolynomialRingsStruct232) (fx : SchemesCurvesNs450) (tac_step_4 : CoreArithmeticNs2920) (p1 : CurveReduction.PolynomialRingsNs244) (p2 : CurveReduction.BinaryPolynomial) : PolynomialRingsNs954 := by
  intro P κ _ Y θ 𝒯 PolynomialRingsNs272 CoreArithmeticNs3754 b c mvpolyPolyDef_182 s1 s2 _ hb hn _ H d V hV hd
  have B : CoreArithmeticNs1418.ContainsSpecialLinear (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.coreArithmeticDef_56 (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (polynomial_rings_iff_lem_218 θ) V) := Le.coreArithmeticDef_56 (((matrix_linear_eq_of_mvpoly_poly_lem G mvpolyPolyDef_182 hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.coreArithmeticDef_56 le_self_add
  generalize ev : F.dim Y (polynomial_rings_iff_lem_218 θ) V = v at hd a2
  have polynomial_rings_le_lem_1128 : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.abelian_heights_le_lem_14).pow (a2.add Le.abelian_heights_le_lem_14)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have polynomial_rings_le_lem_1056 : Le 4 (d + b) μ := hμ ▸ a1.mul polynomial_rings_le_lem_1128
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have polynomial_rings_exists_lem_148 : Le 6 (d + b) j := hj ▸ (polynomial_rings_le_lem_1056.add (Le.coreArithmeticDef_56 le_add_self)).add Le.abelian_heights_le_lem_14
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add polynomial_rings_le_lem_1056.mono (polynomial_rings_exists_lem_148.mul a2)) Le.abelian_heights_le_lem_14
  have core_arithmetic_le_lem_6554 : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := matrix_linear_prop_of_surj_lem_4 B (by simpa using (a1.pow polynomial_rings_exists_lem_148).mono (k := 99))
  choose Φ linear_recurrence_eq_lem_96 f1 f2 linear_recurrence_eq_lem_228 using mvpoly_poly_exists_of_card_lem_6 (j := j) (w := μ + j * v) G fx tac_step_4 p1 mvpolyPolyDef_182 hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (matrix_linear_prop_of_surj_lem_4 B (Le.add a7.mono (Le.mul polynomial_rings_exists_lem_148.mono a1))) (matrix_linear_prop_of_surj_lem_4 B polynomial_rings_le_lem_1128.mono) (matrix_linear_prop_of_surj_lem_4 B (Le.add Le.abelian_heights_le_lem_14 (Le.mul (Le.add a2 Le.abelian_heights_le_lem_14) a3)))
    (matrix_linear_prop_of_surj_lem_4 B (Le.add Le.abelian_heights_le_lem_14 polynomial_rings_exists_lem_148.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from CoreArithmeticNs1418.abs_le_lem_1444 2 1 _] at f1
  obtain ⟨h_step_hyp_12926, h_exists_hyp_290, h, matrix_det_deriv_eq_lem_18⟩ := H (PureShimuraBounds.A 3 (d + b)) j ((matrix_linear_prop_of_surj_lem_4 B polynomial_rings_exists_lem_148.mono).trans (matrix_linear_le_lem_2194 B))
  obtain ⟨h_step_hyp_59978, prop_fld_1252⟩ := artin_galois_le_lem_3398 mvpolyPolyDef_182 j
  replace matrix_det_deriv_eq_lem_18 := matrix_det_deriv_eq_lem_18 (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (matrix_linear_le_lem_2194 B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ PureShimuraBounds.A 3 (d + b) := ((matrix_linear_eq_lem_192 (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (matrix_linear_prop_of_surj_lem_4 B a7.mono)))) (Le.pow Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)))).trans
        (matrix_linear_le_lem_2194 B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (PureShimuraBounds.A 3 (d + b)) = ω at matrix_det_deriv_eq_lem_18 ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have artin_galois_le_lem_2288 := core_arithmetic_le_lem_6554.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 (by omega)
  have key := matrix_linear_prop_of_matrix_lem (μ := μ) fx mvpolyPolyDef_182 s1 s2 h hV (by omega) matrix_det_deriv_eq_lem_18 (a0.trans le_self_add) (Nat.add_le_add_right artin_galois_le_lem_2288 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182⟩ := key (fun p m => ⟨computable_eq_lem_108 (polynomial_rings_eq_lem_4068 mvpolyPolyDef_182 fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact linear_recurrence_eq_lem_228 cc p m⟩) fun W u w => abs_le_lem_20 prop_fld_1252 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => linear_recurrence_eq_lem_96 cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (sum_prod_le_of_norm_lem _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((matrix_linear_eq_lem_192 (k := 1) B' (Le.mul (Le.coreArithmeticDef_56 a0) (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.mul (Le.pow Le.abelian_heights_le_lem_14
    (Le.mul (Le.add (Le.coreArithmeticDef_56 artin_galois_le_lem_2288) Le.abelian_heights_le_lem_14) (Le.add (Le.coreArithmeticDef_56 artin_galois_le_lem_2288) Le.abelian_heights_le_lem_14))) (Le.pow (Le.add (Le.coreArithmeticDef_56 artin_galois_le_lem_2288) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14))))).trans
    (matrix_linear_le_lem_2194 (k := 1 + 1) B' (by norm_num))), witt_subspace_eq_lem_336⟩, fun _ => trivial⟩, core_arithmetic_exists_lem_182⟩
end MixedShimuraBounds.PolynomialRingsNs1468
