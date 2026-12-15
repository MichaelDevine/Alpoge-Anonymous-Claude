import Proofs.PolynomialRings.WArtinGaloisNs1484
import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.GMatrixLinearEqPart4
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.M.MatrixLinearNs350
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimuraBounds.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β]
theorem matrix_linear_eq_lem_7370 {a : α} {b : β} (h : ArtinGaloisNs2632 ℂ R a b) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem coreArithmeticDef_224 {f g : α → ℂ} (h : MatrixLinearNs2040 ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : MatrixLinearNs2040 ℂ R fun p : α × ℂ => p.2) (a : α) :
    ArtinGaloisNs2632 ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact polynomial_rings_eq_lem_2100 h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact polynomial_rings_eq_lem_2100 h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem matrix_linear_prop_of_card_lem (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    ArtinGaloisNs2632 ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, ArtinGaloisNs2632 ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) N 0 := ⟨l⟩
  exact ⟨coreArithmeticDef_224 (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 30) (polynomial_rings_le_lem_248 b 30)) (P.mono (mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 30) (polynomial_rings_le_lem_248 b 30)) x,
    fun v => coreArithmeticDef_224 (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 30) (polynomial_rings_le_lem_248 b 30))
      (P.mono (mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 30) (polynomial_rings_le_lem_248 b 30)) (x, v)⟩
theorem prodDef_104 (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S) :
    IsArtinGaloisEqPred1512 (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) N 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) h).comp
  exact polynomial_rings_prop_of_abs_lem_6 b
theorem tensorLiouvilleDef_6 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (no : IsPolynomialRingsExistsPred142 F) (de : IsAnalyticDerivExistsPred F) (un : IsCardExistsPred6 F) (IsMvpolyPolyCoeffNeZeroPred : IsMatrixLinearEqPred1538 F) {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (h : MatrixLinearNs14 m R) :
    ∃ c : AlgebraicNumbers, c ≠ 0 ∧ ∀ I, IsMultiplicativeSpectrumPoint m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.complex_analytic_eq_lem_4 h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := ArtinGaloisNs2270.ad (j := 0) b h2 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (a := 1) b (by decide))
  have n := (ArtinGaloisNs2270.ad b (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsIdealAbsExistsPred h3) n') (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (a := 1) b (by decide))).trans g.polynomial_rings_le_lem_1280
  replace n' := (ArtinGaloisNs2270.tensorPower b (ArtinGaloisNs2270.IsIdealAbsExistsPred h1) n').trans g.polynomial_rings_le_lem_1280
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m.matrix_linear_mem_lem_1776 (I a.succ), m.matrix_linear_mem_lem_1776 (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := matrix_linear_prop_of_card_lem (N := T.k * (T.n + 1)) (le_trans b c.2.1 : ContainsSpecialLinear (F R)) (h1.trans c.2.1) (by omega) (polynomial_rings_eq_lem_4492 m ξ)
  have a := g.polynomial_rings_le_lem_1280 (R := F R) (j := 1)
  have r : ∀ I a, ArtinGaloisNs2632 ℂ (F (F R)) (polynomial_rings_eq_lem_4492 m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact matrix_linear_eq_lem_7370 (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.matrixLinearDef_602 I, SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 I, fun I' => ?_⟩) fun x => (m.core_arithmetic_eq_lem_19028 x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact IsMvpolyPolyCoeffNeZeroPred _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (matrix_linear_eq_lem_7370 ((q _ _).2 _) (by omega))
theorem card_eq_of_matrix_lem_14 {D : PolynomialRingsNs280} {M k r : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (h : MatrixLinearNs826.ComplexAnalyticNs18 M k θ) : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, linear_recurrence_eq_lem_476, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨linear_recurrence_eq_lem_476, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (PolynomialRingsNs2190.matrix_linear_eq_of_mvpoly_poly_lem_112 p _ _)
theorem submodule_matrix_le_lem (D : PolynomialRingsNs280) : MatrixLinearNs898 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.submoduleDef_14 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [submoduleMatrixMatrixDef_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end PureShimuraBounds.M.MatrixLinearNs350
namespace PureShimura.MatrixLinearNs14.G
open Matrix Complex MvPolynomial PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.ArtinGaloisNs1350
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
open PureShimuraBounds (ArtinGaloisNs818 ExplicitInequalities IsCombinatoricsGraphLePred60)
open PureShimuraBounds.M (ArtinGaloisNs846 IsMultiplicativeSpectrumPoint polynomial_rings_eq_lem_4492 combinatorics_graph_le_of_abs_lem_20)
open W (ArtinGaloisNs1484)
variable {D D' : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {Y : PolynomialRingsNs2228} {sum_le_lem_556 : IsAnalyticNormEventuallyPred} {T : CombinatoricsGraphNs618} (K : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).PolynomialRingsNs1332 T) {F : ℕ → ℕ}
theorem matrix_linear_prop_lem_174 (g : PureShimuraBounds.PolynomialRingsNs712 F) (sc : ∀ R (m : T.MatrixLinearNs1644), PureShimuraBounds.M.MatrixLinearNs14 m R → ∃ c : ArtinGaloisNs1350.AlgebraicNumbers, c ≠ 0 ∧ ∀ I, IsMultiplicativeSpectrumPoint m (F^[5] R) (c • m.J I))
    (linear_recurrence_eq_lem_500 : W.IsAbelianHeightsEqPred502 K.pt K.g) (J₁ n) {α β j} (h : MatrixLinearNs2386 D D' α β) (J : matrixLinearDef_1426 α j) (C : D'.LinearRecurrenceNs6) {M w e R : ℕ} (s1 : ArtinGaloisNs818 D R) (s2 : ArtinGaloisNs818 D' R)
    (lv : PureShimuraBounds.ConvexMeasureSitesNs M R) (nm : PureShimuraBounds.MatrixLinearNs1586 C M (F R)) (supp_coeff_eq_lem_16 : PureShimuraBounds.IsArtinGaloisEqPred1512 (F R) (PureShimuraBounds.IsPolynomialRingsExistsPred280 D'.X (C.θ M) fun y => C.θ M (submoduleMatrixMatrixDef_2 (1 : CoreArithmeticNs1920 D'.n ℚ) *ᵥ y + 0)))
    (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, ArtinGaloisNs846 (IsCombinatoricsGraphLePred60 F R) (coreArithmeticDef_730 K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((coreArithmeticDef_730 K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (mvpoly_poly_eq_lem_4 α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C p d wt
  have convexMeasureDef_642 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have log_sum_prod_exists_lem := fun m ε s' (f : ArtinGaloisNs1484 K.pt K.g (h.ConvexMeasureSitesNs M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', ArtinGaloisNs1484 K.pt K.g (h.ConvexMeasureSitesNs M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (mvpoly_poly_eq_lem_4 α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.matrix_linear_mem_lem_1776 i _ _).trans ((congrArg _ (log_sum_prod_exists_lem m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.complex_analytic_eq_lem_4 s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have matrix_linear_le_lem_238 := (PureShimuraBounds.ArtinGaloisNs2270.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.polynomial_rings_le_lem_1280
  have matrix_linear_le_lem_1950 : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', ArtinGaloisNs1484 K.pt K.g (h.ConvexMeasureSitesNs M) θ (C.𝒯 M) (e := e) m ε s' → PureShimuraBounds.M.MatrixLinearNs14 m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have polynomial_rings_not_lem_24 := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (convexMeasureDef_642 y)) f.ev.1
    rw [Fintype.card_fin] at polynomial_rings_not_lem_24
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (PureShimuraBounds.IsArtinGaloisEqPred1512 _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 (PureShimuraBounds.M.MatrixLinearNs350.prodDef_104 (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 supp_coeff_eq_lem_16 (by omega))) g.polynomial_rings_le_lem_1280)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, abelianHeightsDef_526, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) abelianHeightsDef_526)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.matrix_eq_lem_870, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, abelian_heights_eq_lem_2914, E, e2, val_fld_5106⟩ := linear_recurrence_eq_lem_500 _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have core_arithmetic_le_lem_310 : F^[5] (F (F (F (F R)))) ≤ IsCombinatoricsGraphLePred60 F R := g.IsMatrixLinearLePred76 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * (coreArithmeticDef_730 K J₁ n).mat g = matrixMatrixDef_106 γ.1 * α → g ∈ A) →
        ∀ x x' v, C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α ((coreArithmeticDef_730 K J₁ n).pr x)) (mvpoly_poly_eq_lem_4 α ((coreArithmeticDef_730 K J₁ n).pr x')) v → MatrixLinearNs774 (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.CombinatoricsGraphNs820 σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, linear_recurrence_eq_lem_228⟩ := val_fld_5106 σ _ _ a' (core_arithmetic_eq_lem_2488 c Y sum_le_lem_556 h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := polynomial_rings_eq_lem_5364 ((C.ex M σ p d a).2 _ _ v t (MatrixLinearNs806.core_arithmetic_dvd_lem_168 t' r)).2.2 ((map_ne_zero σ).2 (convexMeasureDef_642 y)) (convexMeasureDef_642 y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := linear_recurrence_eq_lem_228 N A t (fun γ m => (h.convex_measure_mem_lem_12.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ArtinGaloisNs2080.P.deriv_val_exists_of_mvpoly_poly_lem ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨PureShimuraBounds.M.matrix_linear_le_lem_2262 s1, PureShimuraBounds.M.matrix_linear_le_lem_2262 s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (abelian_heights_eq_lem_2914 I).up core_arithmetic_le_lem_310⟩, h.core_arithmetic_eq_lem_134⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.core_arithmetic_eq_of_matrix_lem_476 _)).trans h.convex_measure_mem_lem_12, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.polynomial_rings_prop_of_mvpoly_poly_lem_412⟩, ζ, (matrix_linear_mem_lem_1776.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (ArtinGaloisNs2080.P.polynomial_rings_exists_lem_56 (matrix_linear_ne_zero_lem_38 _ (.inl rfl)) a) fun b t => ArtinGaloisNs2080.P.polynomial_rings_exists_lem_56 (matrix_linear_ne_zero_lem_38 _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (combinatorics_graph_le_of_abs_lem_20 nm.ζ)) fun b t => a _ (combinatorics_graph_le_of_abs_lem_20 (PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (algebraMap ArtinGaloisNs1350.AlgebraicNumbers ℂ) (e2 b t)) core_arithmetic_le_lem_310)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (matrix_linear_eq_lem_996 q)).trans (log_sum_prod_exists_lem m ε s' f ⟨y, q⟩ i)⟩
theorem matrix_linear_prop_lem_1816 (Y : PolynomialRingsNs2228) (sum_le_lem_556 : IsAnalyticNormEventuallyPred) (matrix_linear_eq_zero_of_norm_lem_2 : PolynomialRingsStruct412) {S : WittSubspaceNs1120} (g : PureShimuraBounds.PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (no : PureShimuraBounds.M.IsPolynomialRingsExistsPred142 F) (de : PureShimuraBounds.M.IsAnalyticDerivExistsPred F)
    (un : PureShimuraBounds.M.IsCardExistsPred6 F) (IsMvpolyPolyCoeffNeZeroPred : PureShimuraBounds.M.IsMatrixLinearEqPred1538 F) : PureShimuraBounds.M.IsMatrixExistsPred248 (IsCombinatoricsGraphLePred60 F) S ∧ PureShimuraBounds.M.CombinatoricsGraphNs484 (IsCombinatoricsGraphLePred60 F) S := by
  have sc := fun (T : CombinatoricsGraphNs618) R (m : T.MatrixLinearNs1644) => PureShimuraBounds.M.MatrixLinearNs350.tensorLiouvilleDef_6 (R := R) g no de un IsMvpolyPolyCoeffNeZeroPred m
  have supp_coeff_eq_lem_16 := fun D M R (s : ArtinGaloisNs818 D R) (l : PureShimuraBounds.ConvexMeasureSitesNs M R) => nm.matrixLinearDef_1292 D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ PureShimuraBounds.M.matrix_det_le_of_abs_lem s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ PureShimuraBounds.M.matrix_det_le_of_abs_lem s.1 zero_le_one])
    (fun _ => show PureShimuraBounds.PolynomialRingsNs410 R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ PureShimuraBounds.M.matrix_det_le_of_abs_lem s.1 zero_le_one) (PureShimuraBounds.M.MatrixLinearNs350.submodule_matrix_le_lem D)
  have norm_abs_exists_lem_4 : ∀ {D D' : PolynomialRingsNs280} {α β}, MatrixLinearNs2386 D D' α β → ∃ j, matrixLinearDef_1426 α j ∧ (D = D' → α ≍ (1 : CoreArithmeticNs1920 D.n ℚ) → j = 1) := fun h =>
    h.core_arithmetic_eq_lem_134.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := matrix_linear_eq_zero_of_norm_lem_2 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : PolynomialRingsNs280, matrixLinearDef_1426 (D := D) (D' := D) 1 1 := fun D => (norm_abs_exists_lem_4 core_arithmetic_exists_lem_64).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : PolynomialRingsNs280} {α β j}, MatrixLinearNs2386 D D' α β → matrixLinearDef_1426 α j → ∀ (C : D'.LinearRecurrenceNs6) {M w}, 0 < M → 3 ∣ M → AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w → ∀ e,
      ∃ (c : ComplexAnalyticNs30 D) (T : CombinatoricsGraphNs618), c.N = matrixLinearDef_510 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).PolynomialRingsNs1332 T, W.IsAbelianHeightsEqPred502 K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_linear_le_lem_368 D) (Y.matrix_linear_le_lem_368 D')
    obtain ⟨_, θ, -, -, m⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C p d wt
    obtain ⟨T, k⟩ := W.polynomial_rings_eq_lem_2694 (matrix_linear_eq_lem_14106 c Y sum_le_lem_556) _ ⟨⟨_, w, _, e, θ, m.toComplexAnalyticNs18, rfl⟩, mvpoly_poly_exists_lem_2 c Y sum_le_lem_556 h J C⟩
    have := (Y.complex_analytic_eq_lem_634 D D' α ⊤ _ h.prime_spectrum_ideal_norm_ideal_le_lem_2 CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.matrix_linear_prop_lem_2132).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.finrankDef_12 ⊤ D.y₀ = matrixLinearDef_510 D.L D.y₀ by rw [PolynomialRingsNs280.finrankDef_12, show matrixLinearDef_666 (⊤ : MatrixLinearNs1520 D.n) = ⊤ from top_unique fun _ _ => L.matrix_linear_mem_lem_2534, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ mvpoly_poly_coeff_le_lem_62)).1.trans this), k⟩
  refine ⟨fun D R l D' α M convexMeasureDef_642 lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, MatrixLinearNs2386 D (D' i) (α i) β)
    choose j J _ using fun i => norm_abs_exists_lem_4 (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => PureShimuraBounds.M.MatrixLinearNs350.card_eq_of_matrix_lem_14 (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, linear_recurrence_eq_lem_500⟩ := key (v ⟨0, convexMeasureDef_642⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, convexMeasureDef_642⟩)
    have ch := g.complex_analytic_eq_lem_4 s.1
    exact ⟨T, coreArithmeticDef_730 K (J₁ D) n, fun i => (matrix_linear_prop_lem_174 K g (sc T) linear_recurrence_eq_lem_500 _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (supp_coeff_eq_lem_16 _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := PureShimuraBounds.M.MatrixLinearNs350.card_eq_of_matrix_lem_14 wt
  obtain ⟨c, T, n, k, K, linear_recurrence_eq_lem_500⟩ := key core_arithmetic_exists_lem_64 (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := matrix_linear_prop_lem_174 K g (sc T) linear_recurrence_eq_lem_500 (J₁ D) n core_arithmetic_exists_lem_64 (J₁ D) _ s s l (nm.nm D M R s l) (supp_coeff_eq_lem_16 D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.polynomial_rings_eq_lem _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [matrix_linear_ne_zero_lem_240, mul_comm])).trans (mul_right_comm t _ t'))⟩
end PureShimura.MatrixLinearNs14.G
