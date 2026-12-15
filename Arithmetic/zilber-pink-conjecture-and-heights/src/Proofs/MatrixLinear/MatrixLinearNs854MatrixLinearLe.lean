import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.PolynomialRings.CombinatoricsGraphNs1064CoreArithmeticEq
import Proofs.AbelianHeights.PolynomialRingsNs1360MatrixLinear1552

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.MatrixLinearNs854
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial PureShimuraBounds.K Set CombinatoricsGraphNs1064
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 IsCombinatoricsGraphLePred60 IsArtinGaloisEqPred1512 IsPolynomialRingsExistsPred280)
open CoreArithmeticNs1418 (Le E)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open PureShimuraBounds.K.P (matrix_linear_eq_lem_5486)

theorem IsMatrixLinearLePred76 {P : Type} {X V W Z : Set P} {𝓕 : Set (P → ℂ)} {PolynomialRingsNs272 : Set P → Prop} (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (n : MatrixLinearNs2372.F.ArtinGaloisStruct628 X 𝓕)
    (o : MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W) (l : IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} Z) : Maximal (fun Y => MatrixLinearNs2372.F.Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ Z) W := by
  obtain ⟨-, -, -, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans inter_subset_left)
  have p := (convexMeasureDef_106 W o.1).2 Y a ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, PolynomialRingsNs272 S ∧ Y ⊆ S ∧ MatrixLinearNs2372.F.dim X 𝓕 S = m}) ⟨Z, l.1.1, b.trans inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ MatrixLinearNs2372.F.dim X 𝓕 S = m}) ⟨_, Z, l.1.1, l.1.2, rfl⟩
  have := polynomial_rings_not_lem_24 _ _ (l.2 ⟨r1, r2⟩)
  unfold MatrixLinearNs2372.F.defect at *
  omega
theorem matrix_linear_prop_lem_964 {P κ : Type} [Fintype κ] {X V Z : Set P} {Θ : P → κ → ℂ} {R : ℕ} (v : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) V) (z : Z ⊆ X) (a : MatrixLinearNs1998 Θ R V)
    (b : MatrixLinearNs1998 Θ R Z) : MatrixLinearNs1998 Θ R (V ∩ Z) := by
  obtain ⟨T, t, rfl⟩ := v
  intro _ x _ x' u ⟨p, m, o⟩
  obtain ⟨q, witt_subspace_eq_lem_336, s, -, core_arithmetic_exists_lem_182⟩ := a _ _ _ _ u ⟨p, m.1, o⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, s', s1, y2⟩ := b _ _ _ _ u ⟨p, m.2, o⟩
  refine ⟨y, ⟨⟨z core_arithmetic_le_lem_1694, fun f i => ?_⟩, core_arithmetic_le_lem_1694⟩, s', s1, y2⟩
  obtain ⟨k, Q, h, -, rfl⟩ := t i
  have e : eval x' Q = 0 := by rw [core_arithmetic_exists_lem_182, AbelianHeightsNs16.polynomial_rings_eq_of_mvpoly_poly_lem_856 h]; exact mul_eq_zero_of_right _ (witt_subspace_eq_lem_336.2 _ i)
  rw [y2, AbelianHeightsNs16.polynomial_rings_eq_of_mvpoly_poly_lem_856 h] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ s1)
theorem core_arithmetic_le_lem_602 {g r a b : ℕ} {B : CoreArithmeticNs3622 g} {l : B.L r} (h : CoreArithmeticNs3622.MatrixLinearNs466 l a) (u : a ≤ b) : CoreArithmeticNs3622.MatrixLinearNs466 l b :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ v =>
    ⟨fun i j => (v.1 i j).trans (Int.ofNat_le.2 u), v.2⟩⟩)⟩, h.2.imp fun _ k => ⟨k.1.trans u, k.2⟩⟩
theorem polynomial_rings_eq_lem_3906 {P κ : Type} [Fintype κ] {V : Set P} {Θ : P → κ → ℂ} {R R' : ℕ} (h : MatrixLinearNs1998 Θ R V) (l : R ≤ R') : MatrixLinearNs1998 Θ R' V := matrix_linear_eq_lem_5486 h l
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
variable (a : CoreArithmeticStruct268) (matrixMatrixDef_114 : IsPolynomialRingsEqPred1502) (polyIdealPrimeDef : CardStruct106) (norm_le_lem_130 : IsNormAbsNeZeroPred) (polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2)
include a matrixMatrixDef_114 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528
theorem matrix_linear_prop_of_matrix_lem {P κ κ' : Type} [Fintype κ] [Fintype κ'] {X V : Set P} {Θ : P → κ → ℂ} {θ : P → κ' → ℂ} (ε : κ' ≃ κ) (complexAnalyticDef_42 : ∀ z k, θ z k = Θ z (ε k))
    (matrix_det_deriv_eq_lem_18 : polynomial_rings_iff_lem_218 θ = polynomial_rings_iff_lem_218 Θ) {𝒯} (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 X Θ 𝒯) {PolynomialRingsNs272 : Set P → Prop} {CoreArithmeticNs2664 : Set P → ℕ → Prop} (sub : ∀ Z, PolynomialRingsNs272 Z → MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Z) {F : ℕ → ℕ} {R : ℕ}
    (γ : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (n : Fintype.card κ' ≤ F^[2] R) (zp : ∀ Q, F^[1] R ≤ Q → ArtinGaloisNs298.IsMvpolyPolyNcardExistsPred X θ PolynomialRingsNs272 CoreArithmeticNs2664 Q (F Q))
    (hs : ∀ Z ω, ω ≤ F^[8] R → CoreArithmeticNs2664 Z ω → MatrixLinearNs1998 Θ (F^[9] R) Z) (cl : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 Θ) V) (v : MatrixLinearNs1998 Θ R V) :
    {W | MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272 V W}.Finite ∧ {W | MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272 V W}.ncard ≤ IsCombinatoricsGraphLePred60 F R ∧
      ∀ W, MatrixLinearNs2372.F.Optimal X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272 V W → MatrixLinearNs1998 Θ (IsCombinatoricsGraphLePred60 F R) W := by
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => core_arithmetic_le_lem_5572 γ h R
  have n' := (Fintype.card_congr ε).ge.trans n
  have gp : IsArtinGaloisEqPred1512 (F^[3] R) (IsPolynomialRingsExistsPred280 V θ θ) := matrix_linear_eq_lem_5486 (CombinatoricsGraphNs1064.self matrixMatrixDef_114 (abs_lt_lem_418 γ b 2) n n' ε.symm
    (fun p i => by rw [complexAnalyticDef_42, ε.apply_symm_apply]) (polynomial_rings_eq_lem_3906 v (up (m := 0) (by omega)))) (polynomialRingsDef_692 γ 1 le_rfl)
  obtain ⟨𝒢, c, g1, g2, artin_galois_eq_lem_1364⟩ := mvpoly_poly_exists_lem_276 matrixMatrixDef_114 (abs_lt_lem_418 γ b 3) (n.trans (up (by omega))) (n.trans (up (by omega))) polyIdealPrimeDef gp norm_le_lem_130 polynomialRingsDef_528 (T := ∅) (fun _ => False.elim)
    (show MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) V by rwa [matrix_det_deriv_eq_lem_18]) (fun w m => ⟨w, ⟨m, fun _ => False.elim⟩, 1, one_ne_zero, (one_smul _ _).symm⟩)
    fun p m => ⟨p, m.1, rfl⟩
  have h_step_hyp_17058 : A 20 (F^[3] R) ≤ F^[6] R := polynomialRingsDef_692 γ 3 le_rfl
  obtain ⟨ω, abelianHeightsDef_260, w⟩ := zp _ ((up (n := 3) (by omega)).trans (PureShimuraBounds.PolynomialRingsNs274.matrix_linear_le_lem_576 20 _)) 1
    (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 ((abs_lt_lem_418 γ b 3).trans (PureShimuraBounds.PolynomialRingsNs274.matrix_linear_le_lem_576 20 _))) 𝒢 g1 c _ _ g2
  have h_log_le_hyp_876 : ∀ {j}, Le j (F^[7] R) (A 19 (F^[3] R)) := Le.coreArithmeticDef_56 (polynomialRingsDef_692 γ 4 le_rfl)
  replace abelianHeightsDef_260 : ω ≤ F^[8] R := le_trans (by exact_mod_cast abelianHeightsDef_260) (matrix_linear_le_lem_32 γ b 7 (((h_log_le_hyp_876.add h_log_le_hyp_876).add (Le.abelian_heights_le_lem_14 (a := 2))).pow (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_6324 γ h_step_hyp_17058))))
  rw [← artin_galois_eq_lem_1364, matrix_det_deriv_eq_lem_18] at w
  refine ⟨w.1, w.2.1.trans (abelianHeightsDef_260.trans (up (n := 99) (by omega))), fun W o => ?_⟩
  obtain ⟨-, Z, z, d⟩ := w.2.2 W o
  have no := (a.G.f.val_fld_4112 _ _ _ _ 𝒯 mvpolyPolyDef_182).1
  have submoduleDef_248 := sub Z z.1.1
  rw [matrix_det_deriv_eq_lem_18] at submoduleDef_248
  have k : MatrixLinearNs1998 Θ (A 9 (F^[9] R)) W := H.PolynomialRingsNs1360.val_mem_lem a.G.f.val_fld_2810 a.G.f.val_fld_4112 polyIdealPrimeDef _ _ _ _ 𝒯 _ _ _ mvpolyPolyDef_182 (abs_lt_lem_418 γ b 9) (n'.trans (up (by omega)))
    ((a.G.f.val_fld_2810 _ _ _ no).1 _ _ cl submoduleDef_248) (IsMatrixLinearLePred76 a.G.f.val_fld_2810 no o z)
    (matrix_linear_prop_lem_964 cl (fun _ m => submoduleDef_248.elim fun _ u => (u.2.le m).1) (polynomial_rings_eq_lem_3906 v (up (m := 0) (by omega))) (hs Z ω abelianHeightsDef_260 d))
  exact polynomial_rings_eq_lem_3906 k ((polynomialRingsDef_692 γ 1 le_rfl).trans (up (n := 99) (by omega)))
theorem deriv_sum_eq_of_mvpoly_poly_lem : IsMatrixLinearEqPred1836 := by
  intro lm F S x ⟨fa, ht, zp⟩ g r M R B lv scheme_eq_lem_284 s Θ
  have γ := x.matrixLinearDef_1292.toPolynomialRingsNs712
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => core_arithmetic_le_lem_5572 γ h R
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := polynomial_rings_exists_lem_154 a lm fa lv r B
  obtain ⟨t, n, -⟩ := k R _ b scheme_eq_lem_284.2 ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1) (core_arithmetic_le_lem_354 (m := 0) γ b le_rfl) (matrix_linear_le_lem_362 s (up (m := 0) (by omega)))
  have hs : ∀ m (l : B.L r) y, ConvexMeasureNs1540 l y → CoreArithmeticNs3622.MatrixLinearNs466 l (F^[m + 1] R) → MatrixLinearNs1998 Θ (F^[m + 1 + 1] R) (abelian_heights_le_lem_94 M (submoduleAbsDef l y)) := fun m l y c d =>
    polynomial_rings_eq_lem_3906 (Θ := Θ) (ht g M ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by omega) _)).trans lv.2⟩ _ f _ (matrix_linear_lt_lem_134 t (up (by omega))) l y c d)
      (core_arithmetic_le_lem_6324 γ le_rfl)
  have complexAnalyticDef_42 : ∀ z k, f.coreArithmeticDef_62.θ z k = Θ z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)
  obtain ⟨𝒯, mvpolyPolyDef_182⟩ := h.mod
  refine ⟨fun l y c d => polynomial_rings_eq_lem_3906 (hs 0 l y c (core_arithmetic_le_lem_602 d (up (m := 0) (by omega)))) (up (n := 99) (by omega)), fun V cl v => ?_⟩
  refine matrix_linear_prop_of_matrix_lem a matrixMatrixDef_114 polyIdealPrimeDef norm_le_lem_130 polynomialRingsDef_528 (θ := f.coreArithmeticDef_62.θ) (CoreArithmeticNs2664 := CoreArithmeticNs2664 M) (ε.prodCongr (.refl _)) complexAnalyticDef_42 (OptimalSubvarieties.MatrixLinearNs192.polynomial_rings_eq_lem_952 (ε.prodCongr (.refl _)) complexAnalyticDef_42 _) mvpolyPolyDef_182
    (fun Z z => (f.spec.sub Z z).1.1) γ b (n.trans (core_arithmetic_le_lem_6324 γ le_rfl)) (fun Q l => zp g M lv _ f Q (matrix_linear_lt_lem_134 t l)) ?_ cl v
  rintro _ ω u ⟨l, y, c, d, rfl⟩
  exact hs 7 l y c (core_arithmetic_le_lem_602 d u)
end MixedShimuraBounds.Q.MatrixLinearNs854
