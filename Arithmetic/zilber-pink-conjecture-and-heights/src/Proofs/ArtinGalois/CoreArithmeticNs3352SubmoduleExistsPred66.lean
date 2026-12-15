import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsNs1066
import Proofs.MatrixLinear.MCardStruct150
import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.MatrixLinear.PMono
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs1734CoeffExists34

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 IntermediateField PolynomialRingsNs274

def IsSubmoduleExistsPred66 (F : ℕ → ℕ) : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 R, Top.IsMvpolyPolyMvpolyExistsPred18 D → MatrixLinearNs1292.ArtinGaloisNs1806 R D D.y₀ 𝔱 → ∃ (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 D.n l) (P : CoreArithmeticNs1920 D.n ℂ),
  ConvexMeasurePermNs H.L (F R) ∧ MatrixLinearNs1292.CoreArithmeticNs3798 (F R) P ∧ MatrixLinearNs1452.Std H ∧ IsUnit P ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H x → P *ᵥ x ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ)))
namespace MatrixLinearNs2610
variable {R R' n : ℕ} {F : ℕ → ℕ} {D : PolynomialRingsNs280}
theorem core_arithmetic_le_lem_6308 {L : MatrixMatrixSumStruct n} (h : ConvexMeasurePermNs L R) (l : R ≤ R') : ConvexMeasurePermNs L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem artin_galois_eq_lem_10188 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' := ⟨h.1.trans l, core_arithmetic_le_lem_6308 h.2.1 l, fun j => polynomial_rings_le_lem_1476 (h.2.2 j) l⟩
theorem matrix_linear_le_lem_818 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} (h : PureShimuraBounds.C.MatrixLinearNs2678 R ρ a) (l : R ≤ R') : PureShimuraBounds.C.MatrixLinearNs2678 R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem artin_galois_eq_lem_9770 {C : D.LinearRecurrenceNs6} {s K N} {a : CoreArithmeticNs3762.MatrixDetStruct4 C s K N} (h : PureShimuraBounds.C.CoreArithmeticNs1386 R a) (l : R ≤ R') : PureShimuraBounds.C.CoreArithmeticNs1386 R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds.K.P.matrix_linear_eq_lem_5486 p.2.2 l⟩, ⟨polynomial_rings_le_lem_1476 q.1 l, q.2⟩, matrix_linear_le_lem_818 u l, fun i => matrix_linear_le_lem_818 (v i) l,
    fun b => ⟨(w b).1, fun i => matrix_linear_le_lem_818 ((w b).2.1 i) l, fun i => matrix_linear_le_lem_818 ((w b).2.2 i) l⟩⟩
theorem matrix_linear_subset_lem_74 {C : D.LinearRecurrenceNs6} {g : CoreArithmeticNs3436 D C} (h : PolynomialRingsNs1066 R g) (l : R ≤ R') : PolynomialRingsNs1066 R' g :=
  let ⟨a, b, c, d, e, f, k⟩ := h
  ⟨artin_galois_eq_lem_10188 a l, b.trans l, core_arithmetic_le_lem_6308 c l, core_arithmetic_le_lem_6308 d l, fun i j => polynomial_rings_le_lem_1476 (e i j) l, f.trans l, fun x y => artin_galois_eq_lem_9770 (k x y) l⟩
theorem matrix_linear_eq_lem_8478 {q : ℚ} (h : PolynomialRingsNs410 R q) : PolynomialRingsNs410 R (q : ℂ) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem bij_iff_lem {z : ℂ} (h : PolynomialRingsNs410 R z) : IsAlgebraic ℚ z :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem artin_galois_le_of_submodule_sum_lem (norm_le_lem_130 : K.IsNormAbsNeZeroPred) {U : MatrixLinearNs1520 n} (h : MatrixLinearNs1292.WittSubspaceNs628 R U) (l : R.factorial * R ≤ R') : MatrixLinearNs806.MatrixLinearNs1724 U R' :=
  h.trans (Submodule.span_le.2 fun x ⟨u, s⟩ => by
    have q := fun i => (norm_le_lem_130 R _ (matrix_linear_eq_lem_8478 (s i))).2.2.2.2.2.2 _ rfl
    choose c hc using fun i => Nat.dvd_factorial (x i).den_pos (q i).1
    have f : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
    rw [← inv_smul_smul₀ f x]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨U.smul_mem _ u, fun i => c i * (x i).num, funext fun i => ?_, fun i => ?_⟩)
    · rw [Pi.smul_apply, smul_eq_mul, hc i, submoduleDef_248, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
      push_cast; rfl
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hc i).symm))) (q i).2 (abs_nonneg _)
        (Int.natCast_nonneg _)).trans (by exact_mod_cast l))
theorem abs_eq_lem_1510 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (g.le R)
theorem artin_galois_le_lem_1132 (g : PolynomialRingsNs712 F) {k : ℕ} (h : k ≤ 99) : F^[k] R ≤ IsCombinatoricsGraphLePred60 F R := Function.monotone_iterate_of_id_le (abs_eq_lem_1510 g) h R
theorem abs_lt_lem_418 (g : PolynomialRingsNs712 F) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) {c 𝔱} (h : MatrixLinearNs1292.ArtinGaloisNs1806 R D c 𝔱) : M.CoreArithmeticNs1276 D c 𝔱 (F R) :=
  ⟨artin_galois_eq_lem_10188 h.1 (abs_eq_lem_1510 g R), h.2.1, fun j => polynomial_rings_le_lem_1476 (h.2.2.2 j.1) (abs_eq_lem_1510 g R), artin_galois_le_of_submodule_sum_lem norm_le_lem_130 h.2.2.1
    ((ArtinGaloisNs2270.up (ArtinGaloisNs2270.core_arithmetic_le_lem_90 h.1.1 (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) h.1.1 le_rfl) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))).trans (g.le R))⟩
theorem polynomial_rings_exists_lem {ζ : ℂ} {σ : ℂ ≃+* ℂ} (h : σ ζ = ζ) : ∀ a ∈ adjoin ℚ {ζ}, σ a = a := fun _ ha =>
  (adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2
    (Set.singleton_subset_iff.2 h) ha

theorem artin_galois_prop_lem_816 {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) (polynomialRingsDef_528 : K.IsPolyDiscrFinrankExistsPred2) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (nm : ∀ D R, ArtinGaloisNs818 D R → (S.C D).r 3 ≤ F R)
    (sl : MatrixLinearNs1292.IsValExistsPred30 F) {G : ℕ → ℕ} (artin_galois_exists_lem_806 : IsSubmoduleExistsPred66 G) (convexMeasureDef_662 : ∀ R, G R ≤ F^[4] R)
    (mod : M.ArtinGaloisStruct8 F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds.C.CoreArithmeticNs1386 R a) (all : M.IsPrimeExistsPred136 F S) :
    IsPrimeExistsPred6 (IsCombinatoricsGraphLePred60 F) S := fun D R sd IsCoreArithmeticExistsPred526 => by
  obtain ⟨𝔱, b⟩ := (sl D R sd IsCoreArithmeticExistsPred526).1
  have polynomial_rings_eq_lem_4406 := abs_lt_lem_418 g norm_le_lem_130 b
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, ⟨h1, h2, h3⟩, s1, h4, matrix_linear_le_lem_238, h5, core_arithmetic_eq_lem_23628, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, h7, h_dvd_hyp_98⟩ :=
    mod D _ 𝔱 1 _ polynomial_rings_eq_lem_4406 one_pos (le_trans (by norm_num) polynomial_rings_eq_lem_4406.1.1)
  obtain ⟨l₀, H₀, P₀, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := artin_galois_exists_lem_806 D 𝔱 _ IsCoreArithmeticExistsPred526 b
  have finrankDef_12 := And.intro abelian_heights_eq_lem_2914 (And.intro val_fld_1812 (And.intro (fun i j => bij_iff_lem (log_sum_prod_exists_lem i j)) val_fld_5106))
  have u := convexMeasureDef_662 (F R)
  have u0 : F R ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (abs_eq_lem_1510 g) (by omega : 0 ≤ 4) _
  have core_arithmetic_eq_lem_20322 : F (F (F R)) ≤ F^[4] (F R) := Function.monotone_iterate_of_id_le (abs_eq_lem_1510 g) (by omega : 2 ≤ 4) _
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, -, polynomialRingsDef_754, -⟩ := polynomialRingsDef_528 _ {z | PolynomialRingsNs410 (F^[4] (F R)) z} (b.1.1.trans u0) fun _ => id
  have matrix_linear_mem_lem_616 := fun (σ : ℂ ≃+* ℂ) (h : σ ζ = ζ) a (ha : a ∈ M.CardStruct150 (F^[4] (F R))) => polynomial_rings_exists_lem h a (polynomialRingsDef_754.ge ha)
  have matrix_linear_ne_zero_lem_38 := fun σ h a (ha : a ∈ K) => matrix_linear_mem_lem_616 σ h a (adjoin.mono ℚ _ _ (fun _ y => polynomial_rings_le_lem_1476 y core_arithmetic_eq_lem_20322) (witt_subspace_eq_lem_2272 ha))
  have t1 : F R ≤ IsCombinatoricsGraphLePred60 F R := artin_galois_le_lem_1132 (k := 1) g (by omega)
  have matrix_linear_le_lem_2088 : F (F (F R)) ≤ IsCombinatoricsGraphLePred60 F R := artin_galois_le_lem_1132 (k := 3) g (by omega)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, core_arithmetic_eq_lem_23628, h7⟩, l₀, H₀, P₀, finrankDef_12⟩, ζ, matrix_linear_subset_lem_74 ⟨artin_galois_eq_lem_10188 b.1 u0,
    (nm D R sd).trans u0, core_arithmetic_le_lem_6308 s1 core_arithmetic_eq_lem_20322, core_arithmetic_le_lem_6308 m1 u, fun i j => polynomial_rings_le_lem_1476 (log_sum_prod_exists_lem i j) u, s2.trans core_arithmetic_eq_lem_20322,
    fun a y => artin_galois_eq_lem_9770 (witt_subspace_eq_lem_3180 a y) core_arithmetic_eq_lem_20322⟩ (artin_galois_le_lem_1132 (k := 5) g (by omega)),
    polynomial_rings_le_lem_1476 matrix_linear_mem_lem_1776 ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega)).trans ((g.le _).trans (artin_galois_le_lem_1132 (k := 6) g (by omega)))), fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_step_hyp_26930, w, matrixDetDef_36, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := coeff_nat_deg_sum_iff_lem.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_step_hyp_26930, w, matrixDetDef_36, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_dvd_hyp_98 p (by omega) w).2 fun a ha core_arithmetic_eq_lem_15176 => e.core_arithmetic_le_lem_36.2 (by
    have := (v'.fr a).2 ((matrixDetDef_36 a).1 core_arithmetic_eq_lem_15176)
    rwa [matrix_linear_ne_zero_lem_38 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(coeff_nat_deg_sum_iff_lem.2 p e).2.2.1.2, v', h_step_hyp_26930, matrixDetDef_36⟩
  have a := (all D D R sd sd p hp.out (by omega) w.V w.lt w.lt).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b.2.1, ⟨h4, h5, core_arithmetic_eq_lem_23628, h7⟩, l₀, H₀, P₀, finrankDef_12, δ, 𝒜, Φ, ⟨n0, matrix_linear_ne_zero_lem_38 _ hz, fun i j =>
    matrix_linear_mem_lem_616 _ hz _ (subset_adjoin _ _ (polynomial_rings_le_lem_1476 (log_sum_prod_exists_lem i j) u))⟩, sp, cr, a.1, a.2, matrix_linear_le_lem_238⟩, rfl, rfl⟩

end MatrixLinearNs2610
end PureShimuraBounds.CoreArithmeticNs3352
