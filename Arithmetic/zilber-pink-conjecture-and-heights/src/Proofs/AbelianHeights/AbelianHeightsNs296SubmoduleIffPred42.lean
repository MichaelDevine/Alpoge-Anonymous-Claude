import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.ArtinGalois.PComplexAnalytic2
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.ArtinGalois.PolynomialRingsNs402ArtinGaloisEq

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MixedShimuraBounds.H.AbelianHeightsNs296
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.K.P PureShimuraBounds.PolynomialRingsNs274
open PureShimuraBounds (ContainsSpecialLinear A IsArtinGaloisEqPred1512 PolynomialRingsNs410 PolynomialRingsNs8 MatrixLinearNs44 diff_deriv_eq_lem artinGaloisDef_1422)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
open Fintype (card)
attribute [local irreducible] CoreArithmeticNs1418.E
variable {R : ℕ}
theorem IsSubmoduleIffPred42 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ i j R).symm
theorem MatrixLinearNs298 (i : ℕ) : Monotone (A i) := (ack_mono_right 6).iterate i
attribute [local irreducible] PureShimuraBounds.A
theorem matrix_linear_ne_zero_lem_228 {n : ℕ} (h : 0 < n) : PolynomialRingsNs410 n (MatrixLinearNs2372.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, MatrixLinearNs2372.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem abelian_heights_eq_lem_770 (al : PureShimuraBounds.MatrixLinearNs1876.IsFinrankLePred64) (b : ContainsSpecialLinear R) {ι : Type} [Fintype ι] {x : ι → ℂ} (h : ArtinGaloisNs298.ArtinGaloisNs1916 x R R) (i : ι) : PolynomialRingsNs410 (A 5 R) (x i) := by
  obtain ⟨k, _, y, d, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have t2 : Height.mulHeight₁ (y i) ≤ Real.exp (R * R : ℕ) := (Real.log_le_iff_le_exp (Height.mulHeight₁_pos _)).1
    ((Finset.single_le_sum (f := fun j => Height.logHeight₁ (y j)) (fun j _ => Height.zero_le_logHeight₁ (y j)) (Finset.mem_univ i)).trans
      (((div_le_iff₀ p).1 t).trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.2 d) R.cast_nonneg).trans (Nat.cast_mul R R).ge)))
  obtain ⟨s, s0, s1, s2⟩ := NumberField.exists_nat_le_mulHeight₁ (y i)
  have witt_subspace_eq_lem_2272 : s ≤ 3 ^ (R * R) := by
    have : Real.exp (R * R : ℕ) ≤ 3 ^ (R * R) := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact_mod_cast s1.trans (t2.trans this)
  have l1 : R * R + R * R ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 b _
  have sqrtNormIntegralDef : 3 ^ (R * R) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 b _
  have a := al (A 1 R) k (s * x i) (b.trans (matrix_linear_le_lem_576 1 R)) inferInstance (d.trans (matrix_linear_le_lem_576 1 R)) (e i ▸ mul_mem (natCast_mem k s) (y i).2)
    ⟨by
      have := map_isIntegral_int (algebraMap k ℂ) s2
      rw [map_mul, map_natCast] at this
      exact e i ▸ this, fun σ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← e i]
      refine (mul_le_mul (s1.trans t2) ((PureShimura.PolynomialRingsNs606.PolynomialRingsNs402.inf_place_norm_le_lem_8 (σ.toRingHom.comp (algebraMap k ℂ)) (y i)).trans t2) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Nat.cast_add]
      exact Real.exp_le_exp.2 (Nat.cast_le.2 l1)⟩
  have b' : ContainsSpecialLinear (A 3 (A 1 R)) := b.trans ((matrix_linear_le_lem_576 1 R).trans (matrix_linear_le_lem_576 3 _))
  have c : PolynomialRingsNs410 (A 3 (A 1 R)) ((s : ℤ) : ℂ) := polynomial_rings_le_of_abs_lem_8 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 (witt_subspace_eq_lem_2272.trans (sqrtNormIntegralDef.trans (matrix_linear_le_lem_576 3 _)))) (IsCoreArithmeticEqPred2 b')
  have := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (poly_coeff_nat_deg_ne_zero_lem c) a (IsCoreArithmeticEqPred2 b')) (mvpoly_poly_le_lem_174 b')
  rwa [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 s0), IsSubmoduleIffPred42, IsSubmoduleIffPred42] at this
theorem mvpoly_poly_card_ne_zero_lem_12 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D : ℕ} (h : MatrixLinearNs1270 P D (2 ^ D)) : PolynomialRingsNs8 (2 ^ D) (map (Int.castRingHom ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) ((MatrixLinearNs2372.CurveReduction.ArtinGaloisNs678.submoduleAbsDef_2 σ P D _ h).1.trans Nat.lt_two_pow_self.le), fun m => by
    rw [coeff_map]
    exact polynomial_rings_le_of_abs_lem_8 (c := P.coeff m) (by exact_mod_cast (MatrixLinearNs2372.CurveReduction.ArtinGaloisNs678.submoduleAbsDef_2 σ P D _ h).2 m) Nat.one_le_two_pow⟩
theorem IsSchemesCurvesNeZeroPred10 {s : PureShimuraBounds.K.Sc} {α σ : Type} [MatrixLinearNs44 ℂ α] [Fintype σ] (f : α → σ → ℂ) {i j k D : ℕ} [h : PolynomialRingsNs782 ℂ s f i] [CoreArithmeticNs1070 s (card σ) k] [CoreArithmeticNs1070 s D j]
    {𝒢 : Set (MvPolynomial σ ℤ)} (g : ∀ P ∈ 𝒢, MatrixLinearNs1270 P D (2 ^ D)) :
    CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ a => ∀ P ∈ 𝒢, aeval (f a) P = 0) (max i (max j k) + 20) := by
  classical
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨h.p.c⟩
  refine ⟨absDef s _ _, fun _ a _ a' e u P m => ?_⟩
  have q : CoreArithmeticNs2824 artinGaloisDef_1422 s _ (max i (max j k) + 20) := (CoreArithmeticNs2824.rel (T := artinGaloisDef_1422) (h := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := s) (mvpoly_poly_card_ne_zero_lem_12 (g P m)) α f i) (g := fun _ => 0)).up
  exact (ArtinGaloisNs298.P.core_arithmetic_le_lem_5630 _ _).symm.trans (q.h _ _ _ _ e ((ArtinGaloisNs298.P.core_arithmetic_le_lem_5630 _ _).trans (u P m)))
theorem supp_coeff_eq_lem_16 {κ μ : Type} [Fintype κ] [Fintype μ] (b : ContainsSpecialLinear R) (n : card κ ≤ R) (m : card μ ≤ R) {ζ : ℂ} (a : PolynomialRingsNs410 R ζ) {ρ : μ → ℂ}
    (a' : ∀ i, PolynomialRingsNs410 R (ρ i)) {D D' : ℕ} (d : D ≤ R) (d' : D' ≤ R) {𝓔 : Set (MvPolynomial (Option κ) ℤ)} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}
    (e : ∀ f ∈ 𝓔, MatrixLinearNs1270 f D (2 ^ D)) (g : ∀ f ∈ 𝒢, MatrixLinearNs1270 f D' (2 ^ D')) (N : Set κ) : IsArtinGaloisEqPred1512 (A 1 R) fun z : κ → ℂ => ∃ t : ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ (t • z)) f = 0) ∧ (∀ f ∈ 𝒢, aeval (Sum.elim ρ z) f = 0) ∧ ∀ k ∈ N, t * z k ≠ 0 := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (card κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (card μ) 0 := ⟨m⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) D 0 := ⟨d⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) D' 0 := ⟨d'⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 b) ζ 0 := ⟨fun _ => a⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 b) ρ 0 := ⟨fun x => a' x.1⟩
  have p : ∀ o : Option κ, PolynomialRingsNs782 ℂ (witt_subspace_le_lem_560 b) (fun p : (κ → ℂ) × ℂ => (o.elim ζ (p.2 • p.1) : ℂ)) 9 := fun o => by
    rcases o with _ | k
    exacts [⟨⟨absDef _ _ _, mvpoly_poly_coeff_ne_zero_lem _ _ (f := fun _ : (κ → ℂ) × ℂ => ζ)⟩⟩, ⟨⟨absDef _ _ _, mvpoly_poly_coeff_ne_zero_lem _ _ (f := fun p : (κ → ℂ) × ℂ => p.2 * p.1 k)⟩⟩]
  have h1 := IsSchemesCurvesNeZeroPred10 (s := witt_subspace_le_lem_560 b) (fun (p : (κ → ℂ) × ℂ) (o : Option κ) => o.elim ζ (p.2 • p.1)) (h := PolynomialRingsNs782.coreArithmeticDef_34 (h := p)) e
  have h2 := IsSchemesCurvesNeZeroPred10 (s := witt_subspace_le_lem_560 b) (fun p : (κ → ℂ) × ℂ => Sum.elim ρ p.1) g
  have h3 : CoreArithmeticNs2824 artinGaloisDef_1422 (witt_subspace_le_lem_560 b) (fun _ (p : (κ → ℂ) × ℂ) => ∀ k ∈ N, p.2 * p.1 k ≠ 0) 20 := ⟨absDef _ _ _, polynomial_rings_mem_lem_620 _ _⟩
  exact polynomial_rings_prop_of_abs_lem_6 b (h := CoreArithmeticNs2824.ex (h := CoreArithmeticNs2824.core_arithmetic_eq_lem_264 (h := h1) (h' := CoreArithmeticNs2824.core_arithmetic_eq_lem_264 (h := h2) (h' := h3))))
theorem matrix_linear_eq_lem_10792 {g r M : ℕ} {𝒯} {x y : OptimalSubvarieties.tensorLiouvilleDef_74 g r M → ℂ} (h : ∀ k, x k ≠ 0 → y k ≠ 0) (o : OptimalSubvarieties.MatrixLinearNs2764 𝒯 x) : OptimalSubvarieties.MatrixLinearNs2764 𝒯 y :=
  ⟨o.1.imp fun _ u => ⟨u.1, Finset.prod_ne_zero_iff.2 fun c m => h _ (Finset.prod_ne_zero_iff.1 u.2 c m)⟩, fun i => (o.2 i).imp fun _ => h _⟩
theorem convex_measure_le_lem_46 (coreArithmeticDef_2492 : OptimalSubvarieties.ConvexMeasureNs1604) (artinGaloisDef_1108 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (eq : ArtinGaloisNs298.IsMvpolyPolyExistsPred112) (ht : ArtinGaloisNs298.IsMvpolyPolyExistsPred220) (al : PureShimuraBounds.MatrixLinearNs1876.IsFinrankLePred64) : IsNcardExistsPred28 := fun g M lv r R scheme_eq_lem_284 𝔥 T ad sz => by
  have core_arithmetic_le_lem_4034 : ArtinGaloisNs298.ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have m1 : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have b : ContainsSpecialLinear R := ((ArtinGaloisNs298.ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g).E 8).mono (lv.le.trans m1)
  have matrix_linear_eq_lem_4104 : 65536 ≤ R := b
  have e1 : ∀ k ≤ 999, CoreArithmeticNs1418.E k R ≤ A 1 R := fun k l => (core_arithmetic_le_lem_6708 (by omega) (by omega)).trans_eq (by unfold PureShimuraBounds.A; rfl)
  have l1 : A 1 R ≤ A 6 R := core_arithmetic_le_lem_4240 (by norm_num) R
  obtain ⟨μ, μ1, ρ, 𝒢, pr, ar, fb⟩ := ht g M lv r R scheme_eq_lem_284 𝔥 T ad sz
  rw [fb]
  rintro _ _ _ z' e ⟨T', ⟨t1, t2⟩, s, s0, rfl⟩
  have o := (coreArithmeticDef_2492 g r M _ _ (artinGaloisDef_1108 g M core_arithmetic_le_lem_4034).good).off T' t1
  obtain ⟨c, c0⟩ := o.2 none
  obtain ⟨𝓔, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := eq g M core_arithmetic_le_lem_4034 r R scheme_eq_lem_284 (none, c)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) M 0 := ⟨m1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) g 0 := ⟨le_of_add_le_left scheme_eq_lem_284.2⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨le_of_add_le_right scheme_eq_lem_284.2⟩
  have n1 : card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 b _
  have polynomial_rings_not_lem_24 : 8 * M ^ 2 ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 b _
  have a : PolynomialRingsNs410 (A 6 R) (OptimalSubvarieties.MatrixLinearNs1842.hasDerivDef_8 M) := by
    have := polynomial_rings_le_lem_1476 (matrix_linear_ne_zero_lem_228 (n := 8 * M ^ 2) (by have := lv.1; positivity)) (polynomial_rings_not_lem_24.trans l1)
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w : (s * OptimalSubvarieties.co M T' (none, c))⁻¹ • s • OptimalSubvarieties.co M T' = MatrixLinearNs2372.F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c) T' := funext fun k => by
    simp only [MatrixLinearNs2372.F.linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul]; field_simp
  obtain ⟨t, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := supp_coeff_eq_lem_16 (b.trans (matrix_linear_le_lem_576 6 R)) (n1.trans l1) ((Fintype.card_fin μ).trans_le (μ1.trans ((e1 _ (by norm_num)).trans l1))) a
    (fun i => polynomial_rings_le_lem_1476 (abelian_heights_eq_lem_770 al (b.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 180 R)) ar i) ((MatrixLinearNs298 5 (e1 _ (by norm_num))).trans_eq (IsSubmoduleIffPred42 5 1 R)))
    ((e1 9 (by norm_num)).trans l1) ((e1 180 (by norm_num)).trans l1) (𝓔 := 𝓔) (fun f m => (witt_subspace_eq_lem_336 f m).1) (fun f m => (pr f m).1)
    {k | OptimalSubvarieties.co M T' k ≠ 0} _ _ _ _ (matrix_linear_eq_lem_4676 e ((IsSubmoduleIffPred42 1 6 R).trans_le (core_arithmetic_le_lem_4240 (by norm_num) R)))
    ⟨(s * OptimalSubvarieties.co M T' (none, c))⁻¹, fun f m => w ▸ (witt_subspace_eq_lem_336 f m).2 T' t1 c0,
      fun f m => (pr f m).2.elim fun _ h => (ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_18 ρ h ⟨s, s0, rfl⟩).2 (t2 f m),
      fun k u => mul_ne_zero (inv_ne_zero (mul_ne_zero s0 c0)) (mul_ne_zero s0 u)⟩
  obtain ⟨T'', v1, v2, v3⟩ := core_arithmetic_exists_lem_182 (t • z') u1 (matrix_linear_eq_lem_10792 wittMvpolyPolyDef_84 o)
  have t0 := left_ne_zero_of_mul (wittMvpolyPolyDef_84 _ c0)
  have pa : ConvexMeasureNs1122 (OptimalSubvarieties.co M T'') z' := ⟨t⁻¹ * (OptimalSubvarieties.co M T'' (none, c))⁻¹, mul_ne_zero (inv_ne_zero t0) (inv_ne_zero v2), funext fun k => by
    have : _ / _ = t * z' k := congrFun v3 k
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← div_eq_inv_mul (OptimalSubvarieties.co M T'' k), this, inv_mul_cancel_left₀ t0]⟩
  exact ⟨T'', ⟨v1, fun f m => (pr f m).2.elim fun _ h => (ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_18 ρ h pa).1 (core_arithmetic_eq_lem_20322 f m)⟩, pa⟩
end MixedShimuraBounds.H.AbelianHeightsNs296
