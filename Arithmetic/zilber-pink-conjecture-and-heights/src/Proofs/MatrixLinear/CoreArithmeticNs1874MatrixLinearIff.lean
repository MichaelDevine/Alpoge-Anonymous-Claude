import Proofs.CoreArithmetic.CoreArithmeticNs1874CoreArithmeticMem
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282 AbelianHeightsNs112 ex CoreArithmeticNs3732)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : CoreArithmeticNs1920 n R} {Z : IsPolynomialRingsEqPred490 n R}
theorem matrix_linear_iff_of_matrix_lem_60 : CoreArithmeticNs3732 H μ g ↔ g ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem linear_recurrence_eq_lem_504 (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, MatrixLinearNs2.matrix_sum_eq_lem_132, ← MatrixLinearNs2.matrix_sum_eq_lem_132, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem abs_mem_lem_20 (h : AbelianHeightsNs112 H μ Λ Z) : ad H.L R Z ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ μ = -1} := submodule_eq_zero_lem_20 fun i f => by_contra fun z => f (h i z).1
theorem abs_mem_lem_350 {A B : CoreArithmeticNs1920 n R} {a b : ℤ} (h : A ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ μ = a}) (k : B ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ μ = a + b} := matrix_abs_lt_lem_56 h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem matrix_linear_exists_of_abs_lem_10 (γ : ArtinGaloisNs636 H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ CoreArithmeticNs3786 H Λ ⊤ (-μ)) : ∃ Z, AbelianHeightsNs112 H μ Λ Z ∧ u = ex H Z := by
  refine matrix_linear_prop_lem_938 (P := fun u => ∃ Z, AbelianHeightsNs112 H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, sum_eq_zero_lem_176]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, matrix_linear_eq_zero_lem_1314, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : CoreArithmeticNs1920 n R}, M ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (abs_mem_lem_350 (abs_mem_lem_350 (abs_mem_lem_20 a) (abs_mem_lem_20 b)) (abs_mem_lem_20 b))
  have t2 := t (abs_mem_lem_350 (abs_mem_lem_350 (abs_mem_lem_20 a) (abs_mem_lem_20 a)) (abs_mem_lem_20 b))
  have cm := matrix_linear_eq_lem_4996 (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => matrix_linear_exists_lem_472 (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (abs_mem_lem_20 a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, matrix_linear_eq_lem_7480, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem matrix_linear_mem_lem_508 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ CombinatoricsGraphNs300 H Λ ⊤) : g.map φ ∈ CombinatoricsGraphNs300 H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨combinatorics_graph_mem_lem_60 φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem matrix_linear_mem_lem_1302 {K F : Type} [Field K] [Field F] (γ : CoreArithmeticNs1036 H K) (ι : K →+* F) {g : CoreArithmeticNs1920 n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  core_arithmetic_mem_lem_658 (core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.d.submodule_eq_lem_354) (sum_eq_zero_lem_152 γ ι (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 h))
theorem low : CoreArithmeticNs1734.IsMatrixLinearLePred112 := fun n l H σ => σ.submoduleZmodDef_2.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => by
  have γ : CoreArithmeticNs1036 H O.toSubring := ⟨(h.2 c le_rfl _ ok.tensor_liouville_prop_lem_2).1, (h.2 c le_rfl _ ok.tensor_liouville_prop_lem_2).2⟩
  have δ := (γ.map (residue _)).d.toArtinGaloisNs636
  obtain ⟨M, m, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 γ.d.two linear_recurrence_eq_lem_486
  obtain ⟨M', m', e⟩ := matrix_linear_exists_lem_162 γ.d.toArtinGaloisNs636 m
  have s : (residue _).mapMatrix M ∈ PolynomialRingsNs1658 H _ (ArtinGaloisNs2926 μ) := matrix_linear_iff_of_matrix_lem_60.1 fun i j f => (residue_eq_zero_iff _).2 ((val_lt_of_mvpoly_poly_lem_10 d _).2 (by
    have := linear_recurrence_eq_lem_500 i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', core_arithmetic_eq_lem_20322, y, core_arithmetic_le_lem_1694, rfl⟩ := γ.x.core_arithmetic_exists_lem_710 γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_858, ← coeff_eq_zero_lem_26 (.inr (matrix_linear_le_lem_1716 s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, mvpoly_poly_le_lem_306])))
  have cn : ∀ {y u : CoreArithmeticNs1920 n O.toSubring}, y ∈ G H (polynomial_rings_eq_lem_776 Λ μ) ⊤ → u ∈ CoreArithmeticNs3786 H Λ ⊤ μ → y ∈ PolynomialRingsNs1658 H _ (ArtinGaloisNs2926 μ) ∧ u ∈ PolynomialRingsNs1658 H _ (ArtinGaloisNs2926 μ) :=
    fun p q => ⟨mono_le_lem_8 (matrix_linear_mem_lem_1222 p) fun _ f => f.2.ge, γ.d.toArtinGaloisNs636.matrix_linear_eq_zero_lem_226 q⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := combinatorics_graph_eq_lem_2150 γ.d.toArtinGaloisNs636 u1
  obtain ⟨z', matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := combinatorics_graph_eq_lem_2150 γ.d.toArtinGaloisNs636 core_arithmetic_eq_lem_20322
  obtain ⟨y', y2, h_val_hyp_172⟩ := matrix_linear_exists_lem_162 γ.d.toArtinGaloisNs636 core_arithmetic_le_lem_1694
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (convex_measure_le_lem_3750 (S := ArtinGaloisNs2926 μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) matrix_linear_ne_zero_lem_38, map_mul]
      exact matrix_abs_lt_lem_56 (fun i j f => (congrArg (residue _) (matrix_abs_lt_lem_56 (cn core_arithmetic_le_lem_1694 core_arithmetic_eq_lem_20322).1 (cn core_arithmetic_le_lem_1694 core_arithmetic_eq_lem_20322).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (matrix_linear_mem_lem_910 (zero_mem (ArtinGaloisNs2926 μ)) _))
    ((core_arithmetic_iff_lem_422 δ).1 (combinatorics_graph_mem_lem_258 _ γ.d.two matrix_linear_mem_lem_1776)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := matrix_linear_exists_of_abs_lem_10 γ.d.toArtinGaloisNs636 b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), AbelianHeightsNs112 H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix matrix_linear_ne_zero_lem_38
    rw [map_mul, f, mul_one, map_one, linear_recurrence_eq_lem_504 _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (val_lt_of_mvpoly_poly_lem_10 d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (convex_measure_le_lem_3750 (abs_mem_lem_20 (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (abs_mem_lem_350 (abs_mem_lem_20 (lo _)) (abs_mem_lem_20 (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← linear_recurrence_eq_lem_504 _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (matrix_linear_exists_lem_1462 h_val_hyp_172 polynomialRingsDef_754)]
  exact fun i j f => congrArg Subtype.val (matrix_linear_iff_of_matrix_lem_60.2 (matrix_abs_lt_lem_56 (cn y2 matrix_linear_mem_lem_616).2 (cn y2 matrix_linear_mem_lem_616).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem IsMatrixLinearPropPred : CoreArithmeticNs1734.IsArtinGaloisEqPred1474 := fun ext _ norm_sum_eq_lem_28 lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, norm_sum_eq_lem_28⟩ := norm_sum_eq_lem_28 s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨matrix_linear_eq_lem_12938, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.submoduleZmodDef_2
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + matrix_linear_eq_lem_12938 + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + matrix_linear_eq_lem_12938 + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e sum_eq_lem_1098 hp Λ b ϱ B coreArithmeticDef_2134 tor it IsMvpolyPolyCardExistsPred10 => ?_⟩
  obtain ⟨F, E, convex_measure_prop_lem_1812⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, h_step_hyp_29182, abelianHeightsDef_526, r, sz, nn⟩ := norm_sum_eq_lem_28 p e sum_eq_lem_1098 (by omega) F E convex_measure_prop_lem_1812 Λ ϱ B tor IsMvpolyPolyCardExistsPred10
  subst sum_eq_lem_1098
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := convex_measure_prop_lem_1812.base
  have pr := E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => core_arithmetic_eq_of_prime_lem_4 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : CoreArithmeticNs1036 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have h_eq_hyp_7368 := core_arithmetic_eq_lem_11810 E γ
  have h_eq_hyp_6568 := (diffOnDiffProdDef E γ).map F.subtype
  have φ := core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1
  have polynomial_rings_eq_lem : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (polynomial_rings_lt_lem_158 _).symm
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 abelianHeightsDef_526
  obtain ⟨t', -, t2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_478 t1
  have deriv_norm_integral_le_lem_2 : ∀ j, e.LinearRecurrenceNs20 ϱ j → (h_step_hyp_29182⁻¹ * j.map E.ι * h_step_hyp_29182).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (matrix_prime_eq_lem_4 F.subtype matrix_linear_le_lem_238) (r.symm ▸ matrix_linear_exists_lem_1462
      (core_arithmetic_mem_lem_852 h_eq_hyp_6568.d.toArtinGaloisNs636 tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', core_arithmetic_eq_lem_13956 a.2 t1,
      matrix_linear_eq_of_ideal_lem (mul_eq_one_comm.1 t2)]
  have deriv_coeff_nat_deg_le_lem_2 : ∀ j, e.LinearRecurrenceNs20 ϱ j → h_step_hyp_29182⁻¹ * j.map E.ι * h_step_hyp_29182 ∈ T e.H ⊤ := fun j a => matrix_linear_mem_lem_1302 (diffOnDiffProdDef E γ) F.subtype ((deriv_norm_integral_le_lem_2 j a).symm ▸ a.2)
  have derivSumDef_2 : ∀ j, e.LinearRecurrenceNs20 ϱ j → j ∈ G e.H Λ ⊤ := fun j a => sum_eq_zero_lem_152 (convexMeasureDef_680 E γ) E.ι (by
    have := mul_mem (mul_mem abelianHeightsDef_526 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (deriv_coeff_nat_deg_le_lem_2 j a))) r1
    rwa [mul_assoc h_step_hyp_29182⁻¹, matrix_linear_eq_of_ideal_lem r2, mul_assoc _ h_step_hyp_29182, r2, mul_one] at this)
  have bs : b.map E.σ = b := complexAnalyticDef_128.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, s1, s2, witt_subspace_eq_lem_2272, w, n1, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := co Λ p ε _ _ E e.μ b h_step_hyp_29182 (by omega) polynomial_rings_eq_lem (by
    have := coreArithmeticDef_2134.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← abelianHeightsDef_260, ← complexAnalyticDef_38] at this) bs abelianHeightsDef_526 (deriv_coeff_nat_deg_le_lem_2 b it) nn
  obtain ⟨h2, h3, h4⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 h1
  have pp : ∀ j, e.LinearRecurrenceNs20 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → CoreArithmeticNs1734.PolynomialRingsNs244 E.O E.v (h_step_hyp_29182⁻¹ * j.map E.ι * h_step_hyp_29182) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := matrix_linear_exists_lem_568 (deriv_coeff_nat_deg_le_lem_2 j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← deriv_norm_integral_le_lem_2 j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (val_lt_of_mvpoly_poly_lem_10 E.val_exists_of_mvpoly_poly_lem.2.1 ⟨_, (complexAnalyticDef_66 _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((complexAnalyticDef_66 _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, abelianHeightsDef_260 ▸ linear_recurrence_eq_lem_486, 1, one_mem _, by rw [mul_one, ← complexAnalyticDef_38, ← complexAnalyticDef_128, linear_recurrence_eq_lem_500]⟩, fun i j => ?_, fun j a q =>
    ⟨_, abelianHeightsDef_260 ▸ matrix_linear_le_lem_906 le_top (s2 j (derivSumDef_2 j a) (pp j a q)), by rw [mul_assoc, matrix_linear_eq_of_ideal_lem h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (mvpoly_poly_eq_lem_1986.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, abelianHeightsDef_260 ▸ matrix_linear_le_lem_906 le_top witt_subspace_eq_lem_2272, by rw [matrix_linear_eq_of_ideal_lem h3, complexAnalyticDef_128, hd]⟩,
    core_arithmetic_mem_lem_490 h_eq_hyp_6568 e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans mvpoly_poly_eq_lem_1986), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := core_arithmetic_iff_lem_516.1 (convex_measure_eq_lem_158 (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (core_arithmetic_iff_lem_516 (M := (p : F) ^ (c1 * B) • h_step_hyp_29182).2 sz)
      (core_arithmetic_iff_lem_516 (M := (p : F) • (h_step_hyp_29182⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, matrix_linear_eq_of_ideal_lem r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← abelianHeightsDef_260, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have schemesCurvesDef_228 : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have schemesCurvesDef_666 : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.galois_mem_lem_4.2.1]
  obtain ⟨g1, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, w, n1, y, core_arithmetic_le_lem_1694, y2, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : e.mvpolyPolyMvpolyDef_246 b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.mvpolyPolyMvpolyDef_246 b N h).map E.σ = e.mvpolyPolyMvpolyDef_246 b N h * (k * e.H.tensorPower e.μ E.ϖ)) ∧ ∃ w ∈ CombinatoricsGraphNs300 e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      CoreArithmeticNs1734.PolynomialRingsNs244 E.O E.v y ∧ ∃ q, CoreArithmeticNs3732 e.H e.μ q ∧ (e.mvpolyPolyMvpolyDef_246 b N h).map E.ι * y = h_step_hyp_29182 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, linear_recurrence_eq_lem_486, by rw [← linear_recurrence_eq_lem_500, mul_assoc]; exact (matrix_linear_eq_of_ideal_lem h3 _).symm⟩, w, (diffOnDiffProdDef E γ).d.combinatorics_graph_mem_lem_20 n1, y, core_arithmetic_le_lem_1694, y2, _, h_val_hyp_172, by
        rw [mul_assoc _⁻¹]; exact (matrix_linear_eq_of_ideal_lem (core_arithmetic_mem_lem_852 h_matrix_hyp_46 (mul_mem abelianHeightsDef_526 n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, w, n1, y, core_arithmetic_le_lem_1694, y2, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ih
      rw [CoreArithmeticNs1734.Loc.mvpolyPolyMvpolyDef_246, ← complexAnalyticDef_128]
      refine ⟨mul_mem (derivSumDef_2 b it) (combinatorics_graph_mem_lem_60 (E.σ : e.K →+* e.K) h_zmod_eq_hyp_30.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, combinatorics_graph_mem_lem_60 (E.σ : e.K →+* e.K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E) linear_recurrence_eq_lem_486, by
          rw [mul_assoc, ← core_arithmetic_mem_lem_1306, ← Matrix.map_mul, ← Matrix.map_mul, ← linear_recurrence_eq_lem_500]⟩, _, CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.tor (deriv_coeff_nat_deg_le_lem_2 b it))
          ((diffOnDiffProdDef E γ).d.combinatorics_graph_mem_lem_20 ⟨convex_measure_prop_lem_922 le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (matrix_linear_mem_lem_508 (E.s : F →+* F) h_matrix_hyp_46.two n1),
        y.map E.s, combinatorics_graph_mem_lem_60 _ h_matrix_hyp_46.two schemesCurvesDef_228 core_arithmetic_le_lem_1694, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (witt_subspace_eq_lem_336 i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [schemesCurvesDef_666, Matrix.sub_apply, map_sub, show E.s ((1 : CoreArithmeticNs1920 _ F) i j) = _ from
          artinGaloisDef_934 (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, LinearRecurrenceNs138, mul_assoc, ← Matrix.map_mul, core_arithmetic_exists_lem_182]
        simp only [Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem r2, RingHom.coe_coe]
  generalize e.mvpolyPolyMvpolyDef_246 b N h = g at *
  have polynomial_rings_not_lem_24 := CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.tor t1) (matrix_linear_mem_lem_508 F.subtype h_matrix_hyp_46.two n1)
  refine ⟨_, CombinatoricsGraphNs300.N h_eq_hyp_6568.d.toArtinGaloisNs636 polynomial_rings_not_lem_24, ?_⟩
  rintro _ a ⟨z, matrix_linear_mem_lem_1776, rfl⟩ ⟨z', matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩
  rw [← abelianHeightsDef_260] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨g2, -, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 g1
  obtain ⟨linear_recurrence_eq_lem_320, -, linear_recurrence_eq_lem_844⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 linear_recurrence_eq_lem_486
  obtain ⟨IsWittSubspaceLtPred50, h_eventually_hyp_96, h_eq_hyp_5448⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 core_arithmetic_le_lem_1694
  have polynomialRingsDef_754 := core_arithmetic_mem_lem_1224 E γ (γ.d.int (matrix_linear_eq_of_ideal_lem coreArithmeticDef_2204 z ▸ mul_mem g2 a) (MatrixLinearNs2.matrix_linear_mem_lem_2114 γ.d.two matrix_linear_mem_lem_1776))
  have h_step_hyp_15942 : e.H.tensorPower e.μ E.ϖ * z.map E.σ * e.H.tensorPower (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← combinatorics_graph_eq_lem_540 (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', complexAnalyticDef_38, ← matrix_linear_mem_lem_616, ← complexAnalyticDef_38, ← complexAnalyticDef_128, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, linear_recurrence_eq_lem_500]
    simp only [mul_assoc, matrix_linear_eq_of_ideal_lem coreArithmeticDef_2204, matrix_linear_eq_of_ideal_lem linear_recurrence_eq_lem_844, matrix_linear_eq_of_ideal_lem (core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 matrix_linear_mem_lem_1776).2.1]
  obtain ⟨Z, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := lo Λ e.μ polynomial_rings_eq_lem F E.O E.v E.val_exists_of_mvpoly_poly_lem.2.1 ((core_arithmetic_exists_lem_974 ((u c2 (by omega)).map (injDef_42 E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem IsWittSubspaceLtPred50 polynomialRingsDef_754) fun i j f => by
      have a1 := core_arithmetic_iff_lem_516.1 ((ideal_iff_lem_10.1 y2).val_lt_lem_128 (core_arithmetic_mem_lem_400 h_eq_hyp_7368 IsWittSubspaceLtPred50) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 polynomialRingsDef_754)) i j
      have a2 := (E.int _).2 (mul_mem (MatrixLinearNs2.matrix_linear_mem_lem_2114 γ.d.two (h_step_hyp_15942 ▸ mul_mem (mul_mem (matrix_linear_le_lem_906 le_top linear_recurrence_eq_lem_320) matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38) i j)
        (((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [core_arithmetic_eq_lem_988, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, core_arithmetic_eq_lem_630, map_apply, ← E.galois_mem_lem_4.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← schemesCurvesDef_666] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [h_eq_hyp_5448, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (complexAnalyticDef_66 _).1 (sqrtNormIntegralDef i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((complexAnalyticDef_66 _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.val_exists_of_mvpoly_poly_lem.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (matrix_prime_eq_lem_4 F.subtype (core_arithmetic_mem_lem_852 h_matrix_hyp_46 (mul_mem abelianHeightsDef_526 n1.1)).2.1), cc,
    ← linear_recurrence_eq_lem_504 _ h_matrix_hyp_46.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← matrix_linear_eq_of_ideal_lem h_eventually_hyp_96 (z.map _), ← mul_assoc (g.map _), core_arithmetic_exists_lem_182, mul_assoc _ q, matrix_linear_eq_of_ideal_lem (core_arithmetic_mem_lem_852 h_matrix_hyp_46 (mul_mem abelianHeightsDef_526 n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (matrix_linear_iff_of_matrix_lem_60.2 (matrix_abs_lt_lem_56 (matrix_linear_iff_of_matrix_lem_60.1 witt_subspace_eq_lem_336) (matrix_linear_iff_of_matrix_lem_60.1 core_arithmetic_le_lem_1308) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
