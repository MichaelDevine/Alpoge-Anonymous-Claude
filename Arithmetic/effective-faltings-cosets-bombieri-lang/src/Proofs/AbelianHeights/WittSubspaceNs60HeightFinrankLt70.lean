module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Height
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

namespace WittSubspaceWeightNs6

section Height
variable {F : Type} [Field F] [NumberField F]

theorem finrank_lt_lem_70 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem finrank_eq_zero_lem_10 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_70 (F := F)
  have h := logHeight₁_add_le x y
  rw [finrank_eq_zero_lem_10] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem log_height_le_lem_20 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := log_height_le_lem_132 x y⁻¹
  rwa [log_height_eq_lem_14] at h

theorem log_abs_le_lem_140 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, mvpoly_poly_sum_ne_zero_lem_2, le_refl]
  | succ n ih =>
    push_cast
    have h := log_le_lem_156 (n : F) 1
    rw [log_height_log_eq_zero_lem_2] at h
    linarith

theorem log_abs_le_lem_132 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact log_abs_le_lem_140 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, log_height_le_lem_20]
    exact log_abs_le_lem_140 _

end Height

theorem abelian_heights_le_of_mvpoly_poly_lem_20 {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have diff_on_diff_exists_lem_8 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := log_abs_le_lem_132 (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨PolynomialRingsNs402, h_le_hyp_14664, hp⟩ := hp
    obtain ⟨CoreArithmeticNs742, h_step_hyp_32756, hq⟩ := hq
    refine ⟨PolynomialRingsNs402 + CoreArithmeticNs742 + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := log_le_lem_156 (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diff_on_diff_exists_lem_8 (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨PolynomialRingsNs402, h_le_hyp_14664, hp⟩ := hp
    refine ⟨PolynomialRingsNs402 + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := log_height_le_lem_132 (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2

theorem abelian_heights_le_of_mvpoly_poly_lem_2 {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (abelianHeightsDef_36 c x P) ≤ A * (L + 1) := by
  obtain ⟨A, h_ne_zero_hyp_1368, hA⟩ := abelian_heights_le_of_mvpoly_poly_lem_20 P
  refine ⟨A, h_ne_zero_hyp_1368, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]

theorem abelian_heights_le_of_mvpoly_poly_lem_16 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (mvpolyPolyDef_1352 c x ϑ P) ≤ A * (L + 1) := by
  have diff_on_diff_exists_lem_8 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, h_ne_zero_hyp_1368, hA⟩ := abelian_heights_le_of_mvpoly_poly_lem_2 a
    refine ⟨A, h_ne_zero_hyp_1368, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold mvpolyPolyDef_1352
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨PolynomialRingsNs402, h_le_hyp_14664, hp⟩ := hp
    obtain ⟨CoreArithmeticNs742, h_step_hyp_32756, hq⟩ := hq
    refine ⟨PolynomialRingsNs402 + CoreArithmeticNs742 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx val_fld_2606 => ?_⟩
    have e : mvpolyPolyDef_1352 c x ϑ (p + q) = mvpolyPolyDef_1352 c x ϑ p + mvpolyPolyDef_1352 c x ϑ q := by
      unfold mvpolyPolyDef_1352; rw [Polynomial.eval₂_add]
    rw [e]
    have h := log_le_lem_156 (mvpolyPolyDef_1352 c x ϑ p) (mvpolyPolyDef_1352 c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx val_fld_2606
    have h2 := hq F c x ϑ L hL hc hx val_fld_2606
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diff_on_diff_exists_lem_8 (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, h_ne_zero_hyp_1368, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx val_fld_2606 => ?_⟩
    have e : mvpolyPolyDef_1352 c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        mvpolyPolyDef_1352 c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold mvpolyPolyDef_1352
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := log_height_le_lem_132 (mvpolyPolyDef_1352 c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx val_fld_2606
    linear_combination h + h1 + val_fld_2606

theorem deg_tot_deg_le_of_mvpoly_poly_lem_8 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem supp_coeff_mem_of_mvpoly_poly_lem_76 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have IsPolyCoeffNatDegLePred6 : a.degree ≤ D := (deg_tot_deg_le_of_mvpoly_poly_lem_8 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel IsPolyCoeffNatDegLePred6]]
  ring

theorem abelian_heights_eq_of_mvpoly_poly_lem_82 {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (abelianHeightsDef_36 c x P) = abelianHeightsDef_36 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold abelianHeightsDef_36
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem abelian_heights_eq_of_mvpoly_poly_lem_4 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : MatrixLinearNs402 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    MatrixLinearNs402 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have h_step_hyp_61424 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := supp_coeff_mem_of_mvpoly_poly_lem_76 (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have h_le_hyp_5052 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [h_le_hyp_5052, h_step_hyp_61424, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem abelian_heights_prop_lem_234 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : CoreArithmeticNs596 κ r P) : IsMvpolyPolyExistsPred246 κ r t := by
  classical
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_46282, h_ne_zero_hyp_124, h_step_hyp_12052⟩ := h
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun coeff_ne_zero_of_val_lem => (mem_support_iff.mp ha) (h_step_hyp_46282.coeff_eq_zero coeff_ne_zero_of_val_lem)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [IsPolyCoeffNatDegLePred6 a ha, hab] at h1
      rw [IsPolyCoeffNatDegLePred6 b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with h_lt_hyp_1960
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [h_lt_hyp_1960, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha coeff_ne_zero_of_val_lem => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => coeff_ne_zero_of_val_lem (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp h_ne_zero_hyp_280
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (H.coeff a0) 0).2.2.2.1).trans (h_ne_zero_hyp_124 a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [h_lt_hyp_1960, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha coeff_ne_zero_of_val_lem => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => coeff_ne_zero_of_val_lem (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← IsPolyCoeffNatDegLePred6 a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, WittSubspaceWeightNs6.mvpoly_poly_sum_ne_zero_lem_2]; exact hr
    · rw [h]; exact (((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (h_ne_zero_hyp_124 a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, h_lt_hyp_1960, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← IsPolyCoeffNatDegLePred6 a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [h_step_hyp_12052, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem sum_prod_eq_lem_186 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : WittSubspaceNs64 ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    wittSubspaceDef_682 A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) ^ A / (B f / D) := by
  classical
  unfold wittSubspaceDef_682
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

theorem log_abs_eq_lem_2 (N : ℕ) (h : 0 < N) : artinGaloisDef (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]

end WittSubspaceWeightNs6

end Arithmetic2.V.WittSubspaceNs60
