import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372.CurveReduction MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
variable {ι σ F : Type} [Fintype ι]

theorem card_supp_le_of_tot_deg_lem_6 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem mvpoly_poly_tot_deg_le_lem_192 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1266 [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mvpoly_poly_tot_deg_le_lem_192 h hμ)
  simp only [mvpoly_poly_prod_eq_lem_10, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem card_prop_of_mvpoly_poly_lem_18 {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : MatrixLinearNs1270 f D B) :
    MatrixLinearNs1270 (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := ArtinGaloisNs678.submoduleAbsDef_2 _ f D B h
  refine (MatrixLinearNs1270.core_arithmetic_prop_lem_8 _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_supp_le_of_tot_deg_lem_6 h1)) h.tensor_liouville_le_lem_6)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mvpoly_poly_tot_deg_le_lem_192 h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.tensor_liouville_le_lem_6
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem matrix_linear_eq_lem_1862 {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem MvpolyPolyCardStruct48 [IsAlgClosed F] (h : CoreArithmeticNs812 Y Z z I P) (hY : ContainsSpecialLinear Y) (m : Fintype.card ι ≤ Y) (IsConvexMeasureExistsPred82 : absDef_436 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, CoreArithmeticNs3798 Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := PolynomialRingsNs220.PolynomialRingsStruct212 ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (mvpolyPolyDef_146 T f) = mvpolyPolyDef_146 (z ∘ I) f := fun f => by
    rw [artin_galois_iff_of_mvpoly_poly_lem_54, mvpoly_poly_mem_lem_304 ev (artin_galois_mem_lem_198 T), funext matrix_linear_eq_of_mvpoly_poly_lem_12]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [mvpoly_poly_deriv_lt_lem_26, mvpoly_poly_deriv_lt_lem_10, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have CoreArithmeticNs3418 : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, CoreArithmeticNs3798 Y (l j) := fun j => mvpoly_poly_coeff_le_lem_142 (h.sz j) _
  have mvpolyPolyDef_976 : ∀ j, mvpolyPolyDef_146 (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (CoreArithmeticNs3418 j)
    (h.ind _ ((sl j).mono ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 20 Y).trans IsConvexMeasureExistsPred82)) e)
  have h_le_hyp_13528 : ∀ j, mvpolyPolyDef_146 T (l j) ≠ 0 := fun j e => mvpolyPolyDef_976 j (by rw [← vj, e, artin_galois_eq_zero_lem_6])
  have mvpolyPolyDef_182 := fun j => Polynomial.monic_integralNormalization (CoreArithmeticNs3418 j)
  have cont_eq_lem_108 : ∀ j, ((U (P j)).integralNormalization.map (mvpolyPolyDef_146 T)).natDegree = (U (P j)).natDegree := fun j =>
    ((mvpolyPolyDef_182 j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a combinatorics_graph_le_lem_1364 a1 a2 using fun j => (CombinatoricsGraphNs720.tensorLiouvilleDef_12 _ L T hT F).2 ev _ (mvpolyPolyDef_146 (z ∘ I) (l j) * z j) ((mvpolyPolyDef_182 j).map (mvpolyPolyDef_146 T))
    (fun k => PolynomialRingsNs220.coeff_mem_of_mvpoly_poly_lem_84 _ (artin_galois_mem_lem_198 T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (mvpolyPolyDef_182 j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((mvpoly_poly_deriv_lt_lem_26 (z ∘ polynomial_rings_exists_lem_684 I j) _).symm.trans (h.root j)))
  have ha : ∀ j, CoreArithmeticNs1650 T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (nat_deg_prop_of_coeff_lem (polynomial_rings_le_lem_1078 (Y * Y)) ((mvpolyPolyDef_182 j).map (mvpolyPolyDef_146 T)) (a1 j) fun k hk => by
    rw [cont_eq_lem_108] at hk ⊢
    have := deriv_deg_exists_of_mvpoly_poly_lem (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact CoreArithmeticNs1650.witt_subspace_eq_of_mvpoly_poly_lem (((mvpoly_poly_coeff_le_lem_142 (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((AbelianHeightsNs314.submoduleDef_184 Y).pow (by omega)).2))).mono le_rfl
    ((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 ((cont_eq_lem_108 j).trans_le (deriv_deg_exists_of_mvpoly_poly_lem (h.sz j)))).mul (AbelianHeightsNs314.submoduleDef_184 _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = mvpolyPolyDef_146 T (l j) * ζ j := ⟨fun j => a j / mvpolyPolyDef_146 T (l j), fun j =>
    (mul_div_cancel₀ _ (h_le_hyp_13528 j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (mvpoly_poly_deriv_lt_lem_26 (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h_le_hyp_13528 _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have artin_galois_le_lem_2990 : ∀ j, mvpolyPolyDef_146 T (∏ i, l i) * ζ j = mvpolyPolyDef_146 T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, CoreArithmeticNs1650 T (mvpolyPolyDef_146 T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (CoreArithmeticNs1650.sum_prod_mem_of_mvpoly_poly_lem s fun i _ => CoreArithmeticNs1650.witt_subspace_eq_of_mvpoly_poly_lem (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((AbelianHeightsNs314.submoduleDef_184 Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (mvpolyPolyDef_146 T (∏ i, l i)) fun j => mvpolyPolyDef_146 T (∏ i, l i) * ζ j
  have hb : ∀ o, CoreArithmeticNs1650 T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((AbelianHeightsNs314.submoduleDef_184 _).le (by omega))) fun j => (show b (some j) = _ from artin_galois_le_lem_2990 j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = mvpolyPolyDef_146 (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [mvpoly_poly_mem_lem_304 ev fun o => (hb o).artin_galois_le_lem_2152, ← polynomial_rings_eq_of_mvpoly_poly_lem_1266 _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (artin_galois_le_lem_2990 j)).trans ?_)
    rw [artin_galois_mem_lem_24 ev (hl _).artin_galois_le_lem_2152 (combinatorics_graph_le_lem_1364 j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1266 _ _ le_rfl, e, mul_zero, artin_galois_eq_zero_lem_6, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => mvpolyPolyDef_976 i))
  have d := (ArtinGaloisNs678.submoduleAbsDef_2 _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (CoreArithmeticNs98 T) (IntermediateField.adjoin (CoreArithmeticNs98 T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have abs_lt_lem_102 : ∀ f, mvpolyPolyDef_146 T f ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 _ (artin_galois_mem_lem_278 T) f⟩ : CoreArithmeticNs98 T)
  have mvpoly_poly_eq_lem_1986 : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have polynomial_rings_eq_lem_4406 : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .core_arithmetic_eq_lem_126 (by omega)
  have := CoreArithmeticNs186.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (tensor_liouville_eq_lem_104 h.ind matrix_linear_eq_of_mvpoly_poly_lem_12) ((CoreArithmeticNs1650.comp (card_prop_of_mvpoly_poly_lem_18 s) (polynomial_rings_le_lem_1078 _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((AbelianHeightsNs314.polynomial_rings_eq_of_mvpoly_poly_lem_4 le_rfl).pow m).mul (AbelianHeightsNs314.submoduleDef_184 Y)).mul ((AbelianHeightsNs314.submoduleDef_184 _).pow le_rfl)).2))
    ((finrank_nat_deg_le_lem_12 (artin_galois_mem_of_mvpoly_poly_lem_90 _ (Option.rec (abs_lt_lem_102 _) fun j => (show b (some j) = _ from artin_galois_le_lem_2990 j) ▸ mul_mem (abs_lt_lem_102 _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (matrix_linear_eq_lem_1862 a (fun j => ⟨_, ((mvpolyPolyDef_182 j).map (mvpolyPolyDef_146 T)).ne_zero, (cont_eq_lem_108 j).trans_le (deriv_deg_exists_of_mvpoly_poly_lem (h.sz j)),
        fun k => ⟨⟨_, PolynomialRingsNs220.coeff_mem_of_mvpoly_poly_lem_84 (CoreArithmeticNs98 T) (artin_galois_mem_lem_278 T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((mvpoly_poly_eq_lem_1986 hY).trans IsConvexMeasureExistsPred82) ((polynomial_rings_eq_lem_4406 hY).trans IsConvexMeasureExistsPred82) (by rw [key f Y d, e, mul_zero])
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1266 _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => h_le_hyp_13528 i))

end ArtinGaloisNs298.MatrixLinearNs206
