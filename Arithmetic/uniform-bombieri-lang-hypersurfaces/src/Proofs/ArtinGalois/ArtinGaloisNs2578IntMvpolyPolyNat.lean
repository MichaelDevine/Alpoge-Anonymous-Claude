import Mathlib
import Proofs.AbelianHeights.ArtinGaloisNs2578NatAbelianHeightsExists
import Proofs.ArtinGalois.ArtinGaloisNs2578ValArtinGaloisNe
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs342AbsLe816
import Proofs.CombinatoricsGraph.ArtinGaloisNs866MainAbsEqZero
import Proofs.CombinatoricsGraph.AbelianHeightsNs78ConvexMeasure34
import Proofs.AbelianHeights.AbelianHeightsNs78ProdMem284
import Proofs.CoreArithmetic.VCoreArithmeticEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.ArtinGaloisNs2578

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section PolynomialRingsLemmasNs

theorem mvpoly_poly_nat_deg_le_lem_52 (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem mvpoly_poly_ne_zero_lem_312 (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have matrix_linear_eq_lem_9940 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [matrix_linear_eq_lem_9940, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem artin_galois_eq_lem_5594 {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem finrank_tot_deg_le_of_mvpoly_poly_lem {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (core_arithmetic_eq_lem_15176 : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have h_ne_zero_hyp_280 : H ≠ 0 := mvpoly_poly_ne_zero_lem_312 G hG _ (artin_galois_eq_lem_5594 hl)
  have h_step_hyp_55882 : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← core_arithmetic_eq_lem_15176, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, h_ne_zero_hyp_280, h_step_hyp_55882⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ h_step_hyp_55882) h_ne_zero_hyp_280).trans (mvpoly_poly_nat_deg_le_lem_52 G _)

end PolynomialRingsLemmasNs

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem val_eq_lem_158 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem val_le_lem_276 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (h_ne_zero_hyp_608 : l ≠ 0)
    (val_fld_1682 : l ≠ 1) (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (h_le_hyp_8126 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (wittSubspaceDef_1026 T) ≤ max 1 (V.valuation l) := by
  have h := AbelianHeightsNs446.C.abelian_heights_ne_zero_lem_62 E V.ValueGroup V.valuation l h_ne_zero_hyp_608 val_fld_1682 T n hn h_le_hyp_8126 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := val_eq_lem_158 V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem matrix_linear_mem_lem_1608 (V : ValuationSubring E) {l : E} (h_le_hyp_14946 : l ∈ V) (T : (CoreArithmeticNs2748 l).toAffine.Point)
    (hx : wittSubspaceDef_1026 T ∈ V) : AbelianHeightsNs446.V.absDef_186 T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) h_le_hyp_14946))
        (pow_mem hxV 2))) (mul_mem h_le_hyp_14946 hxV)
    have core_arithmetic_eq_lem_15176 := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at core_arithmetic_eq_lem_15176
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 core_arithmetic_eq_lem_15176)

end Int

section Main

theorem artin_galois_finite_lem_44 {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem artin_galois_prop_lem_1720 {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 sqrtNormIntegralDef : Ω} (h : l1 = sqrtNormIntegralDef)
    (h_ne_zero_hyp_608 : sqrtNormIntegralDef ≠ 0) (val_fld_1682 : sqrtNormIntegralDef ≠ 1) (C1 h_step_hyp_9814 : AddSubgroup (CoreArithmeticNs2748 l1).toAffine.Point) [Finite C1]
    (matrix_linear_le_lem_662 : h_step_hyp_9814 ≤ C1) (MatrixLinearNs352 : (CoreArithmeticNs2748 sqrtNormIntegralDef).toAffine.Point) [Finite (AddSubgroup.zmultiples MatrixLinearNs352)]
    (h_step_hyp_34376 : AddSubgroup (CoreArithmeticNs2748 sqrtNormIntegralDef).toAffine.Point) (h_ne_hyp_266 : h_step_hyp_34376 ≤ AddSubgroup.zmultiples MatrixLinearNs352)
    (h_step_hyp_30152 : nat_deg_exists_lem l1 C1 = nat_deg_exists_lem sqrtNormIntegralDef (AddSubgroup.zmultiples MatrixLinearNs352))
    (h_step_hyp_54974 : derivCoeffSumDef l1 C1 = derivCoeffSumDef sqrtNormIntegralDef (AddSubgroup.zmultiples MatrixLinearNs352))
    (hc : Nat.card h_step_hyp_9814 = Nat.card h_step_hyp_34376) :
    CoreArithmeticNs3878 l1 C1 = CoreArithmeticNs3878 sqrtNormIntegralDef (AddSubgroup.zmultiples MatrixLinearNs352) ∧ CoreArithmeticNs3878 l1 h_step_hyp_9814 = CoreArithmeticNs3878 sqrtNormIntegralDef h_step_hyp_34376 := by
  subst h
  have hC := AbelianHeightsNs446.V.core_arithmetic_eq_lem_22216 Ω l1 h_ne_zero_hyp_608 val_fld_1682 C1 (AddSubgroup.zmultiples MatrixLinearNs352) h_step_hyp_30152 h_step_hyp_54974
  subst hC
  exact ⟨rfl, by rw [abelian_heights_eq_of_card_lem_2 MatrixLinearNs352 h_step_hyp_9814 h_step_hyp_34376 matrix_linear_le_lem_662 h_ne_hyp_266 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem combinatorics_graph_eq_zero_lem_388 {l : E} (h_ne_zero_hyp_608 : l ≠ 0) : 2 • absDef_32 l h_ne_zero_hyp_608 = 0 := by
  have hneg : -absDef_32 l h_ne_zero_hyp_608 = absDef_32 l h_ne_zero_hyp_608 := by
    rw [absDef_32, Point.neg_some]
    congr 1
    simp [negY, CoreArithmeticNs2748]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem artin_galois_le_of_mvpoly_poly_lem_14 {l : E} (hl : Transcendental F l) (T : (CoreArithmeticNs2748 l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (val_fld_4070 : 0 < N) (val_fld_2864 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, wittSubspaceDef_1026 T, AbelianHeightsNs446.V.absDef_186 T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, derivCoeffSumDef l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have h_ne_zero_hyp_608 := artin_galois_ne_zero_lem_386 hl
  have val_fld_1682 := artin_galois_exists_lem_930 hl
  set C := AddSubgroup.zmultiples T with h_step_hyp_33144
  have h_step_hyp_44056 : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, val_fld_4070, h_step_hyp_44056⟩).finite_zmultiples
  have h_step_hyp_31030 : nat_deg_exists_lem l C = N := by rw [nat_deg_exists_lem, Nat.card_zmultiples, hN]
  obtain ⟨G2, val_fld_4718, has_deriv_eq_lem_62, matrix_linear_eq_lem_4296⟩ := hG 2 (by decide)
  obtain ⟨ArtinGaloisNs2546, val_fld_4290, h_poly_hyp_102, h_log_le_hyp_782⟩ := hG 3 (by decide)
  obtain ⟨ArtinGaloisNs678, val_fld_2790, h_eq_hyp_7690, h_val_hyp_28⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := finrank_tot_deg_le_of_mvpoly_poly_lem hl G2 val_fld_4718 _ matrix_linear_eq_lem_4296
  obtain ⟨-, h_step_hyp_44570⟩ := finrank_tot_deg_le_of_mvpoly_poly_lem hl ArtinGaloisNs2546 val_fld_4290 _ h_log_le_hyp_782
  obtain ⟨-, h_step_hyp_63382⟩ := finrank_tot_deg_le_of_mvpoly_poly_lem hl ArtinGaloisNs678 val_fld_2790 _ h_val_hyp_28
  set IsCoreArithmeticExistsPred90 : IntermediateField F⟮l⟯ E := F⟮l⟯⟮derivCoeffSumDef l C 2⟯ ⊔ F⟮l⟯⟮derivCoeffSumDef l C 3⟯ ⊔ F⟮l⟯⟮derivCoeffSumDef l C 4⟯ with h_step_hyp_10432
  have hδ : Module.finrank F⟮l⟯ IsCoreArithmeticExistsPred90 ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans has_deriv_eq_lem_62) (h_step_hyp_44570.trans h_poly_hyp_102)) (h_step_hyp_63382.trans h_eq_hyp_7690)
      _ = M ^ 3 := by ring
  have h_mem_hyp_512 : l ∈ IsCoreArithmeticExistsPred90 := by
    have := IsCoreArithmeticExistsPred90.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_mem_hyp_3602 : ∀ i, derivCoeffSumDef l C i ∈ IsCoreArithmeticExistsPred90 := by
    intro i
    fin_cases i
    · simpa [derivCoeffSumDef] using h_mem_hyp_512
    · simp only [derivCoeffSumDef, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) h_mem_hyp_512) (sub_mem h_mem_hyp_512 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮derivCoeffSumDef l C 2⟯ ≤ IsCoreArithmeticExistsPred90) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮derivCoeffSumDef l C 3⟯ ≤ IsCoreArithmeticExistsPred90) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮derivCoeffSumDef l C 4⟯ ≤ IsCoreArithmeticExistsPred90) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → wittSubspaceDef_1026 T ∈ V := by
    intro V hF h_le_hyp_14946
    have h := val_le_lem_276 V hF h_ne_zero_hyp_608 val_fld_1682 T N val_fld_4070 h_step_hyp_44056 val_fld_2864
    rw [max_eq_left ((V.valuation_le_one_iff l).2 h_le_hyp_14946)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (wittSubspaceDef_1026 T) := (polynomial_rings_prop_lem_1192 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (AbelianHeightsNs446.V.absDef_186 T) :=
    (polynomial_rings_prop_lem_1192 fun V hF h_le_hyp_14946 => matrix_linear_mem_lem_1608 V h_le_hyp_14946 T (hxV V hF h_le_hyp_14946)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({wittSubspaceDef_1026 T, AbelianHeightsNs446.V.absDef_186 T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({wittSubspaceDef_1026 T, AbelianHeightsNs446.V.absDef_186 T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, h_eq_hyp_8246, hw, h_lt_hyp_888⟩ := convex_measure_lt_lem_242 hl hfin
  obtain ⟨z, hz⟩ := matrix_linear_eq_lem_10 (w := w) h_ne_zero_hyp_608
  have h_step_hyp_21172 : 0 < z := by rw [hz] at h_lt_hyp_888; exact_mod_cast h_lt_hyp_888
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg h_step_hyp_21172.le]
  have h_lt_hyp_2196 : 0 < wl := by omega
  obtain ⟨e, he0, zmodDef_48, π, h_step_hyp_30932, nat_deg_lt_fld_2, hπ⟩ := ideal_le_of_prime_lem hw hwl h_lt_hyp_2196 IsCoreArithmeticExistsPred90
  have hdesc : ∀ C0 : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point, C0 ≤ C →
      ∀ i, (CoreArithmeticNs3878 l C).coeff i ∈ IsCoreArithmeticExistsPred90 ∧ (CoreArithmeticNs3878 l C0).coeff i ∈ IsCoreArithmeticExistsPred90 := by
    intro C0 val_fld_5594 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let h_step_hyp_56268 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      IsCoreArithmeticExistsPred90.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨h_step_hyp_16270, h_inj_hyp_116, h_step_hyp_48948⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) val_fld_5594
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ h_step_hyp_56268.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ IsCoreArithmeticExistsPred90 := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ h_step_hyp_56268 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup h_step_hyp_56268, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, h_step_hyp_48096⟩ := (IntermediateField.mem_map IsCoreArithmeticExistsPred90).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using h_step_hyp_48096)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ h_step_hyp_56268.fixingSubgroup →
        ((CoreArithmeticNs3878 l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (CoreArithmeticNs3878 l C).map ι ∧
        ((CoreArithmeticNs3878 l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (CoreArithmeticNs3878 l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ IsCoreArithmeticExistsPred90, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map IsCoreArithmeticExistsPred90).2 ⟨z, hz, rfl⟩)
      obtain ⟨h_mem_hyp_2170, h_inj_hyp_160, h_step_hyp_19732⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have h_step_hyp_41104 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l h_mem_hyp_512
      have h_ne_zero_hyp_1498 : ι l ≠ 0 := (map_ne_zero ι).2 h_ne_zero_hyp_608
      have h_ne_hyp_234 : ι l ≠ 1 := fun h => val_fld_1682 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map h_step_hyp_16270) := artin_galois_finite_lem_44 C h_step_hyp_16270
      haveI : Finite ((C.map h_step_hyp_16270).map h_mem_hyp_2170) := artin_galois_finite_lem_44 _ h_mem_hyp_2170
      haveI : Finite (C0.map h_step_hyp_16270) := artin_galois_finite_lem_44 C0 h_step_hyp_16270
      haveI : Finite ((C0.map h_step_hyp_16270).map h_mem_hyp_2170) := artin_galois_finite_lem_44 _ h_mem_hyp_2170
      have h_subset_hyp_54 : C.map h_step_hyp_16270 = AddSubgroup.zmultiples (h_step_hyp_16270 T) := AddMonoidHom.map_zmultiples h_step_hyp_16270 T
      haveI : Finite (AddSubgroup.zmultiples (h_step_hyp_16270 T)) := h_subset_hyp_54 ▸ artin_galois_finite_lem_44 C h_step_hyp_16270
      have h_step_hyp_30152 : nat_deg_exists_lem ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_step_hyp_16270).map h_mem_hyp_2170) =
          nat_deg_exists_lem (ι l) (AddSubgroup.zmultiples (h_step_hyp_16270 T)) := by
        rw [artin_galois_iff_lem_626 _ _ h_mem_hyp_2170 h_inj_hyp_160, h_subset_hyp_54]
      have h_step_hyp_54974 : derivCoeffSumDef ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_step_hyp_16270).map h_mem_hyp_2170) =
          derivCoeffSumDef (ι l) (AddSubgroup.zmultiples (h_step_hyp_16270 T)) := by
        funext i
        rw [abelian_heights_eq_of_inj_lem_12 _ _ h_mem_hyp_2170 h_step_hyp_19732 h_inj_hyp_160, ← h_subset_hyp_54, abelian_heights_eq_of_inj_lem_12 _ _ h_step_hyp_16270 h_step_hyp_48948 h_inj_hyp_116]
        exact hfix _ (h_mem_hyp_3602 i)
      have hcard : Nat.card ((C0.map h_step_hyp_16270).map h_mem_hyp_2170) = Nat.card (C0.map h_step_hyp_16270) :=
        AddSubgroup.card_map_of_injective h_inj_hyp_160
      obtain ⟨h1, h2⟩ := artin_galois_prop_lem_1720 h_step_hyp_41104 h_ne_zero_hyp_1498 h_ne_hyp_234 ((C.map h_step_hyp_16270).map h_mem_hyp_2170) ((C0.map h_step_hyp_16270).map h_mem_hyp_2170)
        (AddSubgroup.map_mono (AddSubgroup.map_mono val_fld_5594)) (h_step_hyp_16270 T) (C0.map h_step_hyp_16270)
        (h_subset_hyp_54 ▸ AddSubgroup.map_mono val_fld_5594) h_step_hyp_30152 h_step_hyp_54974 hcard
      rw [← h_subset_hyp_54, abelian_heights_eq_of_inj_lem_14 _ _ h_mem_hyp_2170 h_step_hyp_19732 h_inj_hyp_160, abelian_heights_eq_of_inj_lem_14 _ _ h_step_hyp_16270 h_step_hyp_48948 h_inj_hyp_116] at h1
      rw [abelian_heights_eq_of_inj_lem_14 _ _ h_mem_hyp_2170 h_step_hyp_19732 h_inj_hyp_160, abelian_heights_eq_of_inj_lem_14 _ _ h_step_hyp_16270 h_step_hyp_48948 h_inj_hyp_116] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have h_step_hyp_8546 : w (2 * (nat_deg_exists_lem l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 val_fld_4070.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [h_step_hyp_31030]; exact this
  obtain ⟨C0, val_fld_5594, h_step_hyp_17648, hNe⟩ := AbelianHeightsNs446.C.core_arithmetic_eq_lem_19328 E w l h_ne_zero_hyp_608 val_fld_1682 C IsCoreArithmeticExistsPred90.toSubfield e wl h_step_hyp_8546 hwl
    h_lt_hyp_2196 h_mem_hyp_512 (fun i => (hdesc ⊥ bot_le i).1) zmodDef_48
  have h_le_hyp_12100 : C0 ≤ C := fun T' hT' => ((val_fld_5594 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) h_le_hyp_12100
  set γ := AbelianHeightsNs446.V.artinGaloisDef_1432 l C0
  have h_mem_hyp_154 : γ ∈ IsCoreArithmeticExistsPred90 := AbelianHeightsNs446.C.abelian_heights_eq_lem_350 E l h_ne_zero_hyp_608 val_fld_1682 C0 h_step_hyp_17648 IsCoreArithmeticExistsPred90.toSubfield h_mem_hyp_512
    (fun i => (hdesc C0 h_le_hyp_12100 i).2)
  have h_step_hyp_36414 : w γ = nat_deg_exists_lem l C0 • w l := AbelianHeightsNs446.C.abelian_heights_mem_lem_98 E w l h_ne_zero_hyp_608 val_fld_1682 C0
    (fun T' hT' => ((val_fld_5594 T').1 hT'.1).2.resolve_left hT'.2)
  have h_step_hyp_60370 : w γ = (((nat_deg_exists_lem l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [h_step_hyp_36414, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have h_le_hyp_8336 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h_step_hyp_60370; exact WithTop.top_ne_coe h_step_hyp_60370
  have h_step_hyp_29266 : γ = _ := AbelianHeightsNs446.C.combinatorics_graph_eq_lem_4370 E l h_ne_zero_hyp_608 val_fld_1682 C0 h_step_hyp_17648
  have h_eq_hyp_2502 : ∀ T' ∈ abelianHeightsDef_522 l C0, T' + absDef_32 l h_ne_zero_hyp_608 ≠ 0 ∧ (2 * N) • (T' + absDef_32 l h_ne_zero_hyp_608) = 0 := by
    intro T' hT'
    have h_step_hyp_16328 : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_le_hyp_12100 hT'.1)
      rw [smul_comm, h_step_hyp_44056, smul_zero]
    refine ⟨fun h => h_step_hyp_17648 ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, h_step_hyp_16328, smul_zero, zero_add, mul_comm, ← smul_smul, combinatorics_graph_eq_zero_lem_388, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine polynomial_rings_prop_lem_1192 fun V hF h_le_hyp_14946 => ?_
    have hxs : ∀ T' ∈ abelianHeightsDef_522 l C0, wittSubspaceDef_1026 (T' + absDef_32 l h_ne_zero_hyp_608) ∈ V := by
      intro T' hT'
      have h := val_le_lem_276 V hF h_ne_zero_hyp_608 val_fld_1682 _ (2 * N) hN2 (h_eq_hyp_2502 T' hT').2 (h_eq_hyp_2502 T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 h_le_hyp_14946)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [h_step_hyp_29266]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_le_hyp_14946) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 l ∈ V := by simpa [polynomial_rings_le_lem_2] using neg_mem (add_mem (one_mem V) h_le_hyp_14946)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) matrix_linear_eq_lem_2406) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine polynomial_rings_prop_lem_1192 fun V hF h_step_hyp_5212 => ?_
    have h_lin_indep_hyp_134 := (V.valuation_le_one_iff _).2 h_step_hyp_5212
    have mvpoly_poly_tot_deg_le_lem_206 : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h_ne_zero_hyp_608, map_one]
    have hxs : ∀ T' ∈ abelianHeightsDef_522 l C0, wittSubspaceDef_1026 (T' + absDef_32 l h_ne_zero_hyp_608) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := val_le_lem_276 V hF h_ne_zero_hyp_608 val_fld_1682 _ (2 * N) hN2 (h_eq_hyp_2502 T' hT').2 (h_eq_hyp_2502 T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (wittSubspaceDef_1026 (T' + absDef_32 l h_ne_zero_hyp_608)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', mvpoly_poly_tot_deg_le_lem_206]
          · rw [max_eq_left h', one_mul]; exact h_lin_indep_hyp_134
    have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 l * l⁻¹ ∈ V := by
      have : polynomial_rings_le_lem_2 l * l⁻¹ = -(l⁻¹ + 1) := by rw [polynomial_rings_le_lem_2]; field_simp
      rw [this]; exact neg_mem (add_mem h_step_hyp_5212 (one_mem V))
    have h_step_hyp_31564 := abelian_heights_eq_lem_1686 l C0
    have e2 : l⁻¹ ^ 2 * γ = (nat_deg_exists_lem l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ abelianHeightsDef_522 l C0,
        (2 * (polynomial_rings_le_lem_2 l * l⁻¹) * (wittSubspaceDef_1026 (T' + absDef_32 l h_ne_zero_hyp_608) * l⁻¹) + 3 * (wittSubspaceDef_1026 (T' + absDef_32 l h_ne_zero_hyp_608) * l⁻¹) ^ 2) := by
      rw [h_step_hyp_29266, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_step_hyp_5212) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) matrix_linear_eq_lem_2406) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := artin_galois_le_of_val_lem hl hw hwl h_lt_hyp_2196 γ h_le_hyp_8336 hint hint' (nat_deg_exists_lem l C0) h_step_hyp_60370
  have artin_galois_exists_of_submodule_matrix_lem : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ IsCoreArithmeticExistsPred90 := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := IsCoreArithmeticExistsPred90) ⟨γ, h_mem_hyp_154⟩
    rwa [IntermediateField.minpoly_eq] at this
  have h_val_hyp_170 := finrank_le_lem_18 hw hwl h_lt_hyp_2196 IsCoreArithmeticExistsPred90 e he0 zmodDef_48 π h_step_hyp_30932 nat_deg_lt_fld_2 hπ
  set δ := Module.finrank F⟮l⟯ IsCoreArithmeticExistsPred90
  have hα' : nat_deg_exists_lem l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = nat_deg_exists_lem l C * e := by rw [h_step_hyp_31030]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end AbelianHeightsNs446.L.ArtinGaloisNs2578
