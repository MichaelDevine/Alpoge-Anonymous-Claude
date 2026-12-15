import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.MatrixLinear.PMatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2644MatrixLinearEq
set_option autoImplicit false

namespace MatrixLinearNs2554.P.MatrixLinearNs2644
end MatrixLinearNs2554.P.MatrixLinearNs2644
namespace CoreArithmeticNs1970.P.MatrixLinearNs2644
open MatrixLinearNs2554 MatrixLinearNs2554.P.MatrixLinearNs2644
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm Set
open Matrix hiding map map_injective
open Fintype (card)
open PolynomialRingsNs1172.B.PolynomialRingsNs1214 (core_arithmetic_eq_lem_22754)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436 PolynomialRingsNs1172.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (ArtinGaloisNs1316 M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ polyIdealPrimeDef Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → ArtinGaloisNs1316 M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (MatrixLinearNs1854.polynomial_rings_mem_of_mvpoly_poly_lem I _).1 (convex_measure_mem_lem_12 ((MatrixLinearNs1854.mvpoly_poly_eq_lem_888 I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show MatrixLinearNs1854.coeff_eq_lem_6 φ _ = _ from map_sum (AddMonoidHom.mk' _ (MatrixLinearNs1854.mvpoly_poly_eq_lem_1564 φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, MatrixLinearNs1854.polynomial_rings_eq_of_mvpoly_poly_lem_972, MatrixLinearNs1854.mvpoly_poly_coeff_lt_lem_32]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (matrix_linear_eq_of_mvpoly_poly_lem_12 (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem polynomial_rings_eq_lem_7108 [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : valDef_34 O (s ∘ e) = valDef_34 O s := by
  rw [valDef_34, valDef_34, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem coeff_eq_lem_550 [Algebra Ω L] {M e : ℕ} {P : ArtinGaloisNs1316 M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = abelianHeightsDef_16 (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (matrixLinearDef_1116 h).imp fun α u x => by
  rw [← matrix_linear_eq_lem_13092]; exact congrArg (aeval x) u.symm
theorem IsPolynomialRingsExistsPred10 [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : MatrixLinearNs1610 Ω v (g + e) (abelianHeightsDef_16 (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold abelianHeightsDef_16
  refine tot_deg_sum_prod_mem_lem (s := Finset.univ) fun μ => MatrixLinearNs1610.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(mvpoly_poly_tot_deg_mem_lem (s := Finset.univ) fun l => tot_deg_sum_mem_lem (v := v) (.inr (s l)) (μ l)).up e.le, matrix_linear_eq_lem_7164]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem polynomial_rings_eq_lem_2280 (h : AlgOfSize g y a) : ComplexAnalyticNs58 ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem (i : AlgebraicIndependent ℚ y) (h : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := polynomial_rings_eq_lem_2280 h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem matrix_linear_le_lem_842 (h : B.ConvexMeasureNs1988 g y v) (l : g ≤ g') : MatrixLinearNs2412 ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (polynomial_rings_eq_lem_2280 (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem lin_indep_exists_lem (h : B.ConvexMeasureNs1988 g y v) (l : g ≤ g') (e : ι ≃ τ) : B.ConvexMeasureNs1988 g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (core_arithmetic_eq_lem_22754 (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.PolynomialRingsNs568.mvpoly_poly_eq_lem_512 l u.2.1, u.2.2⟩⟩
theorem mvpoly_poly_iff_lem_60 (al : ArtinGaloisStruct436) (h : MatrixLinearNs2412 ℚ g y v) (l : 1 ≤ g) (p : MatrixLinearNs1610 ℚ v g a) : ComplexAnalyticNs58 ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : ArtinGaloisStruct436) (h : B.ConvexMeasureNs1988 (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, MatrixLinearNs1610 ℚ v (T n m) (s i)) : MatrixLinearNs2412 ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 (k := n) (x := m) le_rfl)
  ⟨h.1, core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 (le_self_add.trans h.2.1) c), fun i => (mvpoly_poly_iff_lem_60 al (matrix_linear_le_lem_842 h le_rfl) absDef_12 (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.CoreArithmeticNs1970.P.gen (al : ArtinGaloisStruct436) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (ke : IsFinrankLePred12) : PolynomialRingsNs1888 := by
  classical
  rintro M κ δ k j G U D R hk polynomial_rings_le_lem_1506 m hm ⟨A, w, le, polynomial_rings_le_lem_1686, co, sl, sum_exists_of_lin_indep_lem⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, core_arithmetic_le_lem_5742⟩, x0, tb, xa, sp⟩ := R.matrix_linear_nonempty_lem_12 m
  have matrix_linear_ne_zero_lem_760 := (core_arithmetic_le_lem_3080 50 j).trans hm
  have m0 : 65536 ≤ m := (core_arithmetic_le_lem_6122 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have h_le_hyp_2324 : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have mvpolyPolyMvpolyDef_202 : v ∘ primeDef_258 R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ primeDef_258 R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.lin_indep_exists_lem.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (mvpoly_poly_exists_of_ideal_prime_lem R.lin_indep_exists_lem.1 (R.lin_indep_exists_lem.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have matrix_eq_lem_2552 : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.ConvexMeasureNs1988 (T 3 m) (v ∘ primeDef_258 R m) v := ⟨ty.1, polynomial_rings_le_lem_990 (card_sum_eq_lem_42 abelian_heights_eq_lem_562 (card_le_lem_316 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562)) (card_sum_eq_lem_42 abelian_heights_eq_lem_562 (card_le_lem_316 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.PolynomialRingsNs568.mvpoly_poly_eq_lem_512 (core_arithmetic_le_lem_5026 3 matrix_linear_ne_zero_lem_760) u.2.1, u.2.2⟩) (show AlgOfSize j _ (v l) from l.rec (fun l => core_arithmetic_eq_lem_22754 (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.lin_indep_exists_lem.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => core_arithmetic_eq_lem_22754 _ (Option.map_injective (matrix_eq_lem_2552 p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have coeffSumDef_6 := (isTranscendenceBasis_equiv S).2 ty
  choose CoreArithmeticNs1746 hD using fun a => MatrixLinearNs1854.polynomial_rings_eq_lem_6832 coeffSumDef_6 fun b => if a = b then 1 else 0
  have cr : SchemesCurvesNs954 ℚ CoreArithmeticNs1746 (v ∘ primeDef_258 R m ∘ S) := ⟨coeffSumDef_6, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have IsMvpolyPolyMvpolyLePred2 : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine matrix_linear_eq_lem_3576 (k := ℚ) (β := R.β ∘ R.S) (mvpoly_poly_exists_of_ideal_prime_lem ?_ (xa i l))
    convert ty.1.comp _ (matrix_eq_lem_2552 i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, MatrixLinearNs718 R.Ω fun i l => P a l i := fun a i => (polynomialRingsDef_528 tb.1 i).imp fun K h => ⟨fun i' u l => mvpoly_poly_supp_le_lem_98 (fun l => h.1 i' u _ (IsMvpolyPolyMvpolyLePred2 i' l)) _,
    matrix_linear_prop_of_mvpoly_poly_lem_16 R.hom R.dim K (R.polynomial_rings_eq_lem_2166 K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => coeff_eq_lem_550 (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = abelianHeightsDef_16 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (abelianHeightsDef_16 · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have polynomial_rings_eq_lem_3520 : ∀ a l i, MatrixLinearNs1610 ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := MatrixLinearNs1610 ℚ v _)
    ((IsPolynomialRingsExistsPred10 (c1 a l) (Prod.mk i)).up (polynomial_rings_le_lem_990 (j := 0) absDef_12 (absDef_12 (by have := a.2; omega))))
  have tensorKronecker : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, MatrixLinearNs1610 ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (matrix_linear_le_lem_842 R.lin_indep_exists_lem (core_arithmetic_le_lem_5026 _ matrix_linear_ne_zero_lem_760)) (fun a => by rw [← mvpolyPolyMvpolyDef_202]; exact val al (lin_indep_exists_lem F (core_arithmetic_le_lem_3260 (by omega) le_rfl) (.refl _)) (core_arithmetic_le_lem_1264 h) (p a)) e
    choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using wittMvpolyPolyDef_84
    obtain rfl := funext core_arithmetic_exists_lem_182
    exact ⟨q, fun l => core_arithmetic_le_lem_1264 ((witt_subspace_eq_lem_336 l).trans (core_arithmetic_le_lem_6424 le_rfl)), u1, core_arithmetic_eq_lem_20322⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := sum_eq_of_mvpoly_poly_lem_84 (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (tensorKronecker (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (card_le_lem_306 (abelian_heights_eq_lem_562 ((mvpoly_poly_tot_deg_exists_lem_18 1).trans le_self_add))) (fun _ => Option.rec (((tot_deg_sum_mem_lem (v := v) (.inr (i₀, u.1)) 1).mul (polynomial_rings_eq_lem_3520 0 u.2 i₀)).up
        (core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_990 (j := 1) absDef_12 le_rfl))) fun l => (matrix_linear_eq_lem_7164.core_arithmetic_prop_lem_12 (polynomial_rings_eq_lem_3520 1 l i₀)).up (core_arithmetic_le_lem_3260 (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, MatrixLinearNs1610 ℚ v (T 2 m) (t a J) := fun a J => (mvpoly_poly_tot_deg_mem_lem fun i => polynomial_rings_eq_lem_3520 a _ i).up (by simpa using polynomial_rings_le_lem_4 (j := 1) (a := m) absDef_12 le_rfl)
  have wittSubspaceDef_836 : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 CoreArithmeticNs1746 (η * ∑ K, C₀ J K • t a K) (δ ^ m) (valDef_34 · (matrix_linear_le_lem_32 R (w a) m v)) := fun a => (sum_exists_of_lin_indep_lem a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n CoreArithmeticNs1746 _ x cr ⟨x1, core_arithmetic_le_lem_5742⟩ fun i => (S i).rec (motive := fun s => v (primeDef_258 R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => wittSubspaceDef_836 _ _⟩
  choose C₀ C1 η h_norm_le_hyp_56 h_norm_le_hyp_86 h_le_hyp_8664 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := card_le_lem_316 (card_le_lem_306 abelian_heights_eq_lem_562) (card_le_lem_778 abelian_heights_eq_lem_562 abelian_heights_eq_lem_562)
  have matrix_linear_mem_lem_2754 : ∀ a, w a ≤ T 3 m := fun a => (polynomial_rings_le_lem_1686 a).trans (polynomial_rings_le_lem_4 absDef_12 (polynomial_rings_le_lem_990 (polynomial_rings_le_lem_990 absDef_12 absDef_12) absDef_12))
  have fs : ∀ a, MatrixLinearNs2412 ℚ (T (4 * m + 7 + 9) m) ((v ∘ primeDef_258 R m) ∘ S) (matrix_linear_le_lem_32 R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (lin_indep_exists_lem F (core_arithmetic_le_lem_3260 (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (core_arithmetic_le_lem_1264 cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (matrix_linear_le_lem_32 R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (matrix_linear_prop_lem_484 R (n := m) (by omega) (by omega) le_rfl le_rfl (matrix_linear_mem_lem_2754 a) _).1, (aeval_map_algebraMap ℚ _ _).trans (mvpoly_poly_le_lem_16 R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (IsCoreArithmeticEqPred2 (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (polynomial_rings_eq_lem_3886 ℚ L n CoreArithmeticNs1746 _ cr _ _ _ v _ (matrix_linear_le_lem_842 (lin_indep_exists_lem F le_rfl S) (core_arithmetic_le_lem_3260 (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (matrix_linear_mem_lem_1142 R.top (mul_mem (h_norm_le_hyp_56 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        mvpoly_poly_supp_le_lem_98 (wittSubspaceDef_836 i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [polynomial_rings_eq_lem_7108] using h_le_hyp_8664 a J)⟩).imp fun _ h => ⟨fun o => core_arithmetic_le_lem_1264 ((h.1 o).trans (polynomial_rings_le_lem_990 (core_arithmetic_le_lem_6424 le_rfl) (core_arithmetic_le_lem_6424 le_rfl))), h.2⟩
  obtain ⟨π, h_step_hyp_35446, h_eq_hyp_8246, h_eq_hyp_3556⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have convexMeasureDef_830 : card (Fin m → Fin (A.r a)) ≤ T 2 m := card_le_lem_778 abelian_heights_eq_lem_562 (abelian_heights_eq_lem_562 ((mvpoly_poly_tot_deg_exists_lem_18 a).trans le_self_add))
    matrix_linear_prop_lem_1924 (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).sum_iff_lem_44 (C1 a) (mul_ne_zero h_eq_hyp_8246 (h_norm_le_hyp_86 a)) (fun J => (h_eq_hyp_3556 a J).trans (mul_assoc _ _ _).symm) (tensorKronecker _ .id (card_le_lem_316 convexMeasureDef_830 convexMeasureDef_830)
      fun J l => (lin_indep_matrix_det_exists_lem_2 (fun K => ⟨_, h_step_hyp_35446 (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (polynomial_rings_le_lem_990 le_rfl (core_arithmetic_le_lem_3260 (by omega) le_rfl)))
  choose B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using hC
  exact ⟨{
    L := L, v := v, n := n, CoreArithmeticNs1746 := CoreArithmeticNs1746, S := S, mvpolyPolySuppDef_10 := cr, lin_indep_exists_lem := lin_indep_exists_lem F (core_arithmetic_le_lem_3260 (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, polynomial_rings_le_lem_1686 := polynomial_rings_le_lem_1686, c := c, P := P, hP := hP, i₀ := i₀, IsCoreArithmeticExistsPred526 := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (mvpoly_poly_tot_deg_exists_lem_18 a)
    prop_fld_1984 := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).core_arithmetic_prop_lem_12 (Fin.castLE_injective (mvpoly_poly_tot_deg_exists_lem_18 a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (polynomial_rings_eq_lem_4406 a))
    ne := Option.rec h_eq_hyp_8246 fun s => (h_eq_hyp_3556 _ _).trans_ne (mul_ne_zero h_eq_hyp_8246 (mul_ne_zero (h_norm_le_hyp_86 _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).sum_iff_lem_44 _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using polynomial_rings_eq_lem_3516 a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (core_arithmetic_le_lem_5026 _ hm), d1, mvpoly_poly_eq_lem_1986, fun o => core_arithmetic_le_lem_1264 (h_step_hyp_35446 o)⟩
    reg := fun a J => by rw [h_eq_hyp_3556, mul_div_cancel_left₀ _ h_eq_hyp_8246]; exact h_le_hyp_8664 a J }⟩

end
end CoreArithmeticNs1970.P.MatrixLinearNs2644
