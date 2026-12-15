import Proofs.MatrixLinear.WittSubspaceNs178ConvexMeasureNs736
import Proofs.CoreArithmetic.WittSubspaceNs178CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578)
open ArtinGaloisNs2270 (IsIdealAbsExistsPred IsAbelianHeightsLePred24 tensorPower core_arithmetic_le_lem_90 linear_recurrence_eq_zero_of_submodule_matrix_lem_4)
variable {F : ℕ → ℕ}

theorem complex_analytic_prop_lem_56 (g : PolynomialRingsNs712 F) (dec : CoreArithmeticNs3728 F) {D : PolynomialRingsNs280} {R : ℕ} (sd : ArtinGaloisNs818 D R) : ∃ (m : ℕ) (E : Fin m → PolynomialRingsNs280) (π : _) (ι : _), ArtinGaloisNs78 D E π ι ∧
    ∀ j, ArtinGaloisNs818 (E j) (A 2 (F R)) ∧ MatrixLinearNs1734 (F R) (π j) ∧ MatrixLinearNs1734 (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 using a
  have s := matrix_linear_eq_lem_12628 sd (abs_eq_lem_1510 g R)
  refine ⟨m, fun j => CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (artinGaloisDef_8 (polynomial_rings_le_lem_1056 j) mvpoly_poly_coeff_le_lem_62), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(polynomial_rings_le_lem_1056 j).1, fun y u =>
    (CombinatoricsGraphNs1064.P.norm_mem_lem _).ge (artinGaloisDef_8 (polynomial_rings_le_lem_1056 j) u)⟩, polynomial_rings_exists_lem_148, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (MatrixLinearNs1676.MatrixLinearNs2118.matrix_linear_eq_of_matrix_lem_776 _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1, (matrix_linear_eq_lem_12628 (a1 j) (matrix_linear_le_lem_576 2 _)).2.1,
        matrix_linear_eq_lem_1092 s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, polynomial_rings_le_lem_1128 j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((mvpolyPolySumDef (E j)).2.2.2.2 _ (artinGaloisDef_8 (polynomial_rings_le_lem_1056 j) mvpoly_poly_coeff_le_lem_62)).2.2.1 _ mvpoly_poly_coeff_le_lem_62
  rw [k, show submoduleMatrixMatrixDef_2 (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : PolynomialRingsNs280} {m : ℕ} {E : Fin m → PolynomialRingsNs280} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (g : PolynomialRingsNs712 F) (c : ArtinGaloisNs78 D E π ι) (sd : ArtinGaloisNs818 D B)
  (h : ∀ j, CoreArithmeticNs842 F (E j) (F (F B)) ∧ MatrixLinearNs1734 (F B) (π j) ∧ MatrixLinearNs1734 (F B) (ι j) ∧ (E j).n ≤ F B)
theorem matrix_linear_prop_lem_1302 {R} {x : ∀ j, IsPolynomialRingsEqPred490 (E j).n ℝ} (b : ContainsSpecialLinear R) (l : m ≤ R) (h : ∀ j, IsArtinGaloisEqPred1018 ℝ (A 2 R) (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x j)) :
    IsArtinGaloisEqPred1018 ℝ (A 3 R) (ConvexMeasureNs736 ι x) := fun i => by
  have := core_arithmetic_eq_lem_6146 (f := fun j => (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x j) i.1) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 2) b) (IsIdealAbsExistsPred ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [mono_eq_lem_66, ← Finset.sum_apply] at this
section
include cn tensorKronecker g c sd h
theorem artin_galois_eq_lem_6386 {Γ} (l : ConvexMeasureCellNs8 D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), ConvexMeasureCellNs8 (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ deriv_eq_zero_lem (E j) ∧ (∀ t, s t ∈ PolynomialRingsNs514 (E j) Γ' k) ∧ ∀ f ∈ PolynomialRingsNs514 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (ConvexMeasureNs736 ι (update x j t))) ∈ PolynomialRingsNs514 (E j) Γ' k ∧ f (ConvexMeasureNs736 ι x) = ∑ t ∈ T, f (ConvexMeasureNs736 ι (update x j t)) * s t (x j) := by
  have b := (matrix_linear_eq_lem_12628 sd (abs_eq_lem_1510 g B)).1
  obtain ⟨Γ', l', t⟩ := c.idealIdealDef (fun j => core_arithmetic_exists_lem_52 (h j).2.1) (fun j => core_arithmetic_exists_lem_52 (h j).2.2.1) cn tensorKronecker (Nat.factorial_pos _) l j
  have d := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b (j := 0) le_rfl
  replace l' := core_arithmetic_le_lem_1238 l' (toF g (core_arithmetic_le_lem_90 b (IsIdealAbsExistsPred (abs_eq_lem_1510 g B)) (tensorPower b (core_arithmetic_le_lem_90 b (IsAbelianHeightsLePred24 b (by omega)) (core_arithmetic_le_lem_90 b d d))
    (tensorPower b (IsIdealAbsExistsPred (h j).2.2.2) (IsAbelianHeightsLePred24 b (by omega))))))
  obtain ⟨T, s, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := threeSiteGhzOrWittVar (PolynomialRingsNs514 (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => matrix_linear_eq_lem_2540.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, matrix_linear_le_lem_2088, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using matrix_linear_lt_lem_352 _ (t k f p x q) _ (q j)⟩⟩
theorem matrix_linear_le_lem_2422 {Γ k n} {f : _ → Fin n → ℂ} (l : ConvexMeasureCellNs8 D Γ B) (p : ∀ i, CoreArithmeticStepNs2 D Γ 1 k (f · i)) (q : MatrixLinearNs1928 D f) :
    n ≤ IsCombinatoricsGraphLePred60 F B * (k + 1) ^ deriv_eq_zero_lem D := by
  choose Γ' T s _ t1 t2 _ matrix_linear_lt_lem_352 using artin_galois_eq_lem_6386 cn tensorKronecker g c sd h l k
  have b := matrix_linear_eq_lem_12628 sd ((abs_eq_lem_1510 g B).trans ((abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (ConvexMeasureNs736 ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ PolynomialRingsNs514 D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (matrix_linear_eq_lem_2540.1 (p i))
      have := sum_eq_zero_of_mvpoly_poly_lem_30 t1 (f := fun x => (∑ i, a i • (f · i)) (ConvexMeasureNs736 ι x)) (fun j x u v => (matrix_linear_lt_lem_352 j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => artinGaloisDef_8 (c.h j) y.2
      simpa [show ConvexMeasureNs736 ι (fun j => submoduleMatrixMatrixDef_2 (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (core_arithmetic_le_lem_6682 g (tensorPower b.1 (j := 0) le_rfl (c.combinatorics_graph_le_lem_680.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.mvpoly_poly_deriv_eq_lem_36)
theorem matrix_linear_eq_zero_lem_42 {Γ k f} (a : k ≤ B) (l : ConvexMeasureCellNs8 D Γ B) (p : CoreArithmeticStepNs2 D Γ 1 k f) (q : ∀ y, CoreArithmeticNs782 D (IsCombinatoricsGraphLePred60 F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ matrix_linear_lt_lem_352 using artin_galois_eq_lem_6386 cn tensorKronecker g c sd h l k
  have e := (abs_eq_lem_1510 g (F B)).trans (abs_eq_lem_1510 g _)
  have b := matrix_linear_eq_lem_12628 sd ((abs_eq_lem_1510 g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine sum_eq_zero_of_mvpoly_poly_lem_30 (X := fun j => (E j).X) (T := fun j => {t | CoreArithmeticNs782 (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (ConvexMeasureNs736 ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.polynomial_rings_eq_lem_898 fun j => (u j).1, core_arithmetic_le_lem_6262 (matrix_linear_prop_lem_1302 b.1 (c.combinatorics_graph_le_lem_680.trans b.2.1.1) fun j =>
      matrix_linear_eq_lem_1092 b.1 ((h j).2.2.2.trans e) (core_arithmetic_le_of_matrix_lem_48 (h j).2.2.1 e) (u j).2) (core_arithmetic_le_lem_6682 g (j := 3) le_rfl)⟩) _ fun j => artinGaloisDef_8 (c.h j) hy
  simpa only [update_eq_self] using (h j).1.core_arithmetic_eq_lem_9302 _ le_rfl _ k (a.trans ((abs_eq_lem_1510 g B).trans (abs_eq_lem_1510 g _))) _ (t0 j)
    (matrix_linear_eq_lem_2540.2 (matrix_linear_lt_lem_352 j f (matrix_linear_eq_lem_2540.1 p) x u).1) v _ (u j)
theorem matrix_linear_exists_lem_82 (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270) (fg : MatrixLinearNs1676.IsNormExistsPred60) (sr : ∀ j, CoreArithmeticNs886 F (E j) (F (F B))) {M} (lv : ConvexMeasureSitesNs M B) :
    ∃ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ k r u, PolynomialRingsNs1532 (r := r) (IsCombinatoricsGraphLePred60 F) D B Γ k u := by
  have b := (matrix_linear_eq_lem_12628 sd (abs_eq_lem_1510 g B)).1
  have hd := fun j => core_arithmetic_exists_lem_52 (h j).2.1
  have hd' := fun j => core_arithmetic_exists_lem_52 (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have MatrixLinearNs996 := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := core_arithmetic_le_lem_90 b d1 d1
  have WittSubspaceWeightNs10 : M * (d * d) ≤ A 3 (F B) := core_arithmetic_le_lem_90 b (IsIdealAbsExistsPred (lv.2.2.trans (abs_eq_lem_1510 g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos MatrixLinearNs996 (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (core_arithmetic_le_lem_90 b WittSubspaceWeightNs10 (ArtinGaloisNs2270.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have matrix_linear_eq_lem_9940 := (abs_eq_lem_1510 g B).trans ((abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _))
  have polynomial_rings_eq_lem_3516 := matrix_linear_eq_lem_12628 sd matrix_linear_eq_lem_9940
  have abelian_heights_eq_lem_2914 : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.combinatorics_graph_le_lem_680.trans polynomial_rings_eq_lem_3516.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).polynomial_rings_iff_lem_218.2.1
  have val_fld_1812 : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := tensorPower polynomial_rings_eq_lem_3516.1 (j := 0) le_rfl abelian_heights_eq_lem_2914
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans val_fld_1812
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).polynomial_rings_iff_lem_218.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => core_arithmetic_ne_zero_lem_516 mvpolyPolyIdealDef_138 (s j).polynomial_rings_iff_lem_218.2 (artinGaloisDef_8 (c.h j) hy)
  have primeDef_258 := fun j => IsArtinGaloisLtPred2 (S := CombinatoricsGraphNs618 (π j)) (K := D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d))) (fun γ t => (c.deriv_norm_integral_le_lem_2 hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨core_arithmetic_le_lem_6248 lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d)) ⊓ ⨅ j, polynomialRingsDef_2 (CombinatoricsGraphNs618 (π j)) (D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d))) (Γ j)) (IsCombinatoricsGraphLePred60 F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (tensorPower b WittSubspaceWeightNs10 (tensorPower b (j := 2) (IsIdealAbsExistsPred (sd.2.1.1.trans (abs_eq_lem_1510 g B))) (IsAbelianHeightsLePred24 b (by omega))))
    refine core_arithmetic_le_lem_1238 (matrix_linear_prop_lem_2062 (Y := A 1 (F (F (F B)))) inf_le_left ?_ MatrixLinearNs996 (lv.2.1.mul_right _))
      (core_arithmetic_le_lem_6682 g (j := 2) (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_3516.1 le_rfl (IsIdealAbsExistsPred (t.trans (abs_eq_lem_1510 g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (primeDef_258 j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (primeDef_258 j).2.trans (s j).sz.1.2.2).trans val_fld_1812)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      tensorPower polynomial_rings_eq_lem_3516.1 (IsIdealAbsExistsPred (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (tensorPower polynomial_rings_eq_lem_3516.1 le_rfl (IsIdealAbsExistsPred abelian_heights_eq_lem_2914))
  refine ⟨_, inf_le_left.trans (core_arithmetic_le_lem_6248 (dvd_mul_right _ _)), K, _, fun y => mkPlacedTensor a (fun j => u j (submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) ∘ e,
    ⟨v1, core_arithmetic_le_lem_6682 g (j := 4) (ArtinGaloisNs2270.ad polynomial_rings_eq_lem_3516.1 (ArtinGaloisNs2270.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => matrix_linear_eq_lem_2540.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have matrix_linear_le_lem_2088 := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨abs_eq_lem_1044 (c.h j) p.1, core_arithmetic_le_lem_6262 (matrix_linear_eq_lem_1092 (b.trans t1)
      (sd.2.1.1.trans (t.trans (abs_eq_lem_1510 g _))) (core_arithmetic_le_of_matrix_lem_48 (h j).2.1 t1) (core_arithmetic_le_lem_6262 p.2 (abs_eq_lem_1510 g _))) (toF g (j := 2) le_rfl)⟩
    have b' : ContainsSpecialLinear (F (F (F B'))) := polynomial_rings_eq_lem_3516.1.trans matrix_linear_le_lem_2088
    refine ⟨fun v => core_arithmetic_ne_zero_lem_66 n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← prod_ne_zero_lem_34 (w := fun j i => z j * u j (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) i) fun _ _ => rfl]
    exact matrix_linear_le_lem_554 (prod_prop_of_card_lem (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) b')) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (abelian_heights_eq_lem_2914.trans matrix_linear_le_lem_2088))) fun j => prod_prop_of_card_lem (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (mono_le_lem_88 1 matrix_linear_le_lem_2088))) fun _ => matrix_linear_le_lem_554 (w j _) (matrix_linear_le_lem_576 1 _)) (core_arithmetic_le_lem_6682 g (j := 3) (by rw [mono_eq_lem_66, mono_eq_lem_66]))
  · exact CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).prod_mem (t := Finset.univ) fun j _ => (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).prod_mem (t := Finset.univ) fun t _ =>
      matrix_linear_mem_lem_1300 (c.h j) (c.b j) (matrix_linear_eq_lem_2540.1 ((s j).polynomial_rings_iff_lem_218.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, mkPlacedTensor, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => diff_on_diff_norm_iff_lem.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.prod_eq_lem_448 t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact prod_ne_zero_lem_34 (fun j i => (congrArg (u j · i) (matrix_linear_eq_lem_9546 (t2 j) y).symm).trans
      ((matrix_linear_eq_lem_2540.1 ((s j).polynomial_rings_iff_lem_218.1 i)).2 _ (t1 j) _ (artinGaloisDef_8 (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 using artin_galois_eq_lem_6386 cn tensorKronecker g c sd h (Γ := D.core_arithmetic_eq_of_matrix_lem_476 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => abs_le_of_matrix_lem_4 ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).polynomial_rings_iff_lem_218.2.1 (s i).polynomial_rings_iff_lem_218.1 (s i).polynomial_rings_iff_lem_218.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact matrix_linear_eq_lem_2540.2 (matrix_linear_le_lem_2088 i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (ConvexMeasureNs736 ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (measurableDef_6 t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (ConvexMeasureNs736 ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (ConvexMeasureNs736 ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => artinGaloisDef_8 (c.h i) hy)).trans ?_⟩
    · rw [(matrix_linear_lt_lem_352 i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact card_norm_prod_le_lem_4 (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (artinGaloisDef_8 (c.h j) hy) _ (artinGaloisDef_8 (c.h j) hy')
    (matrix_linear_ne_zero_lem_464 a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => diff_on_diff_norm_iff_lem.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (ConvexMeasureNs736 ι) (funext t2))).trans (c.matrix_linear_eq_lem_5134 (la v) w hy).symm⟩
end
include cn tensorKronecker g in
theorem card_prod_le_lem_40 (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270) (fg : MatrixLinearNs1676.IsNormExistsPred60) : IsArtinGaloisExistsPred568 F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := complex_analytic_prop_lem_56 g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (core_arithmetic_le_of_matrix_lem_48 (h j).2.1 (g.mono b))
    (And.intro (core_arithmetic_le_of_matrix_lem_48 (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => matrix_linear_le_lem_2422 cn tensorKronecker g c (matrix_linear_eq_lem_12628 sd b) (k B b), fun B b _ _ a _ => matrix_linear_eq_zero_lem_42 cn tensorKronecker g c (matrix_linear_eq_lem_12628 sd b) (k B b) a,
    fun B b M v => core_arithmetic_le_lem_6114 ((red D B (matrix_linear_eq_lem_12628 sd b)).2.2 M v.1 v.2.2) (polynomial_rings_le_lem_860 g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => matrix_linear_exists_lem_82 cn tensorKronecker g c (matrix_linear_eq_lem_12628 sd b) (k B b) mvpolyPolyIdealDef_138 fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end PureShimuraBounds.PolynomialRingsNs1402.WittSubspaceNs178
