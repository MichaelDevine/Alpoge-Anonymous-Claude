import Proofs.PolynomialRings.TMatrixDetSum
import Proofs.ArtinGalois.PolynomialRingsNs1370ComplexAnalyticNs108

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs2890.K ArtinGaloisNs2890.T
open PolynomialRingsNs (ArtinGaloisStruct462 PolynomialRingsNs232)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem tensor_liouville_eventually_lem_36 (g : ℕ → GL (Fin 3) ArtinGaloisStruct462) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (G.1 *ᵥ y) = (g n).1 *ᵥ suppCoeffDef n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (G *ᵥ y) = (g n).1 *ᵥ suppCoeffDef n y :=
    ⟨of fun i j => artinGaloisDef_1108 ArtinGaloisStruct462 fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => polynomial_rings_eventually_lem_76
      (f := ∑ j, (fun n => (g n).1 i j) * IsMvpolyPolyCoeffEventuallyPred (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show artinGaloisDef_1108 ArtinGaloisStruct462 (IsMvpolyPolyCoeffEventuallyPred (y j)) = y j from polynomial_rings_eventually_lem_26 _]; rfl) (map_sum (artinGaloisDef_1108 ArtinGaloisStruct462) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => polynomial_rings_iff_lem_360.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (suppCoeffDef n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem tensor_liouville_eq_lem_656 (den : ArtinGaloisNs2840.MvpolyPolyStruct118) (convex_measure_exists_lem_240 : ArtinGaloisNs2840.IsAnalyticExistsPred8) (matrix_linear_eq_zero_of_norm_lem_2 : IsSuppCoeffTotDegExistsPred) : IsPolynomialRingsEqPred1096 := fun δ S f h_step_hyp_48996 A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := tensor_liouville_eventually_lem_36 fun n => (S.d n).g
  have p : MatrixLinearProductsNs (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).matrix_linear_le_lem_14, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (f.matrix_linear_exists_lem_20^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (suppCoeffDef n y) := fun a y => by
    filter_upwards [h_step_hyp_48996.pow a, eventually_all.2 fun i => S.artin_galois_iff_of_mvpoly_poly_lem_68 y ((f.pow a).F i)] with n u v
    rw [← f.abs_eq_lem_822, ← u]
    exact funext v
  obtain ⟨G, mvpolyPolyAbsDef_50, h_mem_hyp_3874, p1, p2⟩ : ∃ G : MatrixLinearNs70 Q 2, PolynomialRingsNs232 G ∧ ArtinGaloisNs2840.ArtinGaloisNs846 (coreArithmeticDef_20 (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.matrix_linear_exists_lem_20 y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, CoreArithmeticNs3954, G2⟩, p1, p2⟩ := polynomial_rings_exists_of_prime_lem_16 (g := g) den convex_measure_exists_lem_240 (artin_galois_eq_lem_8740 p) f (S.two.trans_eq h_step_hyp_48996.1.symm)
      (fun y a b matrixLinearDef_184 e i j => (artin_galois_iff_lem_428 p).2 (ComplexAnalyticNs108.core_arithmetic_eq_lem_300 p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, matrixLinearDef_184, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).matrix_linear_le_lem_14))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (PolynomialRingsNs232.tot_deg_eq_lem_24 (CoreArithmeticNs3954.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 CoreArithmeticNs3954.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := artin_galois_eq_lem_2738 p (z := fun α : G.support => G.coeff α) fun α => h_mem_hyp_3874 α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in convexMeasureDef_686, eval ((S.d n).g.1 *ᵥ suppCoeffDef n y) (val_mem_lem n G) = 0 := fun y =>
    artin_galois_eq_zero_of_mvpoly_poly_lem_94.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := polynomial_rings_eventually_lem_46 (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (val_mem_lem n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (val_mem_lem n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (val_mem_lem n G)) a.2).symm.trans a.1
  have sub := polynomial_rings_eventually_lem_46 (p := fun n y => eval y (S.sum_iff_lem n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (val_mem_lem n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.mvpoly_poly_iff_lem_6.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in convexMeasureDef_686, ∃ t : ArtinGaloisStruct14 ArtinGaloisStruct462 1, t ≠ 0 ∧ complexAnalyticDef t ≤ (S.d n).τ ∧
      IsMvpolyPolyCoeffEventuallyPred (algebraMap S.PolynomialRingsStruct14 Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.sum_iff_lem n A)) ∧
      IsMvpolyPolyCoeffEventuallyPred (algebraMap S.PolynomialRingsStruct14 Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.sum_iff_lem n B)) := fun z hz => by
    filter_upwards [hz, S.artin_galois_iff_of_mvpoly_poly_lem_68 (fun i => (z (.inl i) : Q)) A, S.artin_galois_iff_of_mvpoly_poly_lem_68 (fun i => (z (.inl i) : Q)) B, S.artin_galois_eventually_lem_76 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show suppCoeffDef n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← matrix_linear_eq_lem_13820] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (ArtinGaloisNs2890.X.log_height_finrank_le_lem_64 _ _).trans_le t1,
      (congrArg (IsMvpolyPolyCoeffEventuallyPred · n) (S.mvpoly_poly_eventually_lem _ A)).trans a, (congrArg (IsMvpolyPolyCoeffEventuallyPred · n) (S.mvpoly_poly_eventually_lem _ B)).trans b⟩
  obtain ⟨c, hc⟩ := matrix_linear_eq_zero_of_norm_lem_2 δ G.totalDegree S.two
  have i := PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  have k := PolynomialRingsNs1260.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).poly_coeff_mem_of_mvpoly_lem
  refine Subfield.mem_comap.2 ((artin_galois_iff_lem_428 S.artin_galois_iff_lem_874).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.PolynomialRingsStruct14 Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.PolynomialRingsStruct14 Q (eval (z ∘ .inl) B) = core_arithmetic_le_lem_5742 at e1 ⊢
  generalize algebraMap S.PolynomialRingsStruct14 Q (eval (z' ∘ .inl) A) = core_arithmetic_le_lem_5916 at e2 ⊢
  generalize algebraMap S.PolynomialRingsStruct14 Q (eval (z' ∘ .inl) B) = core_arithmetic_le_lem_306 at e2 ⊢
  filter_upwards [e1, e2, polynomial_rings_eventually_lem_48 (x1 * core_arithmetic_le_lem_306) (core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916), polynomial_rings_eventually_lem_20 x1 core_arithmetic_le_lem_306, polynomial_rings_eventually_lem_20 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916, inv, sub, hc',
    mvpoly_poly_coeff_eventually_lem_4 (τ := Fin 3) (K := ArtinGaloisStruct462), mvpoly_poly_eventually_lem_28 mvpolyPolyAbsDef_50, tot_deg_eventually_of_mvpoly_poly_lem G, polynomial_rings_eventually_lem_32 c, S.artin_galois_eventually_lem_76 0 G.totalDegree, S.matrix_linear_eq_of_matrix_lem_680 A B]
    with n e1 e2 r1 r2 matrix_linear_le_lem_238 inv sub hc' co matrixMatrixDef_222 dq cn lv matrixLinearDef_184
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, polynomial_rings_le_lem_1128⟩ := e2
  obtain ⟨h_le_hyp_8912, PolynomialRingsNs994⟩ := (S.d n).one
  rw [r1, r2, matrix_linear_le_lem_238, a1, a2, a3, polynomial_rings_le_lem_1128]
  refine (polynomial_rings_le_lem_296 (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.artin_galois_iff_lem_698 hA.1.2 n).aeval _ (S.card_abs_prod_le_lem n 0).hom.1)
    ((S.artin_galois_iff_lem_698 (dg ▸ hB.1.2) n).aeval _ (S.card_abs_prod_le_lem n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.core_arithmetic_eq_of_matrix_lem_476 n 0) 0 r matrixMatrixDef_222 dq.le inv
      (le_trans (le_of_eq_of_le (congrArg complexAnalyticDef (funext fun α => co G α)) (ArtinGaloisNs2890.X.artin_galois_le_lem_502 (fun α : (val_mem_lem n G).support =>
        (⟨α, mem_support_iff.2 (weighted_homog_supp_coeff_ne_zero_lem (mem_support_iff.1 α.2))⟩ : G.support)) (suppCoeffDef n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [matrixLinearDef_184, map_mul, Function.iterate_zero_apply, ← tot_deg_eq_lem_8, ← tot_deg_eq_lem_8]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).matrix_linear_le_lem_14
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have CoreArithmeticNs2152 : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have MatrixLinearNs766 : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem tensor_liouville_eq_lem_510 : IsPolynomialRingsEqPred142 := fun _ => tensor_liouville_eq_lem_656

end ArtinGaloisNs2890.PolynomialRingsNs1370
