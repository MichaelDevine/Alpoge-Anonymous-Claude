import Proofs.MatrixLinear.MatrixLinearNs2142MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L MixedShimura.MatrixLinearNs2142 CoreArithmeticNs3622
open OptimalSubvarieties (linearRecurrenceDef artin_galois_mem_lem_1100 toC IsTensorLiouvilleExistsPred10 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMatrixAbsExistsPred6 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ g _ _ 𝔲 e => ∀ U : MatrixLinearNs1520 _, ∀ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ matrix_det_eq_lem_2 ℂ x ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 _ ℚ))) → ∃ l, ArtinGaloisNs1668 l (e.σ μ₁) ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ l.1 ∧
    submoduleAbsDef l (e.σ μ₁) = e.σ '' {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | μ - μ₁ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 _ ℚ))}

namespace ArtinGaloisJoinNs
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ ν : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
  {P : Matrix (Fin B.CoreArithmeticNs3580.n) (Fin n) ℚ} {U : MatrixLinearNs1520 n}

def Z : MatrixLinearNs1520 n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem matrix_linear_mem_lem_1122 (x y : IsPolynomialRingsEqPred490 n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.matrix_linear_le_of_matrix_lem_2 x).1
  obtain ⟨-, c', q⟩ := (e.matrix_linear_le_of_matrix_lem_2 y).1
  rw [(e.matrix_linear_le_of_matrix_lem_2 x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem matrix_linear_le_lem_1842 : D.u ≤ Z e := fun s h => by
  have := matrix_linear_mem_lem_1122 e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem matrix_linear_exists_lem_1424 (φ : ℂ →ₗ[ℚ] ℚ) (μ : IsPolynomialRingsEqPred490 n ℂ) (x : IsPolynomialRingsEqPred490 n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ matrix_det_eq_lem_2 ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.submodule_mem_lem_92]
  exact funext fun i => matrix_linear_eq_lem_10848 φ _ x

variable (a : CoreArithmeticStruct268)
include a
theorem matrix_linear_mem_lem_650 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (m' : ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : μ - ν ∈ core_arithmetic_le_lem (Z e) := convex_measure_iff_lem_52.2 fun φ j => by
  have k : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (2 * I) • artinGaloisDef_132 e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, linear_recurrence_eq_lem_500⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • artinGaloisDef_132 e.ρ μ = _ from linear_recurrence_eq_lem_500.symm]
    exact (((a.l.val_fld_5166 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : artinGaloisDef_132 e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← matrix_eq_lem_1026]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ matrix_det_eq_lem_2 ℂ x ∈ core_arithmetic_le_lem U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : artin_galois_mem_lem_1100 (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : MatrixLinearNs1520 n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, v₀, S₀, complexAnalyticDef_128⟩ := complex_analytic_eq_of_exp_lem e a (U := N) ⟨m, (convex_measure_iff_lem_52 (U := N)).2 fun φ x u => matrix_linear_exists_lem_1424 φ μ x ▸ convex_measure_iff_lem_52.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.val_fld_388 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.matrix_linear_le_of_matrix_lem_2 d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (matrix_linear_eq_lem_12902 a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.val_fld_388 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = linearRecurrenceDef 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = linearRecurrenceDef 0 0 (v + t • v) (S + t • (OptimalSubvarieties.matrixLinearDef_962 v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (abelianHeightsDef_260 x u)), by simp only [mulVec_add, mulVec_smul, matrix_linear_eq_zero_lem_596, complexAnalyticDef_38, sum_eq_zero_lem_176]; simp, by
      rw [map_add, map_smul, (e.matrix_linear_le_of_matrix_lem_2 w).2.2, q, complexAnalyticDef_128, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [MatrixLinearNs2372.PolynomialRingsNs660]) (by simp [MatrixLinearNs2372.PolynomialRingsNs660]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := st (-1) _ h v S q
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := st (-2⁻¹) x x1 _ _ core_arithmetic_le_lem_5916
  refine ⟨y, core_arithmetic_le_lem_1694, h_val_hyp_172.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans core_arithmetic_le_lem_5742⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.matrixLinearDef_962 v₀ 0 = 0 by simp [OptimalSubvarieties.matrixLinearDef_962], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem abs_le_lem_1740 {m : ℕ} (x y : IsPolynomialRingsEqPred490 m ℝ) : mvpoly_poly_eq_lem_10 (x - y) = mvpoly_poly_eq_lem_10 x - mvpoly_poly_eq_lem_10 y := funext fun i => ofReal_sub _ _

theorem abs_mem_lem_130 (p : ∀ x, B.ρ (P *ᵥ x) = artin_galois_mem_lem_1100 (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ matrix_det_eq_lem_2 ℂ x ∈ core_arithmetic_le_lem U) (z : U ≤ Z e) :
    ArtinGaloisNs1668 (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ) ∧ submoduleAbsDef (e.IsSubmoduleAbsExistsPred58 U) (e.σ μ) = e.σ '' {ν ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ν - μ ∈ core_arithmetic_le_lem U} := by
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_mem_lem_918 e a p m
  have h1 : ∀ ν ∈ core_arithmetic_le_lem U, artinGaloisDef_132 e.ρ ν ∈ OptimalSubvarieties.core_arithmetic_le_lem (e.IsSubmoduleAbsExistsPred58 U).1 := fun ν u =>
    (OptimalSubvarieties.ConvexMeasureNs386.supp_iff_lem_4 (U := (e.IsSubmoduleAbsExistsPred58 U).1.toSubmodule)).2 fun φ => by
      rw [matrix_eq_lem_1026]; exact (matrix_linear_iff_lem_1090 e s).2 ⟨_, convex_measure_iff_lem_52.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ core_arithmetic_le_lem U, mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ ν ∈ core_arithmetic_le_lem (e.IsSubmoduleAbsExistsPred58 U).2 := fun ν u => convex_measure_iff_lem_52.2 fun φ => by
    rw [matrix_linear_eq_zero_lem_1356]; exact (submodule_mem_lem_358 e p).ge ⟨_, convex_measure_iff_lem_52.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.IsMatrixLinearLePred x ∈ B.E.X := fun k => (B.card_prod_le_lem_40.2.1 _ _).2 ⟨B.sum_prod_eq_lem_184.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (matrix_linear_iff_lem_1090 e s).1 h; k ▸ (e.matrix_linear_le_of_matrix_lem_2 x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (matrix_linear_iff_lem_1090 e s).1 h
    rw [linear_recurrence_eq_lem_486, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (matrix_linear_eq_lem_4660 _ x).symm, ← matrix_linear_eq_lem_1758]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [submodule_mem_lem_358 e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_5920 e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (submodule_mem_lem_358 e p).le h
    rw [← LT.A.artin_galois_iff_lem_40, matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_400, linear_recurrence_eq_lem_500, matrix_linear_eq_zero_lem_1314, smul_mulVec, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 ((H e P).mulVecLin x)) = mvpolyPolyMvpolyDef_106 ℂ (H e P) *ᵥ matrix_det_eq_lem_2 ℂ x from
      (funext fun i => ofReal_ratCast _).trans (matrix_linear_eq_of_matrix_lem_546 _ x).symm, ← matrix_linear_eq_lem_11554 e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (Submodule.span_le (p := (core_arithmetic_le_lem U).map (artinGaloisDef_132 e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (matrix_linear_iff_lem_1090 e s).1 k
      exact ⟨_, matrix_linear_mem_lem_932 u, matrix_linear_eq_lem_4660 _ x⟩) ((OptimalSubvarieties.core_arithmetic_le_lem _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := artin_galois_iff_lem_156 _ (submodule_mem_lem_358 e p ▸ (core_arithmetic_le_lem _).smul_mem I⁻¹ (LT.A.artin_galois_iff_lem_40.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at core_arithmetic_eq_lem_20322 y2
    rw [sub_eq_iff_eq_add, linear_recurrence_eq_lem_486, ← smul_add, ← map_add] at core_arithmetic_eq_lem_20322
    rw [abs_le_lem_1740, sub_eq_iff_eq_add, linear_recurrence_eq_lem_500, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (convex_measure_lt_lem_390 e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, matrix_linear_eq_lem_12938⟩ := submodule_le_lem_38 (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((core_arithmetic_le_lem U ⊓ LinearMap.ker (artinGaloisDef_132 e.ρ)).map (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin).comap (mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨matrix_linear_mem_lem_932 b, (matrix_linear_eq_lem_4660 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (matrix_linear_eq_of_matrix_lem_546 _ d').trans (q ▸ (matrix_linear_eq_of_matrix_lem_546 _ d).symm)⟩)
      (convex_measure_iff_lem_52.2 fun φ => ⟨convex_measure_iff_lem_52.1 (sub_mem u1 core_arithmetic_le_lem_1694) φ, (matrix_linear_eq_zero_lem_1356 φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((submodule_eq_lem_2 e a p h.1.1 core_arithmetic_eq_lem_20322).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.card_prod_le_lem_40.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ c = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ _ from matrix_linear_eq_lem_12938, ← mulVec_sub]; congr 1; abel)),
      core_arithmetic_eq_lem_20322.trans (congrArg _ (show _ = artinGaloisDef_132 e.ρ _ by rw [map_sub, show artinGaloisDef_132 e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := matrix_linear_mem_lem_918 e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [mvpolyPolyDef_950, linear_recurrence_eq_lem_486, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.artin_galois_iff_lem_40, abs_le_lem_1740, core_arithmetic_eq_lem_9840, linear_recurrence_eq_lem_500, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem matrix_linear_eq_lem_8620 : IsMatrixAbsExistsPred6 := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := matrix_exists_lem_12 e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, matrix_linear_mem_lem_1122 e x y⟩
  obtain ⟨h1, h2⟩ := abs_mem_lem_130 e a p s' m (fun x b => convex_measure_iff_lem_52.2 fun φ =>
    ⟨(convex_measure_iff_lem_52 (U := U)).1 (t x b.1) φ, by rw [matrix_linear_exists_lem_1424]; exact matrix_linear_mem_lem_1122 e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (convex_measure_iff_lem_52 (U := U)).2 fun φ => (convex_measure_iff_lem_52.1 h φ).1,
      fun h => convex_measure_iff_lem_52.2 fun φ => ⟨(convex_measure_iff_lem_52 (U := U)).1 h φ, convex_measure_iff_lem_52.1 (matrix_linear_mem_lem_650 e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.IsMatrixSumEqPred2.2 A).1 h
  exact (matrix_linear_iff_lem_1090 e s').2 ⟨x, ⟨u b, matrix_linear_le_lem_1842 e b⟩, rfl⟩
end ArtinGaloisJoinNs
end MixedShimura
