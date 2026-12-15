import Proofs.MatrixLinear.BMatrixLinearNs2262

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14.B
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 MvPolynomial PureShimura.ConvexMeasureNs1604
open PureShimura.PolynomialRingsNs2190 (matrix_linear_eq_of_mvpoly_poly_lem_112)
open PureShimura.TensorLiouvilleNs16.T (inv_mem')
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 matrixMatrixDef_106 coeff_deg_sum_mem_lem CoreArithmeticNs226 CoreArithmeticNs812 IsArtinGaloisExistsPred334 AbelianHeightsNs314 IsMultiplicativeSpectrumPoint convex_measure_le_lem_54)
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LinearRecurrenceNs6} {m : T.MatrixLinearNs1644} {x x' : T.X}
  {γ : matrixLinearDef_768 D'.n} {d M N a j p w : ℕ} {A : Subgroup T.G} {κ : Type} {v : CoreArithmeticNs226 p} {i : Fin (C.r 3)} {y y' : IsPolynomialRingsEqPred490 D'.n ℝ} {F : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ}

theorem polynomialRingsDef_1212 {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ] [Algebra S ℂ] [IsScalarTower R S ℂ] [Finite κ]
    {P : MvPolynomial (Fin a → κ) R} (h : P.IsHomogeneous j) : ∃ Q : MvPolynomial κ S, Q.IsHomogeneous (a * j) ∧
      ∀ (θ : κ → ℂ) s ξ, (∀ I, ξ I = s * ∏ l, θ (I l)) → aeval ξ P = aeval θ Q * s ^ j :=
  ⟨_, h.aeval _ (combinatorics_graph_prop_lem_2 S), fun θ s ξ e => by
    rw [show ξ = _ from _root_.funext fun I => (e I).trans (mul_comm _ _), matrix_linear_eq_of_mvpoly_poly_lem_112 h]
    exact congrArg (· * _) (((comp_aeval_apply _ ((aeval θ).restrictScalars R) P).trans (by simp)).symm)⟩
theorem val_sum_lt_lem_10 (k : γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (N * p ^ j)) : γ ∈ convex_measure_le_lem_54 v D' N j := ⟨MatrixLinearNs806.core_arithmetic_le_lem_6248 (Dvd.intro _ rfl) k, fun ξ q _ i => by
  choose c e using core_arithmetic_mem_lem_1012 k i
  refine ⟨∑ l, ((N * c l : ℤ) : ℂ) * ξ l, sum_mem fun l _ => mul_mem (intCast_mem v.V _) (q l), ?_⟩
  rw [Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1 - 1) i l = (γ.1 - 1) i l by by_cases z : i = l <;> simp [z], e]; push_cast; ring⟩
theorem core_arithmetic_eq_lem_14992 {i'} (c : CoreArithmeticNs812 v C i' y) (u : v.V.valuation (C.θ 3 y i / C.θ 3 y i') = 1) : CoreArithmeticNs812 v C i y := by
  have e := fun l => (div_div_div_cancel_right₀ c.2.1 (C.θ 3 y l) (C.θ 3 y i)).symm.trans (div_eq_mul_inv _ _)
  exact ⟨c.1, (div_ne_zero_iff.1 (core_arithmetic_ne_zero_lem_16 u)).1, fun l => e l ▸ mul_mem (c.2.2.1 l) (inv_mem' _ u.not_lt), c.2.2.2.imp fun _ =>
    And.imp_right fun q l r => by rw [e, map_mul, map_inv₀, q l r, u, inv_one, one_mul]⟩
theorem matrix_linear_eq_lem_13756 (p0 : 0 < N) (t : 3 ∣ N) (IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 v C N i F) (k : γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N) (q : y ∈ D'.X) (n : C.θ 3 y i ≠ 0) : F (arithmeticAction γ y) = F y := by
  have q' : arithmeticAction γ y ∈ D'.X := core_arithmetic_eq_lem_4192 γ y ▸ (core_arithmetic_exists_lem_732 k).choose_spec.2.1.2 y q
  obtain ⟨s, s0, e⟩ := ((C.base N p0 t).1.sep y q _ q').2 ⟨γ, k, rfl⟩
  obtain ⟨r, abelianHeightsDef_526, e'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y q _ q').2 ⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 t k, rfl⟩
  obtain ⟨l, P, Q, a, b, c, f⟩ := IsMvpolyPolyCardExistsPred10.2 y q n
  have := f _ q' (by simp [e', abelianHeightsDef_526, n])
  rw [e, show s • C.θ N y = _ from _root_.funext fun _ => mul_comm _ _, ← aeval_eq_eval, matrix_linear_eq_of_mvpoly_poly_lem_112 a, matrix_linear_eq_of_mvpoly_poly_lem_112 b, aeval_eq_eval, ← f y q n,
    ← mul_assoc] at this
  exact mul_right_cancel₀ c (mul_right_cancel₀ (pow_ne_zero _ s0) this)
variable (o α)
theorem matrix_abs_exists_lem_16 (N) : ∃ A, ConvexMeasureCellNs8 o α N A := ⟨⟨⟨⟨{g | ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * o.mat g = matrixMatrixDef_106 γ.1 * α}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
  ⟨_, mul_mem a c, matrix_eq_lem_592 b d⟩⟩, 1, one_mem _, matrix_linear_iff_lem_766⟩, fun ⟨_, a, b⟩ => ⟨_, inv_mem a, matrix_eq_lem_2332 b⟩⟩, fun _ => Iff.rfl⟩
def IsPolynomialRingsIffPred26 (S : Set (matrixLinearDef_768 D'.n)) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ S, α * o.mat g = matrixMatrixDef_106 γ.1 * α
variable (C)
def CoreArithmeticNs1748 : Prop := ∀ N A, 0 < N → 3 ∣ N → ConvexMeasureCellNs8 o α N A → ∃ (a w : ℕ) (b : (Fin (a + 1) → Fin (C.r N)) → T.R),
  (∀ I, T.PolynomialRingsNs64 (w + 1) (b I) ∧ b I ∈ T.polynomial_rings_exists_lem A) ∧ (∀ x, MatrixLinearNs2262 (fun I => T.ev x (b I)) (C.θ N (IsConvexMeasureExistsPred2 o α x))) ∧
    ∀ j, ∀ f ∈ T.polynomial_rings_exists_lem A, T.PolynomialRingsNs64 ((w + 1) * j) f → ∃ P : MvPolynomial _ AlgebraicNumbers, P.IsHomogeneous j ∧ f = aeval b P
structure CoreArithmeticNs782 (m : T.MatrixLinearNs1644) (v : CoreArithmeticNs226 p) (w : ℕ) (b : (Fin (a + 1) → Fin (C.r 3)) → T.R) : Prop where
  hk : ∃ d, ArtinGaloisNs3002 D D' d α
  mvpolyPolyDef_720 : CoreArithmeticNs1748 o α C
  tac_step_4 : SchemesCurvesNs.ArtinGaloisNs636 m v.V p
  dg : ∀ I, T.PolynomialRingsNs64 (w + 1) (b I) ∧ b I ∈ m.A v.V ⊤
  vr : ∀ x, MatrixLinearNs2262 (fun I => T.ev x (b I)) (C.θ 3 (IsConvexMeasureExistsPred2 o α x))
  un : ∀ x, m.ArtinGaloisNs1088 v.V x → ∃ I, v.V.valuation (T.ev x (b I)) = 1
  polynomial_rings_eq_lem_4404 : ∀ x, (∃ t : ℂˣ, m.ArtinGaloisNs1088 v.V (t • x)) ↔ IsArtinGaloisExistsPred334 v C (IsConvexMeasureExistsPred2 o α x)
variable {o α C}
theorem polynomial_rings_lt_lem_64 (l : ConvexMeasureCellNs8 o α N A) : IsPolynomialRingsIffPred26 o α (convex_measure_le_lem_54 v D' N 0) A := fun g =>
  (l g).trans (exists_congr fun _ => and_congr_left' ⟨fun k => val_sum_lt_lem_10 (by rwa [pow_zero, mul_one]), And.left⟩)
section
variable (h : ArtinGaloisNs3002 D D' d α) (p0 : 0 < M) (t0 : 3 ∣ M) (is : Is o α C M m)
include h p0 t0 is
theorem combinatorics_graph_ne_zero_lem_314 (mvpolyPolyDef_720 : IsComplexAnalyticExistsPred80) : CoreArithmeticNs1748 o α C := fun N A p t l => by
  obtain ⟨w, wt⟩ := (C.base N p t).1.full
  have := mvpolyPolyDef_720 T D D' o α C M m N w ⟨d, h⟩ p0 t0 is p t wt A l
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 wt.1
  obtain ⟨a, e⟩ := Nat.exists_eq_add_one.2 T.kpos
  rw [e] at this
  obtain ⟨b, s, q, r⟩ := this
  obtain ⟨l, -⟩ := Function.ne_iff.1 ((C.base N p t).1.model.ne _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  exact ⟨a, w, b, fun I => ⟨(q I).1, (q I).2.1⟩, fun x => ⟨s x, ((q fun _ => l).2.2 x).1, fun I => ((q I).2.2 x).2⟩, r⟩
theorem val_iff_lem_386 (V : ValuationSubring ℂ) (x : T.X) : (∃ t : ℂˣ, m.ArtinGaloisNs1088 V (t • x)) ↔ ∃ j, IsConvexMeasureExistsPred2 o α x ∈ D'.X ∧ C.θ M (IsConvexMeasureExistsPred2 o α x) j ≠ 0 ∧
    (∀ l, C.θ M (IsConvexMeasureExistsPred2 o α x) l / C.θ M (IsConvexMeasureExistsPred2 o α x) j ∈ V) ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, V.valuation (C.θ M (IsConvexMeasureExistsPred2 o α x) l / C.θ M (IsConvexMeasureExistsPred2 o α x) j) = 1 := by
  classical
  obtain ⟨a, e, v, cd, ch⟩ := is.prodDef_104
  refine ⟨fun ⟨t, k⟩ => ?_, fun ⟨j, _, n, u, A, k, b⟩ => ?_⟩
  · rw [← convex_measure_eq_lem_1706 t x]
    obtain ⟨j, n, u⟩ := combinatorics_graph_exists_lem_420 V.valuation.toMonoidWithZeroHom ((C.base M p0 t0).1.model.ne _ (artin_galois_mem_lem_414 (o := o) h (t • x)))
    obtain ⟨c, q, r⟩ := (supp_val_iff_lem.1 k).2
    have u' := fun l => (V.valuation_le_one_iff _).1 (u l)
    refine ⟨j, artin_galois_mem_lem_414 h _, n, u', ((ch c).1 q).2.imp fun A => And.imp_right fun s l z => ?_⟩
    obtain ⟨i, s, l, rfl⟩ := s l z
    have := (matrix_linear_eq_of_prod_lem (v _)).eq n (e i)
    rw [e.symm_apply_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)] at this
    exact (val_mem_lem_88 (u' _) (prod_mem fun _ _ => u' _) (val_mem_lem_88 (k.1 _) (mul_mem (u' _) (prod_mem fun _ _ => u' _)) (this ▸ r i s)).2).1
  · have n' := ((matrix_linear_eq_of_prod_lem (v x)).matrix_linear_ne_zero_of_matrix_lem_2 j).2 n
    have z : ∀ I, T.ev ((Units.mk0 _ n')⁻¹ • x) (m.z (e.symm I)) = ∏ l, C.θ M (IsConvexMeasureExistsPred2 o α x) (I l) / C.θ M (IsConvexMeasureExistsPred2 o α x) j := fun I => by
      rw [schemes_curves_eq_lem_1672, (matrix_linear_eq_of_prod_lem (v x)).eq n I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ n']; rfl
    refine ⟨_, supp_val_iff_lem.2 ⟨e.symm.surjective.forall.2 fun I => z I ▸ prod_mem fun _ _ => u _, ∑ l ∈ A, .single (e.symm fun _ => l) 1 +
      .single (e.symm fun _ => j) (m.e - A.card), (ch _).2 ⟨by simp [cd A k, -Finsupp.single_tsub], A, k, fun l q =>
        ⟨e.symm fun _ => l, Finsupp.mem_support_iff.2 fun z => ?_, 0, by simp⟩⟩, fun i s => ?_⟩⟩
    · rw [Finsupp.add_apply, Finsupp.finset_sum_apply, add_eq_zero, Finset.sum_eq_zero_iff] at z
      simpa using z.1 l q
    · rcases Finset.mem_union.1 (Finsupp.support_add s) with s | s
      · obtain ⟨l, q, s⟩ := Finsupp.mem_support_finset_sum _ s
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, map_prod]
        exact Finset.prod_eq_one fun _ _ => b l q
      · simp [Finset.mem_singleton.1 (Finsupp.support_single_subset s), z, n]
end
theorem polynomial_rings_exists_lem_74 (mvpolyPolyDef_720 : IsComplexAnalyticExistsPred80) (h : ArtinGaloisNs3002 D D' d α) (is : Is o α C 3 m) : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → _)), ∀ p (v : CoreArithmeticNs226 p), SchemesCurvesNs.ArtinGaloisNs636 m v.V p →
    CoreArithmeticNs782 o α C m v 0 fun I => m.z (e.symm I) :=
  let ⟨a, e, q, _⟩ := is.prodDef_104
  ⟨a, e, fun _ v tac_step_4 => ⟨⟨d, h⟩, combinatorics_graph_ne_zero_lem_314 h three_pos dvd_rfl is mvpolyPolyDef_720, tac_step_4, fun _ => ⟨m.matrix_linear_mem_lem_1776 _, m.core_arithmetic_mem_lem_880 _ _⟩, fun x => matrix_linear_eq_of_prod_lem (q x),
    fun _ k => e.symm.surjective.exists.1 (val_exists_lem_138 k), val_iff_lem_386 h three_pos dvd_rfl is v.V⟩⟩
namespace CoreArithmeticNs782
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : CoreArithmeticNs782 o α C m v w b)
include c
theorem val_eq_lem_80 (k : m.ArtinGaloisNs1088 v.V x) (q : CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x)) : v.V.valuation (T.ev x (b fun _ => i)) = 1 :=
  let ⟨I, u⟩ := c.un x k
  (val_mem_lem_88 (m.artin_galois_mem_lem_456 k.1 _ (c.dg _).2) (prod_mem fun _ _ => q.2.2.1 _) ((congrArg _ ((c.vr x).eq q.2.1 I)).symm.trans u)).1
theorem val_exists_lem_114 (k : m.ArtinGaloisNs1088 v.V x) : ∃ i, CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x) := (c.polynomial_rings_eq_lem_4404 x).1 ⟨1, (one_smul ℂˣ x).symm ▸ k⟩
theorem artin_galois_ne_zero_of_abs_lem (k : m.ArtinGaloisNs1088 v.V x) (u : v.V.valuation (T.ev x (b fun _ => i)) = 1) : CoreArithmeticNs812 v C i (IsConvexMeasureExistsPred2 o α x) := by
  obtain ⟨l, q⟩ := c.val_exists_lem_114 k
  have := (congrArg _ ((c.vr x).eq q.2.1 fun _ => i)).symm.trans u
  rw [map_mul, c.val_eq_lem_80 k q, one_mul, Fin.prod_const, map_pow] at this
  exact core_arithmetic_eq_lem_14992 q ((pow_eq_one_iff_of_nonneg zero_le a.succ_ne_zero).1 this)
theorem artin_galois_eq_of_fin_place_lem_26 (q : CoreArithmeticNs812 v C i y) : ∃ x, IsConvexMeasureExistsPred2 o α x = y ∧ m.ArtinGaloisNs1088 v.V x :=
  let ⟨x, e⟩ := matrix_linear_exists_lem_1266 c.hk.choose_spec o q.1; let ⟨t, k⟩ := (c.polynomial_rings_eq_lem_4404 x).2 ⟨i, e ▸ q⟩
  ⟨_, (convex_measure_eq_lem_1706 t x).trans e, k⟩
variable (p0 : 0 < N) (t0 : 3 ∣ N)
include p0 t0
theorem polynomial_rings_exists_lem_96 (l : ConvexMeasureCellNs8 o α N A) (le : A ≤ m.Γ) {f n} (k : f ∈ m.B v.V A) (dg : T.PolynomialRingsNs64 ((w + 1) * n) f) :
    ∃ F, AbelianHeightsNs314 v C N i F ∧ ∀ x, F (IsConvexMeasureExistsPred2 o α x) = T.ev x f / T.ev x (b fun _ => i) ^ n := by
  obtain ⟨d, h⟩ := c.hk
  have e := Function.FactorsThrough.extend_apply (f := IsConvexMeasureExistsPred2 o α) (g := fun x => T.ev x f / T.ev x (b fun _ => i) ^ n) (fun x x' q => by
    obtain ⟨s, rfl⟩ := abelian_heights_eq_lem_3002 h q
    simp only [matrix_linear_eq_lem_2862 dg, matrix_linear_eq_lem_2862 (c.dg _).1, mul_pow, pow_mul]
    exact (mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ s.ne_zero))).symm) 0
  refine ⟨_, ⟨fun y q => ?_, fun y q z => ?_⟩, e⟩
  · obtain ⟨x, rfl, r⟩ := c.artin_galois_eq_of_fin_place_lem_26 q
    rw [e, div_eq_mul_inv, ← inv_pow]
    exact mul_mem (val_lt_lem_84 r.1 k) (pow_mem (inv_mem' _ (c.val_eq_lem_80 r q).not_lt) n)
  obtain ⟨a', w', b', -, vr, fl⟩ := c.mvpolyPolyDef_720 N A p0 t0 l
  have u : b (fun _ => i) ∈ SchemesCurvesNs450 A := (m.val_exists_lem_148.1 (m.artin_galois_le_lem_568 le (c.dg _).2)).1
  obtain ⟨P, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := fl ((w + 1) * n) _ ((SchemesCurvesNs450 A).mul_mem (m.val_exists_lem_148.1 k).1 (pow_mem u (n * w'))) (by
    convert zmod_eq_lem_358 dg (tot_deg_le_of_mvpoly_poly_lem_204 (c.dg _).1 _) using 1; ring)
  obtain ⟨Q, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := fl ((w + 1) * n) _ (mul_mem (pow_mem u n) (pow_mem u (n * w'))) (by
    convert zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (c.dg _).1 _) (tot_deg_le_of_mvpoly_poly_lem_204 (c.dg _).1 _) using 1; ring)
  obtain ⟨P', core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := polynomialRingsDef_1212 ℂ core_arithmetic_le_lem_4728
  obtain ⟨Q', prop_fld_68, prop_fld_1064⟩ := polynomialRingsDef_1212 ℂ mvpolyPolyDef_950
  have : ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → eval (C.θ N y) Q' ≠ 0 ∧ _ * eval (C.θ N y) Q' = eval (C.θ N y) P' := fun y q z => by
    obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1266 h o q
    obtain ⟨s, s0, hs⟩ := vr x
    have n0 := pow_ne_zero n (((c.vr x).matrix_linear_ne_zero_of_matrix_lem_2 i).2 z)
    have core_arithmetic_le_lem_5312 := core_arithmetic_le_lem_3792 _ s _ hs
    have h_eq_hyp_8928 := prop_fld_1064 _ s _ hs
    rw [← comp_aeval_apply, aeval_eq_eval] at core_arithmetic_le_lem_5312 h_eq_hyp_8928
    rw [← core_arithmetic_le_lem_2850, map_mul] at core_arithmetic_le_lem_5312
    rw [← core_arithmetic_eq_lem_9840, map_mul, map_pow] at h_eq_hyp_8928
    refine ⟨left_ne_zero_of_mul (h_eq_hyp_8928 ▸ mul_ne_zero n0 (by rw [map_pow, pow_mul]; exact pow_ne_zero _ n0)),
      (congrArg (· * _) (e x)).trans (mul_right_cancel₀ (pow_ne_zero ((w + 1) * n) s0) ?_)⟩
    rw [mul_assoc, ← core_arithmetic_le_lem_5312, ← h_eq_hyp_8928, ← mul_assoc, div_mul_cancel₀ _ n0]
  exact ⟨_, P', Q', core_arithmetic_le_lem_3670, prop_fld_68, (this y q z).1, fun y q z => (this y q z).2⟩
theorem polynomial_rings_eq_lem_74 (IsMvpolyPolyCardExistsPred10 : AbelianHeightsNs314 v C N i F) {S} (l : IsPolynomialRingsIffPred26 o α S A) (inv : ∀ γ ∈ S, ∀ y ∈ D'.X, C.θ 3 y i ≠ 0 → F (arithmeticAction γ y) = F y) :
    CoreArithmeticNs2252 m v.V A (b fun _ => i) fun x => F (IsConvexMeasureExistsPred2 o α x) := by
  obtain ⟨d, h⟩ := c.hk
  obtain ⟨a', -, b', -, vr, -⟩ := c.mvpolyPolyDef_720 N _ p0 t0 (matrix_abs_exists_lem_16 o α N).choose_spec
  refine ⟨⟨(c.dg _).2, _, (c.dg _).1⟩, ⟨_, inferInstance, b', fun x z => ?_⟩, fun s x => by simp [convex_measure_eq_lem_1706], fun g k x z =>
    let ⟨γ, q, r⟩ := (l g).1 k; (congrArg F (prod_exists_lem_38 r x)).trans (inv γ q _ (artin_galois_mem_lem_414 h x) (((c.vr x).matrix_linear_ne_zero_of_matrix_lem_2 i).1 z)),
    fun x k u => IsMvpolyPolyCardExistsPred10.1 _ (c.artin_galois_ne_zero_of_abs_lem k u)⟩
  obtain ⟨n, P, Q, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := IsMvpolyPolyCardExistsPred10.2 _ (artin_galois_mem_lem_414 h x) (((c.vr x).matrix_linear_ne_zero_of_matrix_lem_2 i).1 z)
  obtain ⟨l, convexMeasureDef_642⟩ := Function.ne_iff.1 ((C.base N p0 t0).1.model.ne _ (artin_galois_mem_lem_414 (o := o) h x))
  choose s s0 hs using vr
  have e : ∀ x, ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous n → aeval (fun I => T.ev x (b' I)) (rename (Fin.cons · fun _ => l) P) =
      eval (C.θ N (IsConvexMeasureExistsPred2 o α x)) P * (s x * C.θ N (IsConvexMeasureExistsPred2 o α x) l ^ a') ^ n := fun x P k => by
    rw [aeval_rename, ← aeval_eq_eval, ← matrix_linear_eq_of_mvpoly_poly_lem_112 k]
    exact congrArg (aeval · P) (_root_.funext fun j => (hs x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm]))
  exact ⟨_, _, (e x Q core_arithmetic_le_lem_2850).trans_ne (mul_ne_zero core_arithmetic_le_lem_3670 (pow_ne_zero _ (mul_ne_zero (s0 x) (pow_ne_zero _ convexMeasureDef_642)))), fun x z =>
    Eq.trans (by rw [e x Q core_arithmetic_le_lem_2850, ← mul_assoc, core_arithmetic_le_lem_3792 _ (artin_galois_mem_lem_414 h x) (((c.vr x).matrix_linear_ne_zero_of_matrix_lem_2 i).1 z)]) (e x P core_arithmetic_le_lem_4728).symm⟩
variable (artin_galois_eq_lem_2278 : IsValSumExistsPred) (l : IsPolynomialRingsIffPred26 o α (convex_measure_le_lem_54 v D' N j) A) (le : A ≤ m.Γ) (measurableDef_2 : m.SchemesCurvesNs856 v.V A)
include l
omit t0 in
theorem core_arithmetic_prop_lem_12 : 0 < N * p ^ j ∧ A ∈ T.Op ∧ ∃ B ≤ A, ConvexMeasureCellNs8 o α (N * p ^ j) B :=
  let ⟨B, q⟩ := matrix_abs_exists_lem_16 o α (N * p ^ j)
  have z := Nat.mul_pos p0 (pow_pos c.tac_step_4.1.pos j)
  have s : B ≤ A := fun g k => (l g).2 (((q g).1 k).imp fun _ => And.imp_left val_sum_lt_lem_10)
  ⟨z, (T.up B (matrix_linear_mem_lem_308 c.hk.choose_spec z q)).1 A s, B, s, q⟩
include le
theorem combinatorics_graph_eq_of_coprime_lem_2 (k : m.ArtinGaloisNs1088 v.V x) (k' : m.ArtinGaloisNs1088 v.V x') (q : IsMultiplicativeSpectrumPoint v C N j (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x')) : ∃ s s' : ℂˣ, m.MatrixLinearNs774 v.V A (s • x) (s' • x') := by
  obtain ⟨i, c1, c2, q⟩ := q
  obtain ⟨p1, -, B, s, lb⟩ := c.core_arithmetic_prop_lem_12 p0 l
  have r : ∀ n, ∀ f ∈ m.B v.V A, T.PolynomialRingsNs64 ((w + 1) * n) f →
      (T.ev x f / T.ev x (b fun _ => i) ^ n, T.ev x' f / T.ev x' (b fun _ => i) ^ n) ∈ LinearRecurrenceNs138 v.V := fun n f t dg => by
    obtain ⟨F, IsMvpolyPolyCardExistsPred10, e⟩ := c.polynomial_rings_exists_lem_96 (i := i) p1 (t0.mul_right _) lb (s.trans le) (m.val_exists_lem_148.2 ⟨fun g a => (m.val_exists_lem_148.1 t).1 g (s a), (m.val_exists_lem_148.1 t).2⟩) dg
    rw [← e, ← e]
    refine ⟨IsMvpolyPolyCardExistsPred10.1 _ c1, IsMvpolyPolyCardExistsPred10.1 _ c2, q F IsMvpolyPolyCardExistsPred10 fun γ a y z _ => ?_⟩
    obtain ⟨x, rfl⟩ := matrix_linear_exists_lem_1266 c.hk.choose_spec o z
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o a.1
    rw [← prod_exists_lem_38 r, e, e, sum_eq_lem_2526 (m.val_exists_lem_148.1 t).1 ((l g).2 ⟨γ, a, r⟩), sum_eq_lem_2526 (m.artin_galois_mem_lem_1256 (c.dg _).2) (le ((l g).2 ⟨γ, a, r⟩))]
  obtain ⟨n, u⟩ := val_exists_lem_138 k
  have z := m.artin_galois_le_lem_568 (V := v.V) le (m.core_arithmetic_mem_lem_880 _ n)
  have g := r 1 _ (pow_mem z (w + 1)) (mul_comm 1 _ ▸ tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 n) _)
  have u' : v.V.valuation (T.ev x' (m.z n)) = 1 := (pow_eq_one_iff_of_nonneg zero_le w.succ_ne_zero).1 (by
    simpa [c.val_eq_lem_80 k' c2] using val_mem_lem_12 g (by simp [u, c.val_eq_lem_80 k c1]))
  refine ⟨(Units.mk0 _ (core_arithmetic_ne_zero_lem_16 u))⁻¹, (Units.mk0 _ (core_arithmetic_ne_zero_lem_16 u'))⁻¹, poly_val_mem_lem (k.tensor_liouville_prop_lem_2 (by simp [u])) (k'.tensor_liouville_prop_lem_2 (by simp [u'])) fun e f t dg =>
    matrix_linear_mem_of_val_lem_14 (show (_ ^ e, _ ^ e) ∈ _ from pow_mem g e) (by simp [u, c.val_eq_lem_80 k c1]) ?_⟩
  have := core_arithmetic_ne_zero_lem_16 u
  have := core_arithmetic_ne_zero_lem_16 u'
  convert r e _ (mul_mem t (pow_mem z (w * e))) (by convert zmod_eq_lem_358 dg (tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 n) _) using 1; ring) using 2 <;>
    simp only [matrix_linear_eq_lem_2862 dg, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0, pow_one, div_pow, inv_pow] <;> field_simp <;> ring
include artin_galois_eq_lem_2278 measurableDef_2
theorem coprime_exists_of_ideal_lem (k : m.MatrixLinearNs774 v.V A x x') : IsMultiplicativeSpectrumPoint v C N j (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') :=
  let ⟨i, q⟩ := c.val_exists_lem_114 k.1; let ⟨p1, op, _⟩ := c.core_arithmetic_prop_lem_12 p0 l
  ⟨i, q, c.artin_galois_ne_zero_of_abs_lem k.2.1 (val_mem_lem_12 (matrix_linear_mem_lem_2312 k (m.artin_galois_le_lem_568 le (c.dg _).2)) (c.val_eq_lem_80 k.1 q)), fun _ IsMvpolyPolyCardExistsPred10 inv =>
    (matrix_linear_mem_lem_2002 artin_galois_eq_lem_2278 ⟨c.tac_step_4, op, le, measurableDef_2⟩ (c.polynomial_rings_eq_lem_74 p1 (t0.mul_right _) IsMvpolyPolyCardExistsPred10 l inv) k.1 (c.val_eq_lem_80 k.1 q) k).2.2⟩
theorem polynomial_rings_eq_lem_3776 (x x') : IsMultiplicativeSpectrumPoint v C N j (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') ↔ ∃ s s' : ℂˣ, m.MatrixLinearNs774 v.V A (s • x) (s' • x') := by
  refine ⟨fun q => ?_, fun ⟨s, s', k⟩ => convex_measure_eq_lem_1706 s x ▸ convex_measure_eq_lem_1706 s' x' ▸ c.coprime_exists_of_ideal_lem p0 t0 artin_galois_eq_lem_2278 l le measurableDef_2 k⟩
  obtain ⟨t, k⟩ := (c.polynomial_rings_eq_lem_4404 x).2 (q.imp fun _ => And.left)
  obtain ⟨t', k'⟩ := (c.polynomial_rings_eq_lem_4404 x').2 (q.imp fun _ r => r.2.1)
  obtain ⟨s, s', r⟩ := c.combinatorics_graph_eq_of_coprime_lem_2 p0 t0 l le k k' (by rwa [convex_measure_eq_lem_1706, convex_measure_eq_lem_1706])
  exact ⟨_, _, mul_smul s t x ▸ mul_smul s' t' x' ▸ r⟩
end CoreArithmeticNs782
theorem polynomial_rings_le_lem_1242 (l₀ : ConvexMeasureCellNs8 o α M m.Γ) (t : M ∣ N) (l : IsPolynomialRingsIffPred26 o α (convex_measure_le_lem_54 v D' N j) A) : A ≤ m.Γ := fun g k =>
  (l₀ g).2 (((l g).1 k).imp fun _ => And.imp_left fun q => MatrixLinearNs806.core_arithmetic_le_lem_6248 t q.1)
theorem matrix_linear_mem_lem_2810 (mvpolyPolyDef_720 : IsComplexAnalyticExistsPred80) (artin_galois_eq_lem_2278 : IsValSumExistsPred) : IsPolynomialRingsIffPred14 := fun _ _ _ _ _ _ _ ⟨_, h⟩ is p v _ _ tac_step_4 p0 t0 l measurableDef_2 =>
  let ⟨_, _, c⟩ := polynomial_rings_exists_lem_74 mvpolyPolyDef_720 h is
  (c p v tac_step_4).polynomial_rings_eq_lem_3776 p0 t0 artin_galois_eq_lem_2278 (polynomial_rings_lt_lem_64 l) (polynomial_rings_le_lem_1242 is.core_arithmetic_eq_of_matrix_lem_476 t0 (polynomial_rings_lt_lem_64 (v := v) l)) measurableDef_2

end PureShimura.MatrixLinearNs14.B
