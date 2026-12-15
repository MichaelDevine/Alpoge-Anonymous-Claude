import Proofs.MatrixLinear.E7MatrixEq2868
import Proofs.MatrixLinear.E7AbsMem156
import Proofs.ArtinGalois.E7ArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 IsUltrametricDist Filter Topology
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : PolynomialRingsNs280} {ι : MatrixLinearNs898 D₀ D} {C : D₀.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D₀.n ℝ} {g : CoreArithmeticNs1920 D₀.n ℚ_[l]}
theorem matrix_linear_exists_lem_918 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (n : ∀ u, CoreArithmeticNs92 C k y u → MatrixLinearNs774 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ IsAbsExistsPred234 l C k y) :
    ∃ a, MatrixLinearNs1324 D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := matrixLinearDef_900 _ D₀.L l g ⟨_, D₀.mem⟩ (matrix_linear_eq_lem_1606 m)
  ⟨a, p, (q a p).2.2 (combinatorics_graph_eq_lem_6382 (j := 0) (norm_le_lem_314 (fun u v => ⟨_, artinGaloisDef 2, dvd_rfl, n u v⟩) m))⟩
theorem matrix_linear_exists_lem_98 (x : MatrixLinearNs312 ι) {u : IsPolynomialRingsIffPred D₀.n l} (a : u ∈ MatrixLinearNs770 l D₀.L ⊓ CombinatoricsGraphNs332 l D₀.L) : ∃ u' ∈ MatrixLinearNs770 l D.L ⊓ CombinatoricsGraphNs332 l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := combinatorics_graph_exists_lem_194 (x.matrix_linear_exists_of_prime_lem_14 a.2.2 (combinatorics_graph_iff_lem_472.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.matrix_mem_lem_200 a.2.2⟩, q⟩
theorem matrix_linear_exists_lem_1128 (a : matrixDef_514 D₀.L g) (b : PolynomialRingsChainNs4 D₀ g) : ∃ u ∈ MatrixLinearNs770 l D₀.L ⊓ CombinatoricsGraphNs332 l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := combinatorics_graph_exists_lem_194 a
  ⟨u, ⟨p, p.1, q ▸ polynomial_rings_iff_lem_148.1 b⟩, q⟩
theorem matrix_linear_prop_lem_2562 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (t1 : IsMatrixLinearEqPred1402) (x : MatrixLinearNs312 ι) {𝔱} (a : D₀.ConvexMeasureNs1540 𝔱 y) (c : D₀.cen 𝔱 = 𝔱) {t : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs2814 D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, CoreArithmeticNs92 C k y u → MatrixLinearNs774 (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ IsAbsExistsPred234 l C k y) :
    Commute (x.ex _ g) (core_arithmetic_eq_lem_218 t) := by
  obtain ⟨b, p, q⟩ := matrix_linear_exists_lem_918 matrixLinearDef_900 n m
  have u := submodule_mem_lem_208 (U := 𝔱) (y := b) fun s v => LT.A.K.linear_recurrence_eq_zero_lem_76 (matrix_linear_eq_zero_lem_472 p (matrix_linear_eq_lem_12764 t1 m (artin_galois_iff_lem_122 c a.2.2) v))
  rw [c] at u
  have e : core_arithmetic_eq_lem_218 t *ᵥ mvpolyPolyMvpolyDef_106 ℚ_[l] ι *ᵥ b = mvpolyPolyMvpolyDef_106 ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((mvpolyPolyMvpolyDef_106 ℚ_[l] t).mulVecLin ∘ₗ
    (mvpolyPolyMvpolyDef_106 ℚ_[l] ι).mulVecLin) (mvpolyPolyMvpolyDef_106 ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show mvpolyPolyMvpolyDef_106 ℚ_[l] t *ᵥ mvpolyPolyMvpolyDef_106 ℚ_[l] ι *ᵥ polynomialRingsDef_1212 _ s = mvpolyPolyMvpolyDef_106 ℚ_[l] ι *ᵥ polynomialRingsDef_1212 _ s by
      rw [matrix_linear_eq_of_matrix_lem_294, matrix_linear_eq_of_matrix_lem_294, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.matrix_linear_le_lem_68 q) ((matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem core_arithmetic_eq_lem_178 {n : ℕ} {L : MatrixMatrixSumStruct n} {γ w g g₀ W : IsPolynomialRingsIffPred n l} {r : ℝ} (a : g ∈ MatrixLinearNs770 l L) (b : g₀ ∈ MatrixLinearNs770 l L) (c : w ∈ MatrixLinearNs770 l L) (d : W ∈ MatrixLinearNs770 l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (norm_sum_eq_lem_28 k.2.1 _).trans ((matrixLinearDef_216 a.2.2 _).trans (det_eq_lem_342 (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (norm_sum_eq_lem_28 c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (norm_sum_eq_lem_28 (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem matrix_linear_prop_lem_2594 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (sp : IsMvpolyPolyExistsPred266) (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (m0 : MatrixLinearNs14)
    (polynomialRingsDef_692 : E.IsMatrixLinearExistsPred252) (ul : IsPrimeCoprimeLePred4) (matrix_linear_eq_lem_3254 : IsDerivNormExistsPred6) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (convexMeasureDef_320 : IsArtinGaloisExistsPred306) (matrixLinearDef_184 : CoreArithmeticNs2568.IsCardAbsExistsPred6) {S : WittSubspaceNs1120} (complexAnalyticDef_38 : CoreArithmeticNs3740.IsLogCardExistsPred10 S) (hm : IsFinrankExistsPred122 S) :
    IsLinearRecurrenceEqPred172 S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M core_arithmetic_le_lem_1406 _ abelian_heights_eq_lem_2914 polynomial_rings_eq_of_matrix_lem_166 artin_galois_le_lem_818
  classical
  obtain ⟨⟨matrix_linear_le_lem_2338, ⟨Y, complexAnalyticDef_134⟩, pl, artin_galois_le_of_submodule_sum_lem⟩, ⟨ht, core_arithmetic_prop_lem_698, lt, scheme_eq_lem_284, h_step_hyp_1480, lw', IsSumEqZeroPred24⟩, ⟨⟨ε', IsMvpolyPolyLtPred4, polynomial_rings_exists_lem_684, h_step_hyp_7474⟩, h_step_hyp_24826, h_step_hyp_42708⟩, sum_exists_lem_330, fs, matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616, IsMatrixLinearExistsPred212⟩ := core_arithmetic_le_lem_1406
  obtain ⟨coreArithmeticDef_1672⟩ := matrix_linear_nonempty_of_submodule_abs_lem complexAnalyticDef_134 artin_galois_le_of_submodule_sum_lem
  have hι : D₀.Hom D ι := ⟨complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := matrix_linear_exists_lem_1128 (matrix_linear_eq_lem_3276 st) (prime_eq_lem_76 MatrixLinearSizeNs st)
  obtain ⟨W', -, rfl⟩ := combinatorics_graph_exists_lem_194 h_step_hyp_1480
  have h_step_hyp_40694 : coreArithmeticDef_1672.ex _ W.1 = W'.1 := coreArithmeticDef_1672.complex_analytic_eq_lem_660 kw.2.2 (polynomial_rings_iff_lem_148.1 lw') IsSumEqZeroPred24
  obtain ⟨t, rfl⟩ := core_arithmetic_prop_lem_698.isUnit
  rw [show W'.1 * core_arithmetic_eq_lem_218 t.1 * W'.1⁻¹ = (W' * CoreArithmeticNs2568.convexMeasureDef_662 l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at h_step_hyp_24826 h_step_hyp_42708 fs
  have core_arithmetic_eq_lem_856 : t ∈ CoreArithmeticNs2568.Q D := submodule_le_lem_132 ht (matrix_linear_iff_lem_962.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((matrix_eq_lem_2100 _ _).trans ((lt ω u).trans (matrix_eq_lem_2100 _ _).symm)))
  have hw : W' ∈ CombinatoricsGraphNs332 l D.L := ⟨h_step_hyp_1480.1.2, polynomial_rings_iff_lem_148.1 lw'⟩
  have hT := mul_mem (mul_mem hw (combinatorics_graph_mem_lem_40 core_arithmetic_eq_lem_856)) (inv_mem hw)
  have h_eq_hyp_8022 : IsOfFinOrder (W' * CoreArithmeticNs2568.convexMeasureDef_662 l t * W'⁻¹).1 := by
    obtain ⟨N, MatrixLinearNs996, e⟩ := isOfFinOrder_iff_pow_eq_one.1 core_arithmetic_prop_lem_698
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, MatrixLinearNs996, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => h_step_hyp_42708.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, CoreArithmeticNs3878 d t.1 := let ⟨d, A, B, p, q⟩ := core_arithmetic_exists_lem_184 t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨h_step_hyp_48574, primeDef_258, matrixDef_332, matrix_linear_le_lem_368⟩ := st.pt
  obtain ⟨k₁, linear_recurrence_eq_lem_486, core_arithmetic_le_lem_4728, n1⟩ := convexMeasureDef_320 D₀ _ k y _ h_step_hyp_48574 (artinGaloisDef (l := l) 2)
  obtain ⟨k₂, linear_recurrence_eq_lem_500, core_arithmetic_le_lem_2850, polynomial_rings_not_lem_24⟩ := convexMeasureDef_320 D₀ _ k₁ x _ (val_le_lem_136 primeDef_258 linear_recurrence_eq_lem_486 core_arithmetic_le_lem_4728.2.1) (artinGaloisDef (l := l) 2)
  obtain ⟨η, hη⟩ := matrix_linear_exists_lem_484 (val_le_lem_136 core_arithmetic_le_lem_4728 linear_recurrence_eq_lem_500 core_arithmetic_le_lem_2850.2.1)
  obtain ⟨k', linear_recurrence_eq_lem_320, -, core_arithmetic_le_lem_3670, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (val_le_lem_136 core_arithmetic_le_lem_4728 linear_recurrence_eq_lem_500 core_arithmetic_le_lem_2850.2.1) hη
  have IsCoreArithmeticLePred110 := linear_recurrence_eq_lem_486.trans (linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_320)
  refine ⟨k', IsCoreArithmeticLePred110, core_arithmetic_le_lem_3670, fun c X₀ => ?_⟩
  have core_arithmetic_le_lem_4224 := MatrixLinearNs2018.core_arithmetic_le_lem_4224 sp matrix_linear_le_lem_2338
  have h_eq_hyp_5744 := (Fact.out : l.Prime).two_le
  have IsSubmoduleAbsExistsPred58 : ∀ β ∈ CoreArithmeticNs1252 D l M, β ∈ mvpolyPolyDef_42 D.L ℚ := fun β u => matrix_linear_iff_lem_962.2 (ul D l M Fact.out abelian_heights_eq_lem_2914 polynomial_rings_eq_of_matrix_lem_166 β u)
  have h_le_hyp_14670 := mvpoly_poly_eq_lem_914.2 pl.1.2.1
  have c' := mvpoly_poly_eq_lem_914.2 IsMvpolyPolyLtPred4.1.2.1
  have b' := (MatrixLinearNs2018.norm_iff_lem_2 one_pos.le).1 IsMvpolyPolyLtPred4.2
  have h_iff_hyp_74 : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (linear_recurrence_iff_lem_22 IsMvpolyPolyLtPred4.1.1).1 ((h_step_hyp_7474.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have abs_ne_zero_lem_140 : ∀ g ∈ IsAbsExistsPred234 l (S.C D₀) k' y, ∀ a ∈ 𝔥, coreArithmeticDef_1672.ex _ g *ᵥ a ∈ 𝔥 := fun g u => h_step_hyp_7474.trans_le ((Submodule.span_le
    (p := 𝔥.comap (coreArithmeticDef_1672.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => h_step_hyp_7474.ge (Submodule.subset_span ⟨ω, q, _, matrix_linear_mem_lem_154 MatrixLinearSizeNs (matrix_linear_mem_lem_2738 IsCoreArithmeticLePred110 u) a m, by
      have e := polynomial_rings_iff_lem_148.1 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs u)
      rw [r, mulVecLin_apply, mulVec_mulVec, polynomial_rings_iff_lem_98.1 (coreArithmeticDef_1672.matrix_mem_lem_200 e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (coreArithmeticDef_1672.ex _ g),
        polynomial_rings_iff_lem_148.2 (coreArithmeticDef_1672.matrix_mem_lem_200 e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show coreArithmeticDef_1672.ex ℚ_[l] g * PolynomialRingsNs606.injDef_100 (l := l) ι = PolynomialRingsNs606.injDef_100 (l := l) ι * g from coreArithmeticDef_1672.matrix_mem_lem_270 e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, linear_recurrence_ne_lem_2 h_le_hyp_14670, z, mulVec_zero]
  have pa : ∀ g ∈ IsAbsExistsPred234 l (S.C D₀) k' y, coreArithmeticDef_1672.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ matrix_linear_prop_lem_2132 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := matrix_linear_exists_lem_918 matrixLinearDef_900 n1 (matrix_linear_mem_lem_2738 (linear_recurrence_eq_lem_500.trans linear_recurrence_eq_lem_320) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (coreArithmeticDef_1672.matrix_linear_le_lem_68 q)
      have z : ε *ᵥ (mvpolyPolyMvpolyDef_106 _ ι *ᵥ a - ε *ᵥ mvpolyPolyMvpolyDef_106 _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ mvpolyPolyMvpolyDef_106 _ ι *ᵥ a) (mvpolyPolyMvpolyDef_106 _ ι *ᵥ a)]
      exact add_mem (IsMatrixLinearExistsPred212 a (lie_mem' (matrix_linear_mem_lem_2738 IsCoreArithmeticLePred110 u) p)) (Submodule.mem_sup_left ⟨sqrt_norm_le_lem_4.2 (off _ (fs h (.inl rfl)).1 _ z),
        matrix_linear_iff_lem_1104.2 fun b m => LT.A.K.linear_recurrence_eq_zero_lem_76 (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, h_step_hyp_60558, e, e0, absDef_184, wl⟩ := combinatorics_graph_exists_of_coprime_lem IsMvpolyPolyCardExistsPred10 matrix_linear_exists_lem_470 sqrtNormIntegralDef core_arithmetic_le_lem_4224 (by omega) polynomial_rings_eq_of_matrix_lem_166 sum_exists_lem_330
  obtain ⟨c₁, sg⟩ := sig polynomialRingsDef_692 core_arithmetic_le_lem_4224 ⟨polynomial_rings_eq_of_matrix_lem_166, pl, ul D l M Fact.out abelian_heights_eq_lem_2914 polynomial_rings_eq_of_matrix_lem_166⟩ (by omega) artin_galois_le_lem_818 cl absDef_184 (fun v z => ⟨by
    simpa using wl 0 v (sqrt_norm_le_lem_4.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr matrix_linear_mem_lem_1776)).1 v z⟩) matrix_linear_mem_lem_616
  obtain ⟨C₁, mvpoly_poly_eq_lem_1986⟩ := matrix_linear_eq_lem_3254 _ D.L l h Z 𝔰 _ lam e e0 sum_exists_lem_330 wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616
  obtain ⟨C₂, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_3254 _ D.L l h Z 𝔰 _ lam e e0 sum_exists_lem_330 wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (MatrixLinearNs2018.sum_le_lem_8 (l := l))
  obtain ⟨r, submodule_mem_lem_106, h_eq_hyp_1064⟩ := IsArtinGaloisLtPred2 l IsMvpolyPolyCardExistsPred10 core_arithmetic_le_lem_4224
  obtain ⟨d₀, c₄, cn⟩ := card_le_of_mvpoly_poly_lem_20 _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ h_eq_hyp_8022 h_step_hyp_24826 h_step_hyp_42708 r submodule_mem_lem_106
  obtain ⟨c₀, rr, z, core_arithmetic_exists_lem_718⟩ := complexAnalyticDef_38 D₀ st.matrix_linear_eq_lem_14106.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := core_arithmetic_exists_lem_718 D ι (Y + 3) 3 matrix_linear_le_lem_2338 le_rfl (core_arithmetic_le_lem_1148 complexAnalyticDef_134 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, artinGaloisDef_152⟩ := card_exists_of_norm_lem_2 matrixLinearDef_184 ul em (d * l ^ s₀) c' IsMvpolyPolyLtPred4.1.1 b' h_iff_hyp_74 (polynomial_rings_iff_lem_98.1 hT.2 _ c')
  obtain ⟨J, ConvexMeasureNs1344⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := abelian_heights_le_lem_14 (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, MatrixLinearNs2338⟩ := sg ((6 * c + 1) * m) _ (pow_pos (abelianHeightsDef_526 (l := l)) m) norm_le_lem_1166
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have matrix_linear_eq_lem_8048 : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have tot_deg_exists_of_mvpoly_poly_lem_8 : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn tot_deg_exists_of_mvpoly_poly_lem_8
  generalize J * m = j at matrix_linear_eq_lem_8048 tot_deg_exists_of_mvpoly_poly_lem_8
  have MvpolyPolyCardStruct14 : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have sum_eq_lem_1946 : ∀ β ∈ A, CoreArithmeticNs3878 (l ^ j) β := fun β u => matrix_linear_eq_lem_9784 (A2 β u).2.1 (pow_dvd_pow l matrix_linear_eq_lem_8048.1) (artinGaloisDef j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (artinGaloisDef j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), polynomialRingsDef_1168 m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨matrix_linear_le_lem_2338, le_rfl, combinatorics_graph_exists_lem_438 matrix_linear_eq_lem_8048.2, by exact_mod_cast (by omega : 2 ≤ X), MvpolyPolyCardStruct14, le_trans ?_ MvpolyPolyCardStruct14, ι, Y + 1, core_arithmetic_le_lem_1148 complexAnalyticDef_134 (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, combinatorics_graph_exists_lem_438 le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l matrix_linear_eq_lem_8048.2), norm_integral_eq_of_measurable_lem m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (artinGaloisDef m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), artinGaloisDef_152 m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := MatrixLinearNs2338 s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) matrix_linear_eq_lem_8048.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, rfl⟩ : ∃ β ∈ CoreArithmeticNs1252 D l M, CoreArithmeticNs3878 (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, matrix_linear_mem_lem_1630 MatrixLinearNs2018.artinGaloisDef
      (one_mem _), matrix_linear_eq_lem_9784 (det_prime_card_exists_lem 1) (one_dvd _) (artinGaloisDef j), e.trans ((congrArg (· * ι) matrix_eq_lem_1670).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, sum_eq_lem_1946 β b, e.symm⟩
    exact submodule_abs_exists_lem_56 coreArithmeticDef_1672 (core_arithmetic_le_lem_1148 complexAnalyticDef_134 le_rfl Y.le_succ) artin_galois_le_of_submodule_sum_lem mvpoly_poly_eq_lem_1986.1 (IsSubmoduleAbsExistsPred58 β mvpoly_poly_eq_lem_1986) (matrix_linear_eq_lem_9784 polynomial_rings_eq_lem_4406 (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := matrix_linear_exists_lem_766 matrixLinearDef_580 MatrixLinearSizeNs matrix_linear_lt_lem_352 coreArithmeticDef_1672 hι (st.matrix_linear_eq_lem_14106.2.2.1 ▸ st.matrix_linear_eq_lem_14106.1.1) (val_le_lem_136 h_step_hyp_48574 IsCoreArithmeticLePred110 core_arithmetic_le_lem_3670.2.1) u
    exact abs_ne_zero_lem_140 g u'
  · rintro _ ⟨_, matrixLinearDef_96, γ₀, matrixLinearDef_936, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, h_step_hyp_54620⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 matrixLinearDef_96
    obtain ⟨h_le_hyp_13800, -, s, κ, artin_galois_le_lem_2234, h_mem_hyp_2270, h_le_hyp_9606, h_le_hyp_266⟩ := A2 β ub
    have cont_sum_eq_lem_2 := sum_eq_lem_1946 β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 cont_sum_eq_lem_2.2.1.isUnit
    have polynomialRingsDef_892 := (st.abs_exists_lem_148 (3 * j)).1
    obtain ⟨γ', h_mem_hyp_2934, h_step_hyp_49720, h_step_hyp_29354⟩ := matrix_linear_mem_lem_2020 l ul coreArithmeticDef_1672 hι (mul_mem matrixLinearDef_936 polynomialRingsDef_892)
    obtain ⟨g, tg⟩ := norm_le_lem_530 (l := l) mu
    obtain ⟨g₀, h_step_hyp_26784⟩ := norm_le_lem_530 (l := l) h_step_hyp_54620
    have coreArithmeticDef_2634 : g ∈ IsAbsExistsPred234 l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have h_mem_hyp_898 : g₀ ∈ IsAbsExistsPred234 l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, h_step_hyp_54620⟩, h_step_hyp_26784⟩
    obtain ⟨g, convex_measure_eq_lem_6468, rfl⟩ := matrix_linear_exists_lem_1128 (matrix_linear_eq_lem_1606 coreArithmeticDef_2634) (matrix_linear_eq_lem_4830 MatrixLinearSizeNs coreArithmeticDef_2634)
    obtain ⟨g₀, h_step_hyp_24106, rfl⟩ := matrix_linear_exists_lem_1128 (matrix_linear_eq_lem_1606 h_mem_hyp_898) (matrix_linear_eq_lem_4830 MatrixLinearSizeNs h_mem_hyp_898)
    have polynomial_rings_eq_lem : g⁻¹.1 ∈ IsAbsExistsPred234 l (S.C D₀) k' y := let ⟨_, a, b⟩ := matrix_linear_exists_lem_1368 coreArithmeticDef_2634; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := matrix_linear_mem_lem_1786 polynomialRingsDef_892 matrixDef_332.1 h_mem_hyp_898
    rw [← combinatorics_graph_eq_lem_6340, ← combinatorics_graph_eq_lem_6340, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3, primeDef_142 l γ ∈ MatrixLinearNs770 l D₀.L ⊓ CombinatoricsGraphNs332 l D₀.L := fun γ u =>
      ⟨combinatorics_graph_mem_lem_140 u, combinatorics_graph_mem_lem_40 (submodule_le_lem_132 (g := CoreArithmeticNs2568.submoduleZmodDef_2 γ) (matrix_linear_mem_lem_1630 two_pos u).1 (combinatorics_graph_mem_lem_168 ul u))⟩
    have val_iff_lem_160 : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have h_eq_hyp_5352 := core_arithmetic_eq_lem_178 (γ := primeDef_142 l γ₀) convex_measure_eq_lem_6468.1 h_step_hyp_24106.1 (kl _ polynomialRingsDef_892).1 kw.1 (det_eq_lem_342 (det_eq_lem_342 (by
      rw [combinatorics_graph_eq_lem_6340, matrix_eq_lem_1246, ← sub_mul]
      exact (norm_sum_eq_lem_28 (nz γ₀.1) _).trans ((norm_le_lem_1184 p0).2 (norm_le_lem_356 mu tg (pow_pos p1 3) val_iff_lem_160 artin_galois_eq_lem_6518))) ((norm_le_lem_1184 p0).2 (norm_iff_lem_60.1 (core_arithmetic_eq_lem_21510 val_iff_lem_160 cg))))
        ((norm_sub_rev _ _).trans_le ((norm_le_lem_1184 p0).2 (norm_le_lem_356 h_step_hyp_54620 h_step_hyp_26784 (pow_pos p1 3) val_iff_lem_160 artin_galois_eq_lem_6518))))
      (by rw [combinatorics_graph_eq_lem_6340]; exact (norm_le_lem_1184 p0).2 ((matrix_linear_eq_lem_10998 st).sum_ne_zero_of_abs_lem (cont_abs_eq_lem (fun j => (st.abs_exists_lem_148 j).2.1) _)))
    have convexMeasureDef_372 := mul_mem (inv_mem (kl _ polynomialRingsDef_892)) (mul_mem h_step_hyp_24106 (kl _ polynomialRingsDef_892))
    generalize (primeDef_142 l (w (3 * j)))⁻¹ * (g₀ * primeDef_142 l (w (3 * j))) = v₀ at mv h_eq_hyp_5352 convexMeasureDef_372
    have matrix_linear_eq_lem_7212 := inv_mem convex_measure_eq_lem_6468
    have h_eq_hyp_1062 := mul_mem (mul_mem (kl _ matrixLinearDef_936) (kl _ polynomialRingsDef_892)) (inv_mem (mul_mem (mul_mem matrix_linear_eq_lem_7212 kw) convexMeasureDef_372))
    rw [← combinatorics_graph_eq_lem_6340, map_mul, ← inv_mul_cancel_right (primeDef_142 l γ₀ * _) (g⁻¹ * W * v₀)] at h_step_hyp_29354
    generalize primeDef_142 l γ₀ * primeDef_142 l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = h_step_hyp_23374 at h_eq_hyp_5352 h_eq_hyp_1062 h_step_hyp_29354
    obtain ⟨ν, val_fld_3136, h_eq_hyp_9326⟩ := matrix_linear_exists_lem_98 coreArithmeticDef_1672 h_eq_hyp_1062
    obtain ⟨g', g1, g2⟩ := matrix_linear_exists_lem_98 coreArithmeticDef_1672 matrix_linear_eq_lem_7212
    obtain ⟨v', -, v2⟩ := matrix_linear_exists_lem_98 coreArithmeticDef_1672 convexMeasureDef_372
    rw [Units.val_mul, coreArithmeticDef_1672.exp_eq_zero_lem_6 h_eq_hyp_1062.2.2 (mul_mem (mul_mem matrix_linear_eq_lem_7212 kw) convexMeasureDef_372).2.2, Units.val_mul, coreArithmeticDef_1672.exp_eq_zero_lem_6 (mul_mem matrix_linear_eq_lem_7212 kw).2.2 convexMeasureDef_372.2.2,
      Units.val_mul, coreArithmeticDef_1672.exp_eq_zero_lem_6 matrix_linear_eq_lem_7212.2.2 kw.2.2, h_step_hyp_40694, ← h_eq_hyp_9326, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at h_step_hyp_29354
    have derivMvpolyPolyDef_2 : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ matrix_linear_prop_lem_2132 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ polynomial_rings_eq_lem
      · rw [g2, inv_eq_right_inv (coreArithmeticDef_1672.matrix_exp_eq_lem matrix_linear_eq_lem_7212.2.2 g.inv_mul)]
        exact pa _ coreArithmeticDef_2634
    have combinatorics_graph_eq_lem_5482 : coreArithmeticDef_224 (b.1 * ι) (arithmeticAction γ₀ (arithmeticAction (w (3 * j)) x)) = coreArithmeticDef_224 (b * CoreArithmeticNs2568.submoduleZmodDef_2 γ').1 (coreArithmeticDef_224 ι x) := by
      rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, ← prime_eq_lem_10, ← matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776, Matrix.mul_assoc, ← h_step_hyp_49720, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨matrix_linear_eq_of_matrix_lem_776 b.1 ι _ ▸ h_le_hyp_13800.1.2 _ (hι.2 _ (polynomial_rings_mem_lem_578 matrixLinearDef_936 (polynomial_rings_mem_lem_578 polynomialRingsDef_892 matrixDef_332.1))), _, combinatorics_graph_eq_of_matrix_sum_lem c' IsMvpolyPolyLtPred4.1.1 b' h_iff_hyp_74 (submodule_le_lem_132 h_le_hyp_13800.1 (IsSubmoduleAbsExistsPred58 _ h_le_hyp_13800)) core_arithmetic_eq_lem_856 h_mem_hyp_2934 t0 cont_sum_eq_lem_2
      ((MatrixLinearNs2018.matrix_eq_lem_202 h_le_hyp_13800).1 cont_sum_eq_lem_2) dt m0' matrix_linear_eq_lem_8048.2 h_mem_hyp_2270 h_le_hyp_9606 (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, h_le_hyp_266 _ (by rw [mulVec_mulVec, polynomial_rings_exists_lem_684, zero_mulVec]), mulVec_mulVec]) (Units.ext h_step_hyp_29354) val_fld_3136.2 (by
          rw [h_eq_hyp_9326, ← coreArithmeticDef_1672.core_arithmetic_eq_lem_23546, ← map_sub]; exact (coreArithmeticDef_1672.sum_exists_lem_152 _).trans h_eq_hyp_5352) g1.2 ⟨g1.1, norm_le_lem_658 (g2 ▸ abs_ne_zero_lem_140 _ polynomial_rings_eq_lem)⟩
      (Units.ext (show Commute v'.1 (core_arithmetic_eq_lem_218 t.1) from v2 ▸ matrix_linear_prop_lem_2562 matrixLinearDef_900 t1 coreArithmeticDef_1672 matrixDef_332 matrix_linear_le_lem_368 ht.1 scheme_eq_lem_284 polynomial_rings_not_lem_24 (matrix_linear_mem_lem_2738 linear_recurrence_eq_lem_320 mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (norm_le_lem_1184 (by positivity)).2 fun i i' => (mvpoly_poly_eq_lem_1986 _ (combinatorics_graph_iff_lem_472.1 g1.1) derivMvpolyPolyDef_2 _ s artin_galois_le_lem_2234 i i').trans ((le_max_left _ _).trans hs.le)
      · exact (norm_le_lem_1184 (by positivity)).2 fun i i' => (polynomial_rings_eq_lem_4406 _ (combinatorics_graph_iff_lem_472.1 g1.1) derivMvpolyPolyDef_2 _ s artin_galois_le_lem_2234 i i').trans ((le_max_right _ _).trans hs.le)
    · rw [combinatorics_graph_eq_lem_5482, ← matrix_linear_eq_of_matrix_lem_776, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776 t.1]
      exact congrArg _ ((submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 (t.1 * ι)).mulVecLin (submoduleMatrixMatrixDef_2 ι).mulVecLin)).2 (fun b u => (matrix_eq_lem_1592 _ b).trans
        ((congrArg matrix_linear_prop_of_prime_lem_26 ((mulVec_mulVec _ _ _).symm.trans (scheme_eq_lem_284 b u))).trans (matrix_eq_lem_1592 _ b).symm)) matrixDef_332.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (polynomialRingsDef_1168 m 𝔥).relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (artinGaloisDef _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (h_eq_hyp_1064 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left h_eq_hyp_5744 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right h_eq_hyp_5744 (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end PureShimura.E7
