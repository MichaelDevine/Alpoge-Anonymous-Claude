import Proofs.MatrixLinear.E7AbsMem156

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module NumberField
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 IsMatrixLinearLtPred)
open PureShimura.LT.A.K (CoreArithmeticNs4008 submodule_mem_lem_198 linear_recurrence_le_lem_38 linear_recurrence_iff_lem_40 linear_recurrence_iff_lem_2 linear_recurrence_exists_lem_72)
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : PolynomialRingsNs280} {l : ℕ} [Fact l.Prime] {ι : MatrixLinearNs898 D₀ D} {ω : F →+* CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D₀.n F}
  {P : CombinatoricsGraphNs978 D₀.n D.n F} {i : F →+* IsAbsIffPred30 l} {ε T : CoreArithmeticNs1920 D.n ℚ_[l]} {T₀ : CoreArithmeticNs1920 D₀.n (IsAbsIffPred30 l)} {𝔩 : CoreArithmeticNs2466 D₀.n ℚ_[l]} (h : CoreArithmeticInjNs2 ι ω e P) (t : ArtinGaloisNs1958 P i ε)
include h t
theorem CoreArithmeticInjNs2.polynomial_rings_iff_lem_290 (u : IsUnit T) (u' : T ∈ mvpolyPolyDef_42 D.L ℚ_[l]) (q : ∀ b, core_arithmetic_ne_zero_lem_632 P i (T *ᵥ b) = T₀ *ᵥ core_arithmetic_ne_zero_lem_632 P i b)
    (k : ∀ v ∈ coreArithmeticDef_26 (e.map i) 𝔩, T₀ *ᵥ v ∈ coreArithmeticDef_26 (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ matrix_linear_prop_lem_2132 D₀.L (coreArithmeticDef_26 (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ a ∈ 𝔩, b = ε *ᵥ core_arithmetic_eq_lem_218 ω *ᵥ injDef_100 ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ matrix_linear_prop_lem_2132 D.L 𝔥 := by
  have ind : ∀ V : CoreArithmeticNs2466 D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ mvpolyPolyMvpolyDef_106 _ (ω f) *ᵥ mvpolyPolyMvpolyDef_106 _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.cen.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ mvpolyPolyMvpolyDef_106 _ (ω f) *ᵥ mvpolyPolyMvpolyDef_106 _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, mvpoly_poly_eq_lem_914.1 (h.core_arithmetic_eq_lem_3926 f), a, m, rfl⟩)
  have sp : Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (𝔥 : Set _)) = coreArithmeticDef_26 (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((coreArithmeticDef_26 (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (core_arithmetic_ne_zero_lem_632 P i)) fun f a m => by
      rw [Submodule.mem_comap, t.polynomial_rings_exists_lem, h.core_arithmetic_eq_lem_16174, h.coreArithmeticDef_34]
      exact (coreArithmeticDef_26 (e.map i) 𝔩).smul_mem _ (submodule_mem_lem_372 m)))) (submodule_le_lem_178 fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.polynomial_rings_exists_lem, h.core_arithmetic_eq_lem_16174, h.coreArithmeticDef_34, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (matrix_linear_prop_lem_2132 D₀.L (coreArithmeticDef_26 (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.sum_eq_lem_20 (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (mvpolyPolyMvpolyDef_106 _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_2360 D.mem (matrix_linear_mem_lem_1180 (h.core_arithmetic_eq_lem_3926 f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (mvpolyPolyMvpolyDef_106 _ (ω f)), ← matrix_eq_lem_2100, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← polynomial_rings_iff_lem_98.1 u' ε t.c, ← mulVec_mulVec, (linear_recurrence_iff_lem_22 t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.norm_sum_eq_lem_28 (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem CoreArithmeticInjNs2.matrix_linear_exists_lem_22 {a b : IsPolynomialRingsEqPred490 D.n ℚ_[l]} {h_step_hyp_41076 h_step_hyp_45006} (u : ε *ᵥ b = b) (m : core_arithmetic_ne_zero_lem_632 P i b ∈ h_step_hyp_41076 ⊔ ⨆ j > 0, wt D₀.L (core_arithmetic_ne_zero_lem_632 P i a) j)
    (p : h_step_hyp_41076 ≤ wt D₀.L (core_arithmetic_ne_zero_lem_632 P i a) 0) (q : h_step_hyp_41076 ≤ matrix_linear_prop_lem_2132 D₀.L h_step_hyp_45006) : b ∈ wt D.L a 0 ⊓ matrix_linear_prop_lem_2132 D.L (LinearMap.range ε.mulVecLin ⊓
      (h_step_hyp_45006.restrictScalars ℚ_[l]).comap (core_arithmetic_ne_zero_lem_632 P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', polynomial_rings_not_lem_24, r'⟩ := Submodule.mem_sup.1 (linear_recurrence_le_lem_38 (wt D.L a 0 ⊔ CoreArithmeticNs4008 D.L a (· > 0)) (fun j ideal_zmod_eventually_lem v z => ideal_zmod_eventually_lem.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (submodule_mem_lem_198 s z))
    (h.matrix_linear_mem_lem_2168 (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.submodule_mem_lem_292 le_rfl (sqrt_norm_le_lem_4.1 (p c1))) (linear_recurrence_iff_lem_40 (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : core_arithmetic_ne_zero_lem_632 P i c' - c = 0 := matrix_linear_eq_zero_lem_488 (sub_mem (sqrt_norm_le_lem_4.2 (by rw [← h.matrix_linear_le_of_matrix_lem_2, sqrt_norm_le_lem_4.1 c2, map_zero])) (p c1)) (by
    rw [show core_arithmetic_ne_zero_lem_632 P i c' - c = n - core_arithmetic_ne_zero_lem_632 P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.matrix_linear_eq_zero_lem_184 polynomial_rings_not_lem_24))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, matrix_linear_iff_lem_1104.2 fun v w => ⟨(linear_recurrence_iff_lem_22 t.id).2 (by rw [matrix_eq_lem_2606 t.c, (linear_recurrence_iff_lem_22 t.id).1 w.1]), ?_⟩⟩, n', polynomial_rings_not_lem_24, r'⟩
  show core_arithmetic_ne_zero_lem_632 P i _ ∈ h_step_hyp_45006
  rw [h.matrix_linear_le_of_matrix_lem_2, sub_eq_zero.1 z]
  exact matrix_linear_iff_lem_1104.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_236 (ul : IsPrimeCoprimeLePred4) (computable_le_lem_16 : SubmodulePrimeStruct2) (h_step_hyp_51782 : IsSubmoduleExistsPred16) (h_step_hyp_8374 : IsSeparableExistsPred2) (artin_galois_eq_lem_6736 : PolynomialRingsStruct412) (re : MatrixLinearNs986) (polynomialRingsDef_528 : IsPolyDiscrFinrankExistsPred2) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (S : WittSubspaceNs1120) : IsCompactNormExistsPred S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ h_step_hyp_13098 a h₀ h_step_hyp_41076 pr h_eq_hyp_2018 I ⟨a0, a1⟩ nz ne convexMeasureDef_642 n0 hl ⟨x₀, ⟨h_mem_hyp_208, xa⟩, IsCombinatoricsGraphLePred60, h_step_hyp_45006, s1, s2, Z₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩
  classical
  have c := mvpoly_poly_eq_lem_914.2 pr.2.1
  have kw := matrix_linear_eq_lem_3276 st
  have lw := polynomial_rings_iff_lem_148.1 (prime_eq_lem_76 MatrixLinearSizeNs st)
  have matrix_linear_iff_lem_906 := matrix_prime_eq_lem_6 (abelian_heights_le_lem_112 l) kw.1
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, h_prime_hyp_8⟩ := matrix_linear_eq_lem_110 matrix_linear_iff_lem_906
  obtain ⟨h_step_hyp_48574, -, matrixDef_332, matrix_linear_le_lem_368⟩ := st.pt
  obtain ⟨T, T1, MatrixLinearNs352, PolynomialRingsNs1402, PolynomialRingsNs736, T5⟩ := h_step_hyp_8374 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ h_mem_hyp_208 hl.tor.1 xa IsCombinatoricsGraphLePred60
  obtain ⟨h₁, g1, g2, s, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := h_step_hyp_51782 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := submodule_mem_lem_278 (submodule_mem_lem_306 c matrix_linear_le_lem_368 kw.1 a1)
  have abs_exists_lem_148 := matrix_mem_lem_156 (abelian_heights_le_lem_112 l) lw
  generalize hW : W.map (abelian_heights_le_lem_112 l) = SchemesCurvesNs410 at matrix_linear_iff_lem_906 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_prime_hyp_8 a2 abs_exists_lem_148
  generalize SchemesCurvesNs410⁻¹ = coreArithmeticDef_770 at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_prime_hyp_8 a2
  have val_lt_lem_128 : ∀ M ∈ adjoin (IsAbsIffPred30 l) {ad D₀.L _ a}, coreArithmeticDef_770 * M * SchemesCurvesNs410 ∈ artinGaloisDef_970 (IsAbsIffPred30 l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (MatrixLinearNs2814.matrix_linear_eq_lem_11628 h_prime_hyp_8.2 core_arithmetic_le_lem_2850 a ▸ a2)) (abs_mem_lem_156 core_arithmetic_le_lem_2850 m)
  have linear_recurrence_eq_lem_96 : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => PolynomialRingsNs736 v (linear_recurrence_iff_lem_2.2 (LT.A.K.submodule_mem_lem_292 trivial z))
  obtain ⟨N, MatrixLinearNs996, h_step_hyp_3438⟩ := isOfFinOrder_iff_pow_eq_one.1 PolynomialRingsNs1402
  have core_arithmetic_eq_lem_25240 : (coreArithmeticDef_770 * T * SchemesCurvesNs410) ^ N = 1 := by rw [MatrixLinearNs1720.core_arithmetic_eq_lem_21700 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_4728, h_step_hyp_3438, mul_one, core_arithmetic_le_lem_2850]
  have ta : Lie.MatrixLinearNs34 D₀.L (coreArithmeticDef_770 * T * SchemesCurvesNs410) := (IsSubmoduleAbsExistsPred30 D₀.L).mul_mem ((IsSubmoduleAbsExistsPred30 D₀.L).mul_mem h_prime_hyp_8 MatrixLinearNs352) matrix_linear_iff_lem_906
  have IsMatrixLinearExistsPred212 : coreArithmeticDef_770 * T * SchemesCurvesNs410 ∈ mvpolyPolyDef_42 D₀.L (IsAbsIffPred30 l) :=
    mul_mem (mul_mem (matrix_linear_mem_lem_1048 abs_exists_lem_148 core_arithmetic_le_lem_4728) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (matrix_linear_mem_lem_688 x₀)) T1)) abs_exists_lem_148
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ b ∈ 𝔱, (coreArithmeticDef_770 * T * SchemesCurvesNs410) *ᵥ polynomialRingsDef_1212 _ b = polynomialRingsDef_1212 _ b := fun b m => by
    have z : ad D₀.L _ (coreArithmeticDef_770 *ᵥ x₀) *ᵥ polynomialRingsDef_1212 _ b = 0 := matrix_linear_eq_zero_lem_210 D₀.mem (by
      rw [matrix_linear_eq_lem_4996, MatrixLinearNs2814.matrix_linear_eq_lem_11628 h_prime_hyp_8.2 core_arithmetic_le_lem_2850, (matrix_linear_mem_lem_2206 matrix_linear_le_lem_368 (val_lt_lem_128 _ xa) (submodule_mem_lem_278 (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, linear_recurrence_eq_lem_96, mulVec_mulVec, core_arithmetic_le_lem_2850, one_mulVec]
    rw [← one_mulVec x₀, ← core_arithmetic_le_lem_4728, ← mulVec_mulVec, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 matrix_linear_iff_lem_906.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := artin_galois_eq_lem_6736 l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({coreArithmeticDef_770 * T * SchemesCurvesNs410, ε₀} : Finset (CoreArithmeticNs1920 _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact matrix_linear_eq_lem_6894 re matrixDef_332 matrix_linear_le_lem_368 (val_lt_lem_128 _ (linear_recurrence_exists_lem_72 xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, MatrixLinearNs996, core_arithmetic_eq_lem_25240⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ matrix_linear_eq_lem_12748 re c pr.1 τ _ _
  obtain ⟨F, _, mvpoly_poly_le_of_submodule_lem, j', j'', tr, combinatoricsGraphDef_306, sp, deriv_norm_integral_le_lem_2, sub⟩ := polynomialRingsDef_528 l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have abs_lt_lem_58 : ∀ M ∈ ({coreArithmeticDef_770 * T * SchemesCurvesNs410, ε₀} : Finset (CoreArithmeticNs1920 _ _)), ∃ M' : CoreArithmeticNs1920 D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion mvpoly_poly_le_of_submodule_lem (f a b), Matrix.ext fun a b => (combinatoricsGraphDef_306 _).1.trans (q a b),
      Matrix.ext fun a b => (combinatoricsGraphDef_306 _).2.trans (q a b)⟩
  obtain ⟨artinGaloisDef_74, t1, t2⟩ := abs_lt_lem_58 _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := abs_lt_lem_58 ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : CoreArithmeticNs1920 D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, CoreArithmeticInjNs2 (D := D) ι ω e P := val_exists_of_deriv_coeff_lem (matrix_linear_le_lem_2214 st.matrix_linear_eq_lem_14106.2.1) (mvpoly_poly_eq_lem_914.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, matrix_sum_eq_lem_132, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := linear_recurrence_eq_lem_850 D₀.mem c pr.1 pr.2.2 (coeff_mem_lem_224 j' q)
    rw [matrix_linear_eq_lem_2360 D₀.mem c (coeff_mem_lem_224 j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, h_step_hyp_25104⟩ := h.artin_galois_exists_lem_962 j'
  obtain ⟨ε', h_step_hyp_29694⟩ := h.artin_galois_exists_lem_962 j''
  have pl := h.mvpoly_poly_coeff_ne_zero_lem computable_le_lem_16 h_step_hyp_25104 pr.2.2
  obtain ⟨X, complexAnalyticDef_134⟩ := h.complexAnalyticDef_134
  obtain ⟨coreArithmeticDef_1672⟩ := matrix_linear_nonempty_of_submodule_abs_lem complexAnalyticDef_134 h.artin_galois_le_of_submodule_sum_lem
  obtain ⟨t, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ : ∃ t, P * mvpolyPolyMvpolyDef_106 F t = artinGaloisDef_74 * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ mvpolyPolyDef_42 D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.IsMatrixMatrixExistsPred12 (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, polynomial_rings_iff_lem_98.1 IsMatrixLinearExistsPred212 _ c])) (MatrixLinearNs806.LinearRecurrenceNs98.artin_galois_eq_lem_9362 j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, MatrixLinearNs996, inj (((map_pow j'.mapMatrix artinGaloisDef_74 N).trans ((congrArg (· ^ N) t1).trans core_arithmetic_eq_lem_25240)).trans
        (map_one j'.mapMatrix).symm)⟩) matrixDef_332 fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [sum_eq_lem_322, t1, linear_recurrence_mem_lem_10, matrix_linear_eq_zero_of_norm_lem_2 b m])
  have h_step_hyp_1480 := coreArithmeticDef_1672.matrix_linear_exists_of_prime_lem_14 lw kw
  obtain ⟨core_arithmetic_le_lem_3670, -, h_step_hyp_60238⟩ := matrix_linear_eq_lem_110 h_step_hyp_1480.1
  have h_le_hyp_13528 : coreArithmeticDef_1672.ex _ W * core_arithmetic_eq_lem_218 t * (coreArithmeticDef_1672.ex _ W)⁻¹ ∈ mvpolyPolyDef_42 D.L ℚ_[l] := mul_mem (mul_mem (coreArithmeticDef_1672.matrix_mem_lem_200 lw) (prime_iff_lem_28 matrix_linear_ne_zero_lem_334)) (matrix_linear_mem_lem_1048 (coreArithmeticDef_1672.matrix_mem_lem_200 lw) core_arithmetic_le_lem_3670)
  have mvpolyPolyIdealDef_116 : ∀ i : F →+* IsAbsIffPred30 l, artinGaloisDef_74.map i = coreArithmeticDef_770 * T * SchemesCurvesNs410 → ∀ b, core_arithmetic_ne_zero_lem_632 P i ((coreArithmeticDef_1672.ex _ W * core_arithmetic_eq_lem_218 t * (coreArithmeticDef_1672.ex _ W)⁻¹) *ᵥ b) = T *ᵥ core_arithmetic_ne_zero_lem_632 P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.computable_exists_lem_16 coreArithmeticDef_1672 lw, show core_arithmetic_eq_lem_218 t = mvpolyPolyMvpolyDef_106 _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← artin_galois_eq_lem_2536, r,
        ← mulVec_mulVec, ← hW, ← h.computable_exists_lem_16 coreArithmeticDef_1672 lw, hW, mulVec_mulVec b, core_arithmetic_le_lem_3670, one_mulVec, mulVec_mulVec, ← mul_assoc, core_arithmetic_le_lem_4728, one_mul]
  have mvpoly_poly_le_of_submodule_lem : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ core_arithmetic_ne_zero_lem_632 P j' b = w := fun w m u =>
    h.lift h_step_hyp_25104 (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((linear_recurrence_iff_lem_22 pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := mvpoly_poly_le_of_submodule_lem h₀ (by simp) hl.matrixLinearDef_1292.1
  obtain ⟨Z, MatrixLinearSysNs, rfl⟩ := mvpoly_poly_le_of_submodule_lem Z₀ (by simp) (s1 matrix_linear_mem_lem_1776).1
  refine ⟨D, ι, ε, t, coreArithmeticDef_1672.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (h_step_hyp_45006.restrictScalars ℚ_[l]).comap (core_arithmetic_ne_zero_lem_632 P j'), h', Z,
    ⟨⟨h.matrix_linear_le_lem_2338, h.complexAnalyticDef_134, pl, h.artin_galois_le_of_submodule_sum_lem⟩, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, polynomial_rings_iff_lem_148.2 (prime_iff_lem_28 matrix_linear_ne_zero_lem_334), core_arithmetic_exists_lem_1208, h_step_hyp_1480, polynomial_rings_iff_lem_148.2 (coreArithmeticDef_1672.matrix_mem_lem_200 lw), coreArithmeticDef_1672.matrix_mem_lem_270 lw⟩, ⟨⟨ε', h.mvpoly_poly_coeff_ne_zero_lem computable_le_lem_16 h_step_hyp_29694
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.submodule_eq_lem_444 h_step_hyp_25104 h1 hl.matrixLinearDef_1292.2.1, ?_, ⟨⟨Z, MatrixLinearSysNs⟩, matrix_linear_mem_lem_1776⟩, fun z => matrix_linear_ne_zero_lem_38 (by rw [z, map_zero]), h.witt_subspace_exists_lem_2 h_step_hyp_25104 MatrixLinearSysNs matrix_linear_mem_lem_616,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [matrix_linear_eq_lem_2360 D.mem h_step_hyp_25104.c h_step_hyp_29694.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((h_step_hyp_29694.ker _).1 (h.matrix_linear_eq_zero_lem_1342 h_step_hyp_25104 deriv_norm_integral_le_lem_2 b)).trans (zero_mulVec b).symm)
  · refine h.polynomial_rings_iff_lem_290 h_step_hyp_29694 ((h_step_hyp_1480.1.1.mul (core_arithmetic_exists_lem_182.isUnit.map (MatrixLinearNs1720.coeff_deg_sum_mem_lem ℚ_[l]))).mul h_step_hyp_60238.1) h_le_hyp_13528 (mvpolyPolyIdealDef_116 _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.artin_galois_exists_of_submodule_lem (linear_recurrence_exists_lem_72 xa T1) (matrix_linear_iff_lem_1104.1 (n0 a0))
    · refine fun z => ne (artin_galois_eq_of_mvpoly_poly_lem_322 c pr.1 pr.2.2 nz (submodule_le_lem_178 fun _ _ => ⟨_, rfl⟩) fun v => T5 _ linear_recurrence_iff_lem_64 (fun v => ?_) ⟨v, rfl⟩)
      have := linear_recurrence_eq_lem_96 (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← linear_recurrence_ne_lem_2 c, (linear_recurrence_iff_lem_22 pr.1).1 h_mem_hyp_208, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ core_arithmetic_ne_zero_lem_632 P j' b = core_arithmetic_ne_zero_lem_632 P j' b → (coreArithmeticDef_1672.ex _ W * core_arithmetic_eq_lem_218 t * (coreArithmeticDef_1672.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      h_step_hyp_25104.inj (by rw [mulVec_mulVec, ← polynomial_rings_iff_lem_98.1 h_le_hyp_13528 _ h_step_hyp_25104.c, ← mulVec_mulVec, u]) u ((mvpolyPolyIdealDef_116 _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (linear_recurrence_eq_lem_96 _ (LT.A.K.linear_recurrence_eq_zero_lem_76 (sqrt_norm_le_lem_4.1 (hl.matrixLinearDef_1292.2.2.1 ((hl.tor.2.1 x₀).1 ⟨h_mem_hyp_208, xa⟩).1).2)))⟩
    · exact ⟨(linear_recurrence_iff_lem_22 h_step_hyp_25104.id).1 m.1, f _ ((linear_recurrence_iff_lem_22 h_step_hyp_25104.id).1 m.1) (PolynomialRingsNs736 _ (s1 m.2).2)⟩
  · refine h.matrix_linear_exists_lem_22 h_step_hyp_25104 (by rw [mulVec_mulVec, h_step_hyp_25104.id]) ?_ (hl.matrixLinearDef_1292.2.2.1.trans inf_le_right) s2
    rw [h_step_hyp_25104.polynomial_rings_exists_lem, show injDef_100 ι = mvpolyPolyMvpolyDef_106 _ ι from rfl, h.coreArithmeticDef_34]
    exact hl.le.1 (convexMeasureDef_642 (submodule_mem_lem_372 m))
  · exact h.prod_mem_of_submodule_lem_12 h_step_hyp_25104 g2 (fun w m => mvpoly_poly_le_of_submodule_lem w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (coreArithmeticDef_2204 w m).1)) (fun a m => (coreArithmeticDef_2204 a m).2) artin_galois_eq_lem_10278
  · obtain ⟨g, rfl⟩ := MatrixLinearNs2018.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [matrix_linear_eq_of_matrix_lem_776]
    exact MatrixLinearNs2018.matrix_linear_eq_lem_1966 g (h.gen ul h_step_hyp_25104 pl sub h_step_hyp_48574.1 (st.matrix_linear_eq_lem_14106.2.2.1 ▸ st.matrix_linear_eq_lem_14106.1.1) m m')
end PureShimura.E7
