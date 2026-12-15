import Proofs.ArtinGalois.ArtinGaloisNs1916ConvexMeasureEq
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ArtinGaloisNs1916
open MvPolynomial PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4 IsMvpolyPolyCoeffExistsPred32)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 combinatorics_graph_mem_lem_360 artin_galois_eq_lem_1958 matrix_linear_eq_lem_8806)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def IsFinrankExistsPred200 : Prop := ∀ g, MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ (𝔥 : MatrixLinearNs2372.Lie (g + r)) (N : ℕ), OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ∧ 𝔥 ≤ combinatorics_graph_mem_lem_360 ⊥ T ∧ OptimalSubvarieties.MatrixLinearNs466 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem artin_galois_eq_lem_6214 (l : OptimalSubvarieties.coreArithmeticDef_1042) (h : OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred20) : IsFinrankExistsPred200 := fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (OptimalSubvarieties.MatrixLinearNs1842.matrix_linear_le_lem_1318 l OptimalSubvarieties.MatrixLinearNs1842.submodule_mem_lem_300 p.1).1, le_rfl, u⟩
theorem artin_galois_eq_lem_9548 (l : OptimalSubvarieties.coreArithmeticDef_1042) (h : OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred10) : IsFinrankExistsPred200 := fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (OptimalSubvarieties.MatrixLinearNs1842.polynomial_rings_ne_zero_lem_164 l).2 (a.2.1 A m), c⟩
  rw [OptimalSubvarieties.tensorLiouvilleDef_70, sup_eq_left.2 (show OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ OptimalSubvarieties.submoduleDef_14 T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.val_fld_3830 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem matrix_linear_subset_lem_40 (l : OptimalSubvarieties.coreArithmeticDef_1042) {𝔲 : OptimalSubvarieties.Sub r} (hu : OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲) {p T : ArtinGaloisNs1088 (g + r)} (pm : p ∈ OptimalSubvarieties.absDef_574 g r) (CombinatoricsGraphNs618 : T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) p)
    {𝔥 : MatrixLinearNs2372.Lie (g + r)} (a1 : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) (a2 : 𝔥 ≤ combinatorics_graph_mem_lem_360 ⊥ T) :
    OptimalSubvarieties.ConvexMeasureNs1540 (OptimalSubvarieties.subsetEqualIndicator g 𝔲 ⊔ 𝔥) T ∧ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲 ⊔ 𝔥) T = OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 p) p := by
  have le : OptimalSubvarieties.subsetEqualIndicator g ⊥ ≤ OptimalSubvarieties.subsetEqualIndicator g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322, -⟩ := OptimalSubvarieties.MatrixLinearNs1842.finrank_lt_lem_90 l hu (a1.matrix_linear_prop_lem_2132 l) ((OptimalSubvarieties.submodule_exists_lem_20 a2 T).trans ((OptimalSubvarieties.MatrixLinearNs1842.matrix_linear_subset_lem_80 l OptimalSubvarieties.MatrixLinearNs1842.submodule_mem_lem_300 CombinatoricsGraphNs618.1).trans
    (OptimalSubvarieties.submodule_exists_lem_20 (sup_le_sup_left le _) T)))
  rw [← OptimalSubvarieties.MatrixLinearNs1842.matrix_linear_eq_lem_5964 l hu pm CombinatoricsGraphNs618]
  exact ⟨a1.up le_sup_right u1.2.1, core_arithmetic_eq_lem_20322.antisymm (OptimalSubvarieties.submodule_exists_lem_20 (sup_le ((((l.val_fld_3830 g r).2.2 T CombinatoricsGraphNs618.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem artin_galois_prop_lem_1230 {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : ConvexMeasureNs1122 a a') (h' : ConvexMeasureNs1122 b b') :
    ConvexMeasureNs1122 (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem matrix_linear_eq_lem_7910 (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : ConvexMeasureNs1122 (fun i => σ (a i)) a') (h' : ConvexMeasureNs1122 (fun i => σ (b i)) b') :
    ConvexMeasureNs1122 (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using artin_galois_prop_lem_1230 h h'
theorem artin_galois_prop_lem_2106 {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (IsMvpolyPolyCoeffNeZeroPred (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (IsMvpolyPolyCoeffNeZeroPred a i)) ∧ ∀ i, P (IsMvpolyPolyCoeffNeZeroPred b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem artin_galois_eq_lem_5246 {ξ val_fld_48 : κ → ℂ} {O : ValuationSubring ℂ} (h : IsAbelianHeightsExistsPred94 ξ val_fld_48 O) (e : κ' → κ) : IsAbelianHeightsExistsPred94 (ξ ∘ e) (val_fld_48 ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem artin_galois_eq_lem_468 {ξ val_fld_48 : κ → ℂ} {O : ValuationSubring ℂ} (h : IsAbelianHeightsExistsPred94 ξ val_fld_48 O) : IsAbelianHeightsExistsPred94 val_fld_48 ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have h_step_hyp_47316 := MatrixLinearNs2372.CoreArithmeticInjNs.witt_subspace_exists_lem_18 (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at h_step_hyp_47316
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b h_step_hyp_47316 (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ h_step_hyp_47316.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem finrank_exists_lem_28 (σ : ℂ ≃+* ℂ) {K k k₃ : AlgClosureLoc10} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : AlgClosureLoc10) (_ : NumberField k') (_ : NumberField (k ⊔ k' : AlgClosureLoc10)),
      discrFinrankLogDef_6 k' = discrFinrankLogDef_6 k ∧ (finrank ℚ (k ⊔ k' : AlgClosureLoc10) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [discrFinrankLogDef_6, discrFinrankLogDef_6, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem matrix_linear_eq_zero_lem_1686 (k : AlgClosureLoc10) [NumberField k] {x : κ → ℂ} (h : ∀ i, IsMvpolyPolyCoeffNeZeroPred x i ∈ k) : MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem mvpoly_poly_weighted_homog_eq_lem_6 [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, IsMvpolyPolyCoeffNeZeroPred, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem convex_measure_eq_lem_120 [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : AlgClosureLoc10} {V}
    (h : MatrixLinearNs2372.F.Closed2 (X ×ˢ X') (IsMvpolyPolyCoeffExistsPred32 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (IsMvpolyPolyCoeffNeZeroPred (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, h_step_hyp_14498, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => mvpoly_poly_weighted_homog_eq_lem_6 (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := h_step_hyp_14498 hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem abs_sum_le_of_matrix_det_lem {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (PolynomialRingsNs1210 : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, ConvexMeasureNs1122 (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ IsMvpolyPolyCoeffNeZeroPred (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans PolynomialRingsNs1210)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f linear_recurrence_eq_lem_96 f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 linear_recurrence_eq_lem_96) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', artin_galois_eq_lem_1958 e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem polynomial_rings_le_lem_468 {h h' R β U P : ℝ} (h0 : 0 ≤ h') (MatrixLinearNs1918 : 0 ≤ R) (h_ne_zero_hyp_1158 : 0 ≤ β) (IsArtinGaloisEqPred1428 : 0 ≤ U) (PolynomialRingsNs244 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (matrix_linear_eq_lem_9940 : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u PolynomialRingsNs244
  have artin_galois_le_lem_818 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U IsArtinGaloisEqPred1428]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (artin_galois_le_lem_818 (by linarith))
  have a3 := matrix_linear_eq_lem_9940.trans (artin_galois_le_lem_818 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [artin_galois_le_lem_818 a2, artin_galois_le_lem_818 s0, artin_galois_le_lem_818 (artin_galois_le_lem_818 s0)]))
  linarith [artin_galois_le_lem_818 s0, artin_galois_le_lem_818 (artin_galois_le_lem_818 s0), artin_galois_le_lem_818 (artin_galois_le_lem_818 (artin_galois_le_lem_818 s0))]
theorem abelian_heights_le_lem_14 {h h' hM R s σ δ n C PolynomialRingsMapsNs matrixLinearDef_836 artinGaloisDef_1328 cont_deriv_norm_eq_lem_4 matrix_deriv_coeff_eq_lem idealNormIdealDiscrDef_2 lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (MatrixLinearNs1918 : 0 ≤ R) (n0 : 0 ≤ n)
    (h_step_hyp_59176 : 1 ≤ δ) (convexMeasureDef_642 : 0 ≤ idealNormIdealDiscrDef_2) (l1 : 0 ≤ lL) (a0 : 0 ≤ matrix_deriv_coeff_eq_lem) (IsPolynomialRingsExistsPred146 : 0 ≤ Y) (h_le_hyp_2294 : s ≤ δ) (ArtinGaloisNs2428 : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |PolynomialRingsMapsNs| + |matrixLinearDef_836| + |artinGaloisDef_1328| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ cont_deriv_norm_eq_lem_4 * δ ^ 2 + (s * idealNormIdealDiscrDef_2 + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ matrixLinearDef_836 * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (matrix_linear_eq_lem_662 : hM ≤ artinGaloisDef_1328 * (h' + 1))
    (matrix_linear_eq_lem_9940 : h ≤ PolynomialRingsMapsNs * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (matrix_deriv_coeff_eq_lem + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|cont_deriv_norm_eq_lem_4| + idealNormIdealDiscrDef_2 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + matrix_deriv_coeff_eq_lem + |artinGaloisDef_1328|) + 2) * Z := by
  have mvpoly_poly_eq_lem_1986 := abs_nonneg PolynomialRingsMapsNs
  have polynomial_rings_eq_lem_4406 := abs_nonneg matrixLinearDef_836
  have polynomial_rings_eq_lem_3516 := abs_nonneg artinGaloisDef_1328
  have polynomial_rings_exists_lem_690 : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have PolynomialRingsNs244 : 1 ≤ P := by linarith
  have MatrixLinearSysNs : δ ≤ Z := by nlinarith
  have h_ne_zero_hyp_1158 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self cont_deriv_norm_eq_lem_4) ArtinGaloisNs2428 (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (h_le_hyp_2294.trans MatrixLinearSysNs) convexMeasureDef_642
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have polynomial_rings_le_lem_1128 : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have polynomial_rings_le_lem_1056 : Y ≤ W * Z := (le_mul_of_one_le_left IsPolynomialRingsExistsPred146 h_step_hyp_59176).trans ZY
  have polynomial_rings_exists_lem_148 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1056 n0
  have a7 := matrix_linear_eq_lem_662.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have core_arithmetic_le_lem_6554 : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) h_ne_zero_hyp_1158
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) h_ne_zero_hyp_1158
  have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_right (show |artinGaloisDef_1328| ≤ P by linarith) h1
  have combinatoricsGraphDef_634 := mul_nonneg n0 IsPolynomialRingsExistsPred146
  have combinatoricsGraphDef_290 := u _ (abs_nonneg cont_deriv_norm_eq_lem_4)
  have polynomial_rings_prop_lem_1164 := abs_nonneg cont_deriv_norm_eq_lem_4
  have := polynomial_rings_le_lem_468 (U := (|cont_deriv_norm_eq_lem_4| + idealNormIdealDiscrDef_2 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + matrix_deriv_coeff_eq_lem + |artinGaloisDef_1328|) * Z) h1 MatrixLinearNs1918 h_ne_zero_hyp_1158
    (by linarith [u _ convexMeasureDef_642, u _ a0, u _ polynomial_rings_eq_lem_3516]) PolynomialRingsNs244 e (by linarith [u _ a0, u _ polynomial_rings_eq_lem_3516])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ convexMeasureDef_642, u _ a0, u _ polynomial_rings_eq_lem_3516]) (by positivity) (by linarith)))
    (matrix_linear_eq_lem_9940.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ convexMeasureDef_642, u _ a0, u _ polynomial_rings_eq_lem_3516]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left MatrixLinearSysNs n0]
end MixedShimura.ArtinGaloisNs1916
