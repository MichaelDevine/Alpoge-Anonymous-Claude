import Proofs.MatrixLinear.MatrixLinearNs228CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem core_arithmetic_eq_zero_of_prime_sum_lem {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem core_arithmetic_exists_of_val_lem_4 (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (h : m.ArtinGaloisNs1088 V y) (h' : m.ArtinGaloisNs1088 V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', IsMvpolyPolyPropPred34 m V y I τ ∧ IsMvpolyPolyPropPred34 m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, CoreArithmeticNs3798 V (τ a - τ' a) := by
  obtain ⟨I, τ, matrix_linear_le_lem_368⟩ := (mvpolyPolyAbsDef_78 T m V p G y).1 h
  obtain ⟨c, d, u⟩ := matrix_linear_le_lem_368.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (combinatorics_graph_mem_lem_292 G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := mvpolyPolyDef_720 T m V p G c d I (coeff_ne_zero_of_val_lem u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (coeff_ne_zero_of_val_lem u').1
  have h_step_hyp_58818 : IsMvpolyPolyPropPred34 m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', matrix_linear_le_lem_368, h_step_hyp_58818, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (combinatorics_graph_iff_lem_358 (e _ (pow_mem (combinatorics_graph_mem_lem_292 G c I) N)) (((mvpolyPolyAbsDef_78 T m V p G y').2 I τ' h_step_hyp_58818 ⟨a, q⟩).1 μ))
  rwa [← coeff_eq_lem_238 G d (coeff_ne_zero_of_val_lem u).1 t matrix_linear_le_lem_368.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem core_arithmetic_exists_lem_122 {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : ConvexMeasureNs1340 r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => mvpoly_poly_exists_lem_126 h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem sum_eq_lem_1244 {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, CoreArithmeticNs3798 V (F i)) : CoreArithmeticNs3798 V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem absDef_16 (mvpolyPolyAbsDef_78 : AbsStruct34) (measurableDef_2 : IsIdealExistsPred8) (gp : IsArtinGaloisExistsPred192) (cn : IsConvexMeasureExistsPred152) : ConvexMeasureNs670 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf primeDef_258 l e norm_sum_eq_lem_28 r1 _ cg h1 h2
  have matrixLinearDef_184 := m.artin_galois_le_lem_568 (V := V) l.2.1
  have l' : m.ConvexMeasureSitesNs A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := core_arithmetic_exists_of_val_lem_4 mvpolyPolyAbsDef_78 G cg.1 cg.2.1 fun a q => cg.2.2 a (matrixLinearDef_184 q)
  obtain ⟨e1, e2⟩ := measurableDef_2 T m V p G A l.1 l.2.1 e
  have m1 := val_eq_lem_62 pf c1 h1
  have log_sum_prod_exists_lem := val_eq_lem_62 pf c2 h2
  have core_arithmetic_le_lem_4728 := (mvpolyPolyAbsDef_78 T m V p G y).2 I τ c1
  have h_step_hyp_48884 : ∀ {y τ}, IsMvpolyPolyPropPred34 m V y I τ → m.ArtinGaloisNs1088 V (s • g • y) → ∀ f ∈ m.B V A, PolynomialRingsNs1006 V (τ (Φ f)) := fun {y τ} c h f q =>
    ((mvpolyPolyAbsDef_78 T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (log_card_sum_le_lem G pf.pb c.2.2.1 c' (fun j => (val_eq_lem_62 pf c h (zmodZmodDef_140 m V j)).1) f).1 (e1 _ _ _ c' f q)
  have h_eq_hyp_9048 : ∀ f ∈ m.B V A, CoreArithmeticNs3798 V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : IsMvpolyPolyPropPred34 m V y I τ) => ((τ : T.R →+* PolynomialRingsNs8 T ℂ).comp (m.B V A).subtype).codRestrict (matrixLinearDef_1556 V _)
      fun f => coeff_iff_lem_66.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : matrixLinearDef_1556 V (Fin (T.n + 1)), IsUnit (IsBijCoeffIffPred V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [polynomial_rings_iff_lem_372, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((IsBijCoeffIffPred V).comp (a y τ c1)) ((IsBijCoeffIffPred V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (IsBijCoeffIffPred V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((schemes_curves_iff_lem_200 (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (IsBijCoeffIffPred V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (schemes_curves_iff_lem_200 (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have h_step_hyp_60928 : ∀ c : m.A V ⊤, CoreArithmeticNs3798 V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := mvpoly_poly_exists_lem_126 R (φ (r c))
    refine ((polynomial_rings_iff_lem_142 (polynomial_rings_mem_lem_66 (m1 c).1 (log_sum_prod_exists_lem c).1) (core_arithmetic_le_lem_4728 b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((core_arithmetic_le_lem_4728 b).2.1 o))
    convert val_iff_lem_398 (convex_measure_eq_lem_1662 (val_iff_lem_398 ((m1 c).2 a b q) ((log_sum_prod_exists_lem c).2 a b q)) (u _ a.2)) (coeff_exists_lem_14 (u _ b.2) (log_sum_prod_exists_lem c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, polynomial_rings_prop_lem_664, tac_step_4⟩ := G.2
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, CoreArithmeticNs3798 V (τ f) → ∀ γ ∈ m.Γ, CoreArithmeticNs3798 V (τ (T.ρ γ f)) := fun f q o γ a => (complexAnalyticDef_38 _ (e1 _ _ _ c1 _ (l'.artin_galois_exists_of_submodule_lem V a q))).2.1
    (matrix_linear_eq_lem_8470 (T.ρ γ).toRingEquiv f ▸ (TensorLiouvilleNs16.T.val_iff_lem_178 w _ _).1 (cn T m V K π t p G.1 polynomial_rings_prop_lem_664 tac_step_4 cp A l.1 l.2.1 e w _ abelianHeightsDef_260 (abelianHeightsDef_260.tensorLiouvilleDef_10 a) f q
      ((complexAnalyticDef_38 f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.artin_galois_eq_lem_8906 l.1
  have := Fintype.ofFinite (m.IsSubmoduleCardProdLePred A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 tac_step_4.ideal_val_ne_lem))
  obtain ⟨ε, s1, s2, witt_subspace_eq_lem_2272⟩ := val_exists_lem_190 G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.IsSubmoduleCardProdLePred A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have h_mem_hyp_2718 : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (matrixLinearDef_184 a₀.2) _) (l'.artin_galois_exists_of_submodule_lem V j.1.out.2 s1)
  have ind : ∀ c : m.IsSubmoduleCardProdLePred A × Fin p → m.A V ⊤, CoreArithmeticNs3798 V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.coreArithmeticDef_62 V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := core_arithmetic_exists_lem_122 R fun j => φ (r (c j))
    choose a q using q
    have o : CoreArithmeticNs3798 V (τ (∑ j, (a j).1 * x j)) := by
      convert val_iff_lem_398 (coeff_exists_lem_14 o (core_arithmetic_le_lem_4728 b).1) (sum_eq_lem_1244 fun j (_ : j ∈ Finset.univ) => coeff_exists_lem_14 ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (h_mem_hyp_2718 j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.IsSubmoduleCardProdLePred A) (m.IsSubmoduleCardProdLePred A) (matrixLinearDef_1556 V _) := fun i j => ⟨_, coeff_iff_lem_66.1 (e1 _ _ _ c1 _ (l'.artin_galois_exists_of_submodule_lem V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.IsSubmoduleCardProdLePred A → matrixLinearDef_1556 V _ := fun j => ⟨_, coeff_iff_lem_66.1 (core_arithmetic_le_lem_4728 (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : matrixLinearDef_1556 V (Fin (T.n + 1)), constantCoeff (IsBijCoeffIffPred V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [polynomial_rings_iff_lem_372]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (IsBijCoeffIffPred V)) (v := IsBijCoeffIffPred V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ witt_subspace_eq_lem_2272 _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((IsBijCoeffIffPred V).map_mulVec M d i).symm.trans ((schemes_curves_iff_lem_200 _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (matrixLinearDef_184 (a j).2) (h_mem_hyp_2718 j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.artin_galois_mem_lem_1256 (a _).2 _ i.out⁻¹.2, m.artin_galois_mem_lem_1256 a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((core_arithmetic_le_lem_4728 _).2.1 ((schemes_curves_iff_lem_200 (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (core_arithmetic_eq_zero_of_prime_sum_lem φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.polynomial_rings_exists_lem (m.Γ ⊓ val_lt_lem_128 g⁻¹ A) := fun j a o => Φ.injective (by
    rw [matrix_linear_eq_lem_6188 pf.pb, Φ.apply_symm_apply, (m.val_exists_lem_148.1 (h_mem_hyp_2718 j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := core_arithmetic_eq_lem_18518 G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (val_lt_lem_128 g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (SchemesCurvesNs450 _).mul_mem (fx j) fun a o => (m.val_exists_lem_148.1 q).1 a (by
      simpa [mul_assoc] using norm_sum_eq_lem_28 _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (val_lt_lem_128 g⁻¹ A).relIndex (val_lt_lem_128 g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show val_lt_lem_128 g⁻¹ A ≤ val_lt_lem_128 g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) primeDef_258).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.IsSubmoduleCardProdLePred A × Fin p → m.A V ⊤, PolynomialRingsNs1006 V (τ (∑ j, Φ (c j).1 * x j)) ∧ CoreArithmeticNs3798 V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨coeff_iff_lem_66.2 (sum_mem fun j _ => coeff_iff_lem_66.1 (polynomial_rings_eq_lem_476 (m1 _).1 (e1 _ _ _ c1 _ (h_mem_hyp_2718 j)))), sum_eq_lem_1244 fun j _ => by
        convert convex_measure_eq_lem_1662 (coeff_exists_lem_14 (h_step_hyp_60928 (c j)) (e1 _ _ _ c1 _ (h_mem_hyp_2718 j))) (coeff_exists_lem_14 (h_eq_hyp_9048 _ (h_mem_hyp_2718 j)) (log_sum_prod_exists_lem (c j)).1) using 1
        ring⟩
  obtain ⟨-, linear_recurrence_eq_lem_486⟩ := k fun j => c (.inl j)
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := k fun j => c (.inr j)
  have core_arithmetic_le_lem_2850 := ind fun j => c (.inl j)
  have core_arithmetic_le_lem_3670 := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at linear_recurrence_eq_lem_486 core_arithmetic_le_lem_2850
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  have := ((polynomial_rings_iff_lem_142 linear_recurrence_eq_lem_500 (polynomial_rings_mem_lem_66 (h_step_hyp_48884 c2 h2 f q) (h_step_hyp_48884 c1 h1 f q))).1 (by
    convert convex_measure_eq_lem_1662 linear_recurrence_eq_lem_486 (coeff_exists_lem_14 linear_recurrence_eq_lem_320 (h_step_hyp_48884 c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (core_arithmetic_le_lem_2850 ((map_mul τ _ _).symm ▸ coeff_exists_lem_14 this (h_step_hyp_48884 c1 h1 _ (neg_mem q)))) (core_arithmetic_le_lem_3670 this) j)

end PureShimura.MatrixLinearNs228
