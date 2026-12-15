import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsAlgNsAlgCoreArithmeticEq

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory
open Filter hiding map
namespace ProjectiveVarieties.B

theorem polynomial_rings_eq_lem_2954 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred1292 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z _ hp hp₂
  have matrix_det_eq_lem_252 := o.polynomial_rings_le_lem_78
  have h_eq_hyp_316 := o.val_fld_404
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, MatrixLinearNs948, hT⟩ := o.val_fld_5356 _ _ _ _ _ E _ G' hp.lin_indep_exists_lem
  refine ⟨T, MatrixLinearNs948, fun A τ₁ y₁ G₁ val_fld_2232 P₁ P₃ fg combinatoricsGraphDef_604 hτ hy _ hG' hP _ => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have matrix_linear_le_lem_2338 := (hT A _ val_fld_2232 inj (fun t ht => ⟨⟨t, combinatoricsGraphDef_604 ht⟩, rfl⟩) hG').2.1
  subst hP hG'
  let j : A →ₐ[k] L := (IsScalarTower.toAlgHom k E L).comp A.val
  have coreArithmeticDef_1900 (f : CombinatoricsGraphNs8 N' A) : eval₂ (algebraMap E L) z (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) z f := eval₂_map _ _ _ _
  have IsSubmoduleIffPred42 : A₀ ≤ A := hr.gen ▸ Algebra.adjoin_le (Set.range_subset_iff.2 fun i => hy i ▸ (y₁ i).2)
  have h_step_hyp_10864 : IsTranscendenceBasis k (Sum.elim (fun i => algebraMap E L (τ i)) η) := by
    convert (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 (hb.basis.sumElim_comp hg.basis) using 1
    ext (i | i) <;> rfl
  have one' (β : Fin q) (t : Fin (m + 1)) : ∃ c : NNReal, ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (V : ℕ → Set ((Fin p → ℂ) × (Fin r × Fin n → ℂ)))
      (w : ℕ → (Fin p → ℂ) × (Fin r × Fin n → ℂ) → Fin N' → ℂ), IsDiffOnDiffMemPred τ₁ U Φ →
      (∀ i, MeasurableSet (V i) ∧ ∀ s ∈ V i, s.1 ∈ U ∧ AnalyticAt ℂ (w i) s ∧ eval₂ (Φ s.1 : A →+* ℂ) (w i s) (P₁.h β) ≠ 0 ∧
        (∀ᶠ s' in 𝓝 s, ArtinGaloisNs2186 (gen val_fld_2232) (Φ s'.1 : A →+* ℂ) (w i s')) ∧ ∀ i', ∀ s' ∈ V i', ∀ u : ℂ, s'.1 = s.1 → w i' s' = u • w i s → i' = i ∧ s' = s) →
      ∑' i, ∫⁻ s in V i, ‖P₁.sum_eq_lem_32 (Φ s.1 : A →+* ℂ) β (w i s) (fun a => fderiv ℂ (w i) s (0, Pi.single a 1)) * Φ s.1 (mvpoly_poly_eq_lem y₁ t ^ κ)‖ₑ ^ 2 ≤ c := by
    by_cases hz : P₁.h β = 0
    · refine ⟨0, fun U Φ V w _ hV => ?_⟩
      have : ∀ i, V i = ∅ := fun i => Set.eq_empty_of_forall_notMem fun s hs => ((hV i).2 s hs).2.2.1 (by rw [hz, eval₂_zero])
      simp [this]
    obtain ⟨h1, h2, h3⟩ := hp.hom β
    obtain ⟨v1, -, v3⟩ := hp.val β fun u => hz (map_injective _ inj (u.trans (map_zero _).symm))
    have e0 : 0 < e' := hp.pos
    let ψ : Fin r × Fin n → CombinatoricsGraphNs8 N' A := fun v => P₁.ψ β v.1 (S β v.1 v.2)
    have hh : (P₁.h β).IsHomogeneous e' := .of_map inj h1
    have hgm : ∀ s, (PolynomialRingsAlgNs.artinGaloisDef_1108 e' (P₁.u β) ψ s).IsHomogeneous e' := by
      rintro (s | _ | s)
      · have := (isHomogeneous_X A s.1).mul (isHomogeneous_X_pow (R := A) s.2 (e' - 1))
        rwa [Nat.add_sub_cancel' e0] at this
      · exact .of_map inj h2
      · exact .of_map inj ((h3 s.1).2 _)
    have h0 : eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 := coreArithmeticDef_1900 _ ▸ v1
    let ρ₀ : MvPolynomial _ A →ₐ[k] L := aevalTower j fun s => eval₂ (j : A →+* L) z (PolynomialRingsAlgNs.artinGaloisDef_1108 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β)
    have matrix_linear_eq_lem_5424 (c : A) : ρ₀ (C c) = j c := aevalTower_C _ _ _
    have matrix_linear_eq_lem_2478 (s) : ρ₀ (X s) = eval₂ (j : A →+* L) z (PolynomialRingsAlgNs.artinGaloisDef_1108 e' (P₁.u β) ψ s) / eval₂ (j : A →+* L) z (P₁.h β) := aevalTower_X _ _ _
    have sj := ρ₀.rangeRestrict_surjective
    have fr : IsFractionRing ρ₀.range L := by
      refine PolynomialRingsAlgNs.mvpoly_poly_exists_lem_126 _ (fun u => ?_) _ ?_ hp.top
      · have := hr.mvpoly_poly_exists_lem_126
        obtain ⟨a', b', -, rfl⟩ := IsFractionRing.div_surjective A₀ u
        exact ⟨_, ⟨_, matrix_linear_eq_lem_5424 ⟨a', IsSubmoduleIffPred42 a'.2⟩⟩, _, ⟨_, matrix_linear_eq_lem_5424 ⟨b', IsSubmoduleIffPred42 b'.2⟩⟩, map_div₀ _ _ _⟩
      · rintro _ ⟨i, i', rfl⟩
        refine ⟨_, ⟨_, matrix_linear_eq_lem_2478 (.inl (i, i'))⟩, _, ⟨_, matrix_linear_eq_lem_2478 (.inl (i', i'))⟩, ?_⟩
        simp only [PolynomialRingsAlgNs.artinGaloisDef_1108, Sum.elim_inl, eval₂_mul, eval₂_pow, eval₂_X]
        by_cases z0 : z i' = 0
        · simp [z0]
        · field_simp
    have h_step_hyp_23474 : ρ₀.range.FG := by
      have f1 : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 fg
      have f2 : Algebra.FiniteType k (MvPolynomial (Fin N' × Fin N' ⊕ Option (Fin r × Fin n)) A) := f1.trans inferInstance
      exact (Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ sj)
    let ζ : Fin p ⊕ Fin r × Fin n → ρ₀.range := fun s => ρ₀.rangeRestrict (Sum.elim (fun i => C (τ₁ i)) (fun v => X (.inr (some v))) s)
    have matrix_linear_mem_lem_1776 (i) : (ζ (.inl i) : L) = algebraMap E L (τ i) := (matrix_linear_eq_lem_5424 _).trans (congrArg _ (hτ i))
    have matrix_linear_ne_zero_lem_38 (v) : (ζ (.inr v) : L) = (P₁.complexAnalyticDef_134 (A.val : A →+* E)).IsConvexMeasureExistsPred2 (algebraMap E L) β z v.1 (S β v.1 v.2) := (matrix_linear_eq_lem_2478 _).trans (congrArg₂ _ (coreArithmeticDef_1900 _).symm (coreArithmeticDef_1900 _).symm)
    have dt : ρ₀ (X (.inr none)) * (Matrix.of fun s s' => D s (ζ s')).det = ω := by
      rw [PolynomialRingsAlgNs.core_arithmetic_eq_lem_17920 _ fun s i => (congrArg (D s) (matrix_linear_mem_lem_1776 i)).trans (hg.dual s (.inl i)), ← v3]
      exact congrArg₂ _ ((matrix_linear_eq_lem_2478 _).trans (congrArg₂ _ (coreArithmeticDef_1900 _).symm (coreArithmeticDef_1900 _).symm)) (congrArg _ (Matrix.ext fun s s' => congrArg (D _) (matrix_linear_ne_zero_lem_38 s')))
    have d0 := right_ne_zero_of_mul (dt ▸ hg.ne)
    obtain ⟨D', d1, d2⟩ := PolynomialRingsAlgNs.matrixDef_10 D (fun s => ζ s) d0
    have sumDef_444 : j (mvpoly_poly_eq_lem y₁ t) = algebraMap E L (mvpoly_poly_eq_lem y t) := by
      refine Fin.cases ((map_one j).trans (map_one _).symm) (fun i => ?_) t
      exact congrArg (algebraMap E L) (hy i)
    obtain ⟨c, hc⟩ := h_eq_hyp_316 k L _ ρ₀.range ζ D' (ρ₀.rangeRestrict (X (.inr none) * C (mvpoly_poly_eq_lem y₁ t ^ κ))) h_step_hyp_23474 (PolynomialRingsAlgNs.MatrixLinearStruct10 (o.val_fld_4424 k L).1 D _ _ h_step_hyp_10864 hg.dual d0) d1 fun O hO => by
      obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := hg.reg t O hO
      refine ⟨u, u1, ?_⟩
      rw [← d2, ← dt, mul_right_comm, map_mul, map_mul O.valuation (Matrix.det _)] at core_arithmetic_eq_lem_20322
      refine le_of_eq_of_le (congrArg _ ?_) (le_of_mul_le_mul_right core_arithmetic_eq_lem_20322 (zero_lt_iff.2 ((map_ne_zero _).2 d0)))
      change ρ₀ _ = _
      rw [map_mul, matrix_linear_eq_lem_5424, map_pow, sumDef_444]
    refine ⟨c, PolynomialRingsAlgNs.matrix_linear_prop_of_matrix_lem (e := e') (P₁.h β) (P₁.u β) ψ τ₁ _ (ArtinGaloisNs2186 (gen val_fld_2232)) (fun _ _ g => g.1) _ sj (fun φ w g polynomial_rings_lt_lem_158 Q CoreArithmeticNs3418 => ?_) c hc⟩
    obtain ⟨s, f, f1, f2⟩ := PolynomialRingsAlgNs.IsMvpolyPolySuppLePred16 hh hgm Q
    have linear_recurrence_eq_lem_228 : eval₂ (j : A →+* L) z f = 0 := (f2 L _ z h0).symm.trans (mul_eq_zero_of_left (congrArg Subtype.val CoreArithmeticNs3418) _)
    have linear_recurrence_eq_lem_836 := matrix_det_eq_lem_252 _ _ A E _ _ val_fld_2232 f inj matrix_linear_le_lem_2338 ((hp.generic.2 _ _ (f1.map _)).2 ((coreArithmeticDef_1900 f).trans linear_recurrence_eq_lem_228)) ℂ φ w g
    exact (mul_eq_zero.1 ((f2 ℂ φ w polynomial_rings_lt_lem_158).trans linear_recurrence_eq_lem_836)).resolve_right (pow_ne_zero _ polynomial_rings_lt_lem_158)
  choose c hc using one'
  obtain ⟨B, hB⟩ := PolynomialRingsAlgNs.core_arithmetic_exists_of_log_surj_lem (X := (Fin p → ℂ) × (Fin r × Fin n → ℂ)) κ c
  refine ⟨B, fun U Φ V w β hU hV => le_of_eq_of_le ?_ (hB V β (fun b i s => P₁.sum_eq_lem_32 (Φ s.1 : A →+* ℂ) b (w i s) fun a => fderiv ℂ (w i) s (0, Pi.single a 1))
    (fun t s => Φ s.1 (mvpoly_poly_eq_lem y₁ t)) (fun i t => ?_) fun b t => ?_)⟩
  · simp only [mvpoly_poly_eq_lem, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_one, norm_one, one_pow]
  · refine (ContinuousOn.aemeasurable (fun s hs => ContinuousAt.continuousWithinAt ?_) (hV i).1).enorm.pow_const 2
    obtain ⟨a1, a2, a3, -⟩ := (hV i).2 s hs
    have core_arithmetic_mem_of_det_lem (c : A) : AnalyticAt ℂ (fun u : (Fin p → ℂ) × (Fin r × Fin n → ℂ) => (Φ u.1 : A →+* ℂ) c) s :=
      AnalyticAt.comp (g := fun u => Φ u c) (hU.2.1 c _ a1) analyticAt_fst
    exact (PolynomialRingsAlgNs.cont_deriv_eq_of_mvpoly_poly_lem core_arithmetic_mem_of_det_lem a2 _ _ _ a3 _).mul ((core_arithmetic_mem_of_det_lem _).continuousAt.pow κ)
  · simp only [← map_pow]
    refine hc b t U Φ (fun i => {s ∈ V i | β i = b}) w hU fun i => ⟨(hV i).1.inter (.const _), fun s hs => ?_⟩
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (hV i).2 s hs.1
    exact ⟨a1, a2, hs.2 ▸ a3, polynomial_rings_le_lem_1128, fun i' s' h' => polynomial_rings_le_lem_1056 i' s' h'.1⟩

end ProjectiveVarieties.B
