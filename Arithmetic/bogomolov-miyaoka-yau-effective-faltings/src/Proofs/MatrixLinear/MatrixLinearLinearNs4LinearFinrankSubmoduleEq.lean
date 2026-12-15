import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearLinearNs4

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem finrank_submodule_eq_lem_26 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem matrix_linear_lt_of_submodule_lem_4 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {v : V}
    (core_arithmetic_eq_lem_15176 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 v (by rw [hs]; exact core_arithmetic_eq_lem_15176)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem matrix_linear_le_lem_744 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) :
    coreArithmeticDef_68 ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, core_arithmetic_eq_lem_15176, rfl, rfl⟩

theorem linear_recurrence_eq_lem_784 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    coreArithmeticDef_68 ν f W y = coreArithmeticDef_68 ν f Y y := by
  unfold coreArithmeticDef_68
  congr 1
  ext s
  constructor
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, rfl⟩
    exact ⟨v, hYX v core_arithmetic_eq_lem_15176 (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, rfl⟩
    exact ⟨v, hY core_arithmetic_eq_lem_15176, hfv, rfl⟩

end Linear

theorem matrix_linear_le_lem_2322 {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem matrix_linear_finite_of_submodule_lem_4 {V : Type} [AddCommGroup V] [Module Ω V] {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : MatrixLinearLocalNs ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem artin_galois_prop_lem_1338 (hM : ArtinGaloisStruct258) (hb : CoreArithmeticValuesNs L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) : submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [matrixLinearDef_900]
  have h2 : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [convex_measure_eq_lem_7024, matrixLinearDef_900]
  unfold submoduleDef_78
  rw [h2]
  rw [h1] at h
  exact h

theorem finrank_eq_of_submodule_lem_10 (hQ : SubmoduleStruct38) (hb : CoreArithmeticValuesNs L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : MatrixLinearLocalNs ν U) (hS : S ≤ U) :
    MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) S.mkQ U) (U.map S.mkQ) ∧
      submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) S.mkQ U) (U.map S.mkQ) = submoduleDef_78 ν U - submoduleDef_78 ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := matrix_linear_finite_of_submodule_lem_4 hU
  have hr := finrank_submodule_eq_lem_26 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem matrix_linear_eq_of_submodule_lem_86 (hQ : SubmoduleStruct38) (hD : SubmoduleStruct86) (hb : CoreArithmeticValuesNs L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : MatrixLinearLocalNs ν W)
    (hS : S ≤ W) (hn : IsFinrankSubmoduleLePred8 ν W a) : IsFinrankSubmoduleLePred8 (fun b => coreArithmeticDef_68 (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold IsFinrankSubmoduleLePred8
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have h_sum_eq_hyp_14 : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : MatrixLinearLocalNs ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := finrank_eq_of_submodule_lem_10 hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := finrank_eq_of_submodule_lem_10 hQ hb ν hY h_sum_eq_hyp_14
  have hc : submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) S.mkQ W) X =
      submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    artin_galois_eq_of_submodule_lem_18 fun b y hy => linear_recurrence_eq_lem_784 (ν b) S.mkQ hYW (fun v core_arithmetic_eq_lem_15176 hfv => ⟨core_arithmetic_eq_lem_15176, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem matrix_linear_prop_of_submodule_lem_8 (hN : ArtinGaloisStruct36) (hM : ArtinGaloisStruct258) (hD : SubmoduleStruct86) (hL : SubmoduleStruct34) (hQ : SubmoduleStruct38)
    (h_step_hyp_26678 : SubmoduleStruct78) (hS : FinrankSubmoduleStruct10) (hb : CoreArithmeticValuesNs L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : MatrixLinearLocalNs ν' W') (hn' : IsFinrankSubmoduleLePred8 ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (h_step_hyp_53394 : ArtinGaloisDefsNs6 L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → MatrixLinearLocalNs ν W → IsFinrankSubmoduleLePred8 ν W a →
      MatrixLinearLocalNs h_step_hyp_53394 (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_hyp_53394 b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ submoduleDef_78 h_step_hyp_53394 (Submodule.map₂ g W W') := by
  have := matrix_linear_finite_of_submodule_lem_4 hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν h_step_hyp_53394 g W hr hW hn hU hg
    have := matrix_linear_finite_of_submodule_lem_4 hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, artin_galois_prop_lem_1338 hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν h_step_hyp_53394 g W hr hW hn hU hg
    have := matrix_linear_finite_of_submodule_lem_4 hW
    have h_prod_ne_zero_hyp_6 : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, h_step_hyp_192, abs_sum_le_lem_246, h_eq_hyp_6104⟩ := hS L Ω t hb V V V ν W ε hW h_prod_ne_zero_hyp_6 hε
    have h_step_hyp_49996 : -a ≤ submoduleDef_78 ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [artin_galois_prop_lem_1338 hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have h_le_hyp_5930 : -a - ε ≤ submoduleDef_186 ν v := by linarith
    have h_step_hyp_44378 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g h_step_hyp_192 hx
    have hA₁ : MatrixLinearLocalNs h_step_hyp_53394 (W'.map (g v)) := hD L Ω t hb V'' V'' V'' h_step_hyp_53394 _ _ hU h_step_hyp_44378
    have h_step_hyp_45128 := hL L Ω t hb V V V ν W v hW h_step_hyp_192 abs_sum_le_lem_246
    have mvpoly_poly_coeff_eq_lem_106 := h_step_hyp_26678 L Ω t hb V' V'' V' ν' h_step_hyp_53394 (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => matrix_linear_lt_of_submodule_lem_4 (hW.1 b) h_step_hyp_192 abs_sum_le_lem_246) h_step_hyp_45128.1 (fun b v' hv' => hg b v h_step_hyp_192 v' hv')
    have hr₁ := finrank_submodule_eq_lem_26 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have h_nat_deg_hyp_24 : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ submoduleDef_78 h_step_hyp_53394 (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have h_eq_hyp_9068 : submoduleDef_186 ν v = integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (ν b v) := rfl
      rw [← h_eq_hyp_9068] at mvpoly_poly_coeff_eq_lem_106
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have h_step_hyp_48220 : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have h_mem_hyp_508 : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', h_step_hyp_48220 v' hv']
    have h_submodule_hyp_64 : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [h_mem_hyp_508 w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← h_mem_hyp_508 w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have h_le_hyp_13786 : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr h_step_hyp_192
    obtain ⟨h_step_hyp_51762, -, derivDef_32⟩ := finrank_eq_of_submodule_lem_10 hQ hb ν hW h_le_hyp_13786
    obtain ⟨hAU, h_step_hyp_13650, matrix_linear_eq_lem_1834⟩ := finrank_eq_of_submodule_lem_10 hQ hb h_step_hyp_53394 hU h_step_hyp_44378
    have h_finrank_hyp_28 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [derivDef_32, hr, finrank_span_singleton abs_sum_le_lem_246]
        push_cast
        ring
      exact_mod_cast h1
    have h_eq_hyp_72 := matrix_linear_eq_of_submodule_lem_86 hQ hD hb ν hW h_le_hyp_13786 hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        coreArithmeticDef_68 (h_step_hyp_53394 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          coreArithmeticDef_68 (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, h_step_hyp_28500⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).prop_fld_1910 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← h_step_hyp_28500, ← hfw, h_mem_hyp_508 w v' hv']
      exact (matrix_linear_le_lem_744 _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← h_submodule_hyp_64] at hAU h_step_hyp_13650 matrix_linear_eq_lem_1834
    have h_eq_hyp_6674 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => coreArithmeticDef_68 (ν b) (Ω ∙ v).mkQ W)
      (fun b => coreArithmeticDef_68 (h_step_hyp_53394 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) h_finrank_hyp_28 h_step_hyp_51762 h_eq_hyp_72 hAU hbound
    rw [h_step_hyp_13650, matrix_linear_eq_lem_1834] at h_eq_hyp_6674
    linarith

end IsPrimeSpectrumIdealNormIdealExistsPred50

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearLinearNs4

namespace Arithmetic2.CoreArithmeticNs3662

open Module MatrixLinearLinearNs4

theorem matrix_linear_eq_lem_12206 : IsArtinGaloisEqPred582 := by
  intro hN hM hD _ hL hQ h_step_hyp_26678 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' h_step_hyp_53394 f W W' a a' hW hW'
    hU hf hn hn'
  unfold IsFinrankSubmoduleLePred8
  intro U' hU'
  obtain ⟨h_le_hyp_10526, h_diff_hyp_96, hrq⟩ := finrank_eq_of_submodule_lem_10 hQ hb h_step_hyp_53394 hU hU'
  rw [Submodule.map_map₂] at h_le_hyp_10526 h_diff_hyp_96 hrq
  rw [← hrq, ← h_diff_hyp_96]
  refine matrix_linear_le_lem_2322 (Nat.cast_nonneg _) fun ε hε => ?_
  refine matrix_linear_prop_of_submodule_lem_8 hN hM hD hL hQ h_step_hyp_26678 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn h_le_hyp_10526 fun b v core_arithmetic_eq_lem_15176 v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (matrix_linear_le_lem_744 _ _ _ (Submodule.apply_mem_map₂ f core_arithmetic_eq_lem_15176 hv')).trans (hf b v core_arithmetic_eq_lem_15176 v' hv')

end Arithmetic2.CoreArithmeticNs3662
