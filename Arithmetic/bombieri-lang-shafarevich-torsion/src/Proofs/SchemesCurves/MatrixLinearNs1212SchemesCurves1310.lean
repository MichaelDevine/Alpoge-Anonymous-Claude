module
public import Proofs.AbelianHeights.MatrixLinearNs1212AbelianHeightsStruct122

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212

open NumberField IsDedekindDomain

theorem schemes_curves_prop_lem_1310 (hF : AbelianHeightsStruct122) (hA : MatrixLinearNs1828) (hV : IsIdealPrimeInjExistsPred)
    (hW : PrimeSpectrumIdealValStruct) (hI : IsAbelianHeightsEqPred886) : MatrixLinearNs1212 := by
  intro L K _ _ _ _ g w O T hO L' K' _ _ _ _ _ _ w' hc hw
  obtain ⟨⟨zmodDef_48, h_step_hyp_24584, h_mem_hyp_3848⟩, h_step_hyp_28640, hmem, hindep, h_mem_hyp_2074⟩ := hO
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) with h_step_hyp_60346
  obtain ⟨h_step_hyp_38150, h_step_hyp_25740, h_ne_zero_hyp_666⟩ := hA L K L' K' w w' O h_mem_hyp_3848 h_step_hyp_24584 h_step_hyp_28640 hc hw
  have hinj : Function.Injective (algebraMap (𝓞 L') K') := by
    rw [IsScalarTower.algebraMap_eq (𝓞 L') L' K']
    exact (algebraMap L' K').injective.comp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨P, hP, hPQ, h_step_hyp_5184⟩ :=
    hV hF (𝓞 L') K' A w'.asIdeal hinj w'.isMaximal w'.ne_bot
      (Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot) h_step_hyp_38150 h_step_hyp_25740 h_ne_zero_hyp_666
  have hunit : ∀ y : P.primeCompl, IsUnit (A.val y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    rw [show (y : A) = 0 from Subtype.ext h]
    exact P.zero_mem
  let ι : Localization.AtPrime P →ₐ[𝓞 L'] K' := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
  have hι : ∀ a : A, ι (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hunit a
  have h_step_hyp_10162 : ∀ (a : A) (s : P.primeCompl), ι (IsLocalization.mk' _ a s) = (a : K') / (s : K') := by
    intro a s
    have hs : ((s : A) : K') ≠ 0 := (hunit s).ne_zero
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
    rw [map_mul, hι, hι] at h
    exact eq_div_of_mul_eq hs h
  have h_inj_hyp_116 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero ι]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx ⊢
    rw [h_step_hyp_10162, div_eq_zero_iff] at hx
    rcases hx with h | h
    · rw [show a = 0 from Subtype.ext h, IsLocalization.mk'_zero]
    · exact absurd h (hunit s).ne_zero
  have h_mem_hyp_1418 : ∀ x ∈ A, x ∈ ι.range := fun x hx => (AlgHom.mem_range ι).mpr ⟨algebraMap A _ ⟨x, hx⟩, hι _⟩
  have hφA : ∀ x ∈ O, algebraMap K K' x ∈ A := fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have polynomial_rings_eq_lem_148 : Subfield.closure (A : Set K') = ⊤ := by
    rw [eq_top_iff, ← hc.2.2, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') l
      rw [map_div₀]
      refine Subfield.div_mem _ (Subfield.subset_closure ?_) (Subfield.subset_closure ?_) <;>
        rw [← IsScalarTower.algebraMap_apply] <;> exact A.algebraMap_mem _
    · rcases zmodDef_48 k with hk | hk
      · exact Subfield.subset_closure (hφA k hk)
      · rw [← inv_inv k, map_inv₀]
        exact Subfield.inv_mem _ (Subfield.subset_closure (hφA _ hk))
  have h_eq_hyp_7502 : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, a / b = x := by
    intro x
    have hx : x ∈ Subfield.closure (A : Set K') := by rw [polynomial_rings_eq_lem_148]; exact Subfield.mem_top x
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have mvpoly_poly_supp_mem_lem_114 : Subring.closure (A : Set K') = A.toSubring := Subring.closure_eq A.toSubring
    rw [mvpoly_poly_supp_mem_lem_114] at ha hb
    exact ⟨a, ha, b, hb, rfl⟩
  have h_step_hyp_52452 : ∀ x : K', x ∈ ι.range ∨ x⁻¹ ∈ ι.range := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := h_eq_hyp_7502 x
    obtain ⟨c, hc' | hc'⟩ :=
      ValuationRing.cond (algebraMap A (Localization.AtPrime P) ⟨a, ha⟩) (algebraMap A _ ⟨b, hb⟩)
    · right
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [inv_div, ← h, mul_div_cancel_left₀ _ ha0]⟩
    · left
      by_cases polynomial_rings_eq_lem_496 : b = 0
      · simp [polynomial_rings_eq_lem_496]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [← h, mul_div_cancel_left₀ _ polynomial_rings_eq_lem_496]⟩
  let IsMultiplicativeSpectrumPoint : K' → Prop := fun f => ∃ c : Fin g → K', (∀ i, c i ∈ ι.range) ∧
    KaehlerDifferential.D L' K' f = ∑ i, c i • KaehlerDifferential.D L' K' (algebraMap K K' (T i))
  have h_step_hyp_63192 : ∀ f h, IsMultiplicativeSpectrumPoint f → IsMultiplicativeSpectrumPoint h → IsMultiplicativeSpectrumPoint (f + h) := by
    rintro f h ⟨c, hc1, norm_le_lem_26⟩ ⟨d, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩
    refine ⟨c + d, fun i => add_mem (hc1 i) (core_arithmetic_eq_lem_3242 i), ?_⟩
    simp only [map_add, norm_le_lem_26, has_deriv_eq_lem_62, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have h_step_hyp_60222 : ∀ f h, f ∈ ι.range → h ∈ ι.range → IsMultiplicativeSpectrumPoint f → IsMultiplicativeSpectrumPoint h → IsMultiplicativeSpectrumPoint (f * h) := by
    rintro f h hf hh ⟨c, hc1, norm_le_lem_26⟩ ⟨d, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩
    refine ⟨fun i => f * d i + h * c i,
      fun i => add_mem (mul_mem hf (core_arithmetic_eq_lem_3242 i)) (mul_mem hh (hc1 i)), ?_⟩
    rw [Derivation.leibniz, norm_le_lem_26, has_deriv_eq_lem_62, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_smul, mul_smul]
  have h_mem_hyp_3180 : ∀ s, s⁻¹ ∈ ι.range → IsMultiplicativeSpectrumPoint s → IsMultiplicativeSpectrumPoint s⁻¹ := by
    rintro s hs ⟨c, hc1, norm_le_lem_26⟩
    refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => mul_mem (neg_mem (pow_mem hs 2)) (hc1 i), ?_⟩
    rw [Derivation.leibniz_inv, norm_le_lem_26, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul]
  have h_step_hyp_45274 : ∀ r : 𝓞 L', IsMultiplicativeSpectrumPoint (algebraMap (𝓞 L') K' r) := by
    intro r
    refine ⟨0, fun i => zero_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', Derivation.map_algebraMap]
    simp
  have h_mem_hyp_3486 : ∀ o ∈ O, IsMultiplicativeSpectrumPoint (algebraMap K K' o) := by
    intro o ho
    obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := h_mem_hyp_2074 o ho
    letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
    haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
    haveI : SMulCommClass L' K K' := ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
    refine ⟨fun i => algebraMap K K' (a i), fun i => h_mem_hyp_1418 _ (hφA _ (polynomial_rings_lt_lem_106 i)), ?_⟩
    have h := congrArg (KaehlerDifferential.map L L' K K') matrix_linear_eq_lem_2406
    rw [KaehlerDifferential.map_D, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  have hSA : ∀ x ∈ A, IsMultiplicativeSpectrumPoint x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨o, ho, rfl⟩ := hx
      exact h_mem_hyp_3486 o ho
    | algebraMap r => exact h_step_hyp_45274 r
    | add x y _ _ hx hy => exact h_step_hyp_63192 x y hx hy
    | mul x y hx' hy' hx hy => exact h_step_hyp_60222 x y (h_mem_hyp_1418 x hx') (h_mem_hyp_1418 y hy') hx hy
  refine ⟨ι.range, ⟨⟨h_step_hyp_52452, ?_, ?_⟩, ?_, fun i => h_mem_hyp_1418 _ (hφA _ (hmem i)), hI L K L' K' T hc hindep, ?_⟩,
    fun x hx => h_mem_hyp_1418 _ (hφA x hx)⟩
  · haveI : Algebra.EssFiniteType A (Localization.AtPrime P) :=
      Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
    haveI : Algebra.EssFiniteType (𝓞 L') (Localization.AtPrime P) :=
      Algebra.EssFiniteType.comp (𝓞 L') A _
    exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjective ι h_inj_hyp_116)).mp inferInstance
  · haveI : Algebra.FormallySmooth A (Localization.AtPrime P) :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    haveI : Algebra.FormallySmooth (𝓞 L') (Localization.AtPrime P) :=
      Algebra.FormallySmooth.comp (𝓞 L') A _
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofInjective ι h_inj_hyp_116)
  · intro c
    let V : ValuationSubring L' :=
      { (ι.range.toSubring).comap (algebraMap L' K') with
        mem_or_inv_mem' := fun x => by
          rcases h_step_hyp_52452 (algebraMap L' K' x) with h | h
          · exact Or.inl h
          · exact Or.inr (show algebraMap L' K' x⁻¹ ∈ ι.range by rw [map_inv₀]; exact h) }
    refine hW L' w' V (fun r => ?_) (fun r hr x hx h1 => ?_) c
    · have h := ι.range.algebraMap_mem r
      rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'] at h
      exact h
    · have hx' : algebraMap L' K' x ∈ ι.range := hx
      obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hx'
      have h_poly_hyp_56 : algebraMap (𝓞 L') A r ∈ P := by
        rw [← Ideal.mem_comap, hPQ]
        exact hr
      have h2 : algebraMap (𝓞 L') K' r * algebraMap L' K' x = 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', ← map_mul]
        exact (congrArg (algebraMap L' K') h1).trans (map_one _)
      have h_step_hyp_38542 : IsUnit (algebraMap (𝓞 L') (Localization.AtPrime P) r) := by
        refine isUnit_iff_exists_inv.mpr ⟨y, h_inj_hyp_116 ?_⟩
        rw [map_mul, map_one, hy, AlgHom.commutes, h2]
      rw [IsScalarTower.algebraMap_apply (𝓞 L') A (Localization.AtPrime P)] at h_step_hyp_38542
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp h_step_hyp_38542 h_poly_hyp_56
  · intro f hf
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range ι).mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    dsimp only
    have h_mem_hyp_2552 : ((s : A) : K')⁻¹ ∈ ι.range :=
      (AlgHom.mem_range ι).mpr ⟨IsLocalization.mk' _ (1 : A) s, by rw [h_step_hyp_10162]; simp⟩
    rw [h_step_hyp_10162, div_eq_mul_inv]
    exact h_step_hyp_60222 _ _ (h_mem_hyp_1418 _ a.2) h_mem_hyp_2552 (hSA _ a.2) (h_mem_hyp_3180 _ h_mem_hyp_2552 (hSA _ s.1.2))

end Arithmetic2.AbelianHeights.Neron.MatrixLinearNs1212
