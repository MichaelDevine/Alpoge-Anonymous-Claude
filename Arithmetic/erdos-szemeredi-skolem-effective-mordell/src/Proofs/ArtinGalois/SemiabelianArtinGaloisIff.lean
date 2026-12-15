import Proofs.CoreArithmetic.CoreArithmeticNs1056CoreArithmeticEq
import Proofs.ArtinGalois.SemiabelianArtinGaloisStruct584

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open NumberField Neron Module Arithmetic2.AbelianHeights.Dual CoreArithmeticNs2408 Arithmetic2.CoreArithmeticNs1306 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1056

theorem artin_galois_iff_lem_292 {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : AbelianVariety L} {g : ℕ}
    (hg : A.dim = g) (m : AbelianHeightsNs168 L A.SchemesCurvesStruct8 g) (hm : m.Regular2) {𝒢 𝒩 : SchemesCurvesNs618 A (𝓞 L)}
    (h : IsArtinGaloisPropPred92 𝒢) (hN : 𝒩.IsSchemeExistsPred2 ∨ 𝒩 = 𝒢) (H : ℝ) :
    IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L A.SchemesCurvesStruct8)) H ↔ IsAbelianHeightsEqPred10 m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact core_arithmetic_eq_lem_5076 L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, polynomial_rings_iff_lem_290, bound⟩ := core_arithmetic_eq_lem_18862 L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := SchemesCurvesNs210.schemes_curves_eq_lem_2838 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.SchemesCurvesStruct8 Ω[A.SchemesCurvesStruct8⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [CoreArithmeticNs1452.core_arithmetic_eq_lem_14846 L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := core_arithmetic_eq_lem_23992 L _ F _ ψ hψ _ m polynomial_rings_iff_lem_290
  refine ⟨core_arithmetic_eq_lem_25180 _ L _ m _ H (core_arithmetic_eq_lem_4494 L _ F _ ψ hψ _ m polynomial_rings_iff_lem_290) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L A.SchemesCurvesStruct8)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact WittSubspaceIdealsNs.matrix_linear_eq_lem_11186 _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact WittSubspaceIdealsNs.matrix_linear_prop_lem_244 (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact WittSubspaceIdealsNs.abelian_heights_prop_lem_114 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine core_arithmetic_eq_lem_9824 L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := schemes_curves_eq_lem_3956 L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact schemes_curves_eq_lem_222 L _ _ O _ rank hO fun O' h_eq_hyp_4800 le => hc O' h_eq_hyp_4800 fun r => le (hR r)

theorem artin_galois_eq_lem_1744 (q : ArtinGaloisStruct4) : DegreeIsStable := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := core_arithmetic_eq_lem_16520 L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := core_arithmetic_eq_lem_18862 L A' m₀ hm₀
  set φ := algebraMap A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8 with hφ
  have low := core_arithmetic_eq_lem_548 K _ F _ _ (CoreArithmeticNs2758.artin_galois_prop_lem_988 hC hψ) _ m.coeff fun j => m.coord j
  have high := core_arithmetic_eq_lem_548 L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨wittSumDef_2, h_mvpoly_poly_hyp_122⟩ := (core_arithmetic_eq_lem_14966 K _ _).1 m
  have bL := high.1.2 (low.1.1 wittSumDef_2)
  have c₀ : (m.coeff : A.SchemesCurvesStruct8) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((core_arithmetic_eq_lem_14966 L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← h_mvpoly_poly_hyp_122, ← ((core_arithmetic_eq_lem_14966 L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 wittSumDef_2 c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.SchemesCurvesStruct8 E] [Algebra A'.SchemesCurvesStruct8 E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.primeSpectrumCoeffDef L' E = m.primeSpectrumCoeffDef L' E := by
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : IsSchemesCurvesPropPred32 m' s H ↔ IsSchemesCurvesPropPred32 m s H := by
    unfold IsSchemesCurvesPropPred32
    simp only [hs]
    rw [← CoreArithmeticNs2758.finrank_sum_eq_lem_12 (L := L) fun t => Real.log (m.IsCoeffNormSumEqPred t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L A'.SchemesCurvesStruct8)) H ↔ IsAbelianHeightsEqPred10 m H := by
    rw [← deg, ← form L _ fun _ => rfl, artin_galois_iff_lem_292 dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(core_arithmetic_eq_lem_23268 _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := CoreArithmeticNs2758.CoreArithmeticStruct82 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.SchemesCurvesStruct8 E := ((algebraMap A'.SchemesCurvesStruct8 E).comp φ).toAlgebra
    have := CoreArithmeticNs2758.artin_galois_prop_lem_988 hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (core_arithmetic_eq_lem_16520 K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (core_arithmetic_eq_lem_16748 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L A'.SchemesCurvesStruct8)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : artinGaloisDef_884 m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem artin_galois_eq_lem_2558 : StableHeightWith fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := core_arithmetic_eq_lem_16748 n K A S hS m hm
  have cont_mem_lem_26 : IsGLB (polynomial_rings_prop_of_finrank_lem m) _ := isGLB_csInf ⟨_, h⟩ ((core_arithmetic_eq_lem_878 K A m hm).imp fun _ h => h.2)
  ⟨cont_mem_lem_26, cont_mem_lem_26.1 h⟩

end Arithmetic2.AbelianHeights.Semiabelian
