module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron

open NumberField IsDedekindDomain

namespace SchemesCurvesTransportNs

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def schemesCurvesDef_474 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def schemesCurvesDef_382 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (schemesCurvesDef_474 L K L' K')

private lemma schemes_curves_eq_lem_1350 (v : Fin g → Ω[K⁄L]) :
    schemesCurvesDef_382 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [schemesCurvesDef_382, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma schemes_curves_eq_lem_2004 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    schemesCurvesDef_382 L K L' K' (k • x) = algebraMap K K' k • schemesCurvesDef_382 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma polynomial_rings_ne_zero_lem_384 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma polynomial_rings_ne_zero_lem_204 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma polynomial_rings_mem_lem_164 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma schemes_curves_prop_lem_1056 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AbelianHeightsNs168 L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (h_mem_hyp_2074 : ∀ k, RegularOn L (S k : Set K) (algebraMap L K c • m.primeSpectrumCoeffDef L K)) :
    IsAbelianHeightsExistsPred228 m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have h_sqrt_le_hyp_24 : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => h_sqrt_le_hyp_24 x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [smoothMultipliers, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, h_sqrt_le_hyp_24]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := h_mem_hyp_2074 k
  have h1 : schemesCurvesDef_382 L K L' K' (m.primeSpectrumCoeffDef L K) = m.primeSpectrumCoeffDef L' K' := by
    rw [AbelianHeightsNs168.primeSpectrumCoeffDef, AbelianHeightsNs168.primeSpectrumCoeffDef, schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (schemesCurvesDef_382 L K L' K') hω
  rw [schemes_curves_eq_lem_2004, h1, map_sum, h_sqrt_le_hyp_24] at h2
  unfold RegularOn
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350]
    simp only [KaehlerDifferential.map_D]

private lemma schemes_curves_prop_of_mvpoly_poly_lem_76 {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g)
    (hcov : ∀ O : ValuationSubring (mvpolyPolyDef_804 hM ρ), ∃ b, ∀ c,
      IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b ∈ O)
    (h_mem_hyp_2074 : ∀ b, ∃ (n : ℕ) (a : Fin n → mvpolyPolyDef_804 hM ρ)
      (I : Fin n → Fin g → CoreArithmeticNs3768 g M), (∀ j, a j ∈ mvpolyPolyDef_1234 hM ρ b) ∧
        m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) = ∑ j, a j • mvpolyPolyDef_510 hM ρ b (I j)) :
    IsAbelianHeightsExistsPred228 m := by
  choose n a I ha sumDef_264 using h_mem_hyp_2074
  have hsub : ∀ b, (Set.range fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b) ⊆
      (mvpolyPolyDef_552 hM ρ b : Set (mvpolyPolyDef_804 hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (mvpolyPolyDef_804 hM ρ) (algebraMap (𝓞 L) L d) ∈
      mvpolyPolyDef_552 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (mvpolyPolyDef_804 hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          mvpolyPolyDef_552 hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := polynomial_rings_ne_zero_lem_384 hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d core_arithmetic_exists_lem_828 hdmem using fun p : (Σ b, Fin (n b)) =>
    polynomial_rings_ne_zero_lem_204 (mvpolyPolyDef_552 hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => core_arithmetic_exists_lem_828 p)
  have h_eq_hyp_8248 : ∀ b j, algebraMap L (mvpolyPolyDef_804 hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ mvpolyPolyDef_552 hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine schemes_curves_prop_lem_1056 m _ hD (mvpolyPolyDef_552 hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => polynomial_rings_mem_lem_164 O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold RegularOn
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => IsDiffMatrixMatrixEventuallyPred hM ρ (I b j k) / IsDiffMatrixMatrixEventuallyPred hM ρ b,
      fun j => ⟨h_eq_hyp_8248 b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [sumDef_264 b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpolyPolyDef_510, smul_smul]

end SchemesCurvesTransportNs

open SchemesCurvesTransportNs in
public theorem schemes_curves_eq_lem_3528 : SchemesCurvesTransportNs := by
  unfold SchemesCurvesTransportNs
  intro h_step_hyp_42626 h_step_hyp_60506 h_eq_hyp_8428 h_step_hyp_16858 h_exists_hyp_322 h_step_hyp_53414
  unfold IsAbelianHeightsEqPred IsSchemesCurvesPropPred70
  intro n K _ A hpp S h_step_hyp_58940 m hm
  obtain ⟨σ, Ω, h_step_hyp_61992, h_card_eq_hyp_62⟩ := hpp
  obtain ⟨M₀, h_step_hyp_8892, h_submodule_hyp_2⟩ := h_step_hyp_60506 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have h_dvd_hyp_98 : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := h_eq_hyp_8428 (8 * M₀) hM h_dvd_hyp_98 A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, h_exists_hyp_262, -⟩ := hL K A σ Ω S rfl rfl h_step_hyp_61992 h_card_eq_hyp_62 h_step_hyp_58940
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    h_step_hyp_16858 (8 * M₀) hM h_dvd_hyp_98 K A σ Ω h_step_hyp_61992 h_card_eq_hyp_62 L j i y hi hy h_exists_hyp_262
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ :=
    h_exists_hyp_322 A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) φ hcomp m
  refine (h_step_hyp_53414 A.dim K L A.SchemesCurvesStruct8 (mvpolyPolyDef_804 hM ρ) φ m m' hcomp h_step_hyp_46074 hcoeff
    h_mem_hyp_368).1.1 ?_
  have hm' : m'.Regular2 := by
    intro s
    rw [h_mem_hyp_368 s]
    exact hm _
  exact schemes_curves_prop_of_mvpoly_poly_lem_76 hM ρ m' (h_step_hyp_42626 A.dim (8 * M₀) hM Ω h_step_hyp_61992 L i F ρ hcone)
    (h_submodule_hyp_2 (8 * M₀) hM (dvd_mul_left M₀ 8) Ω h_step_hyp_61992 L i y hy F ρ hcone m' hm')

end Arithmetic2.AbelianHeights.Neron
