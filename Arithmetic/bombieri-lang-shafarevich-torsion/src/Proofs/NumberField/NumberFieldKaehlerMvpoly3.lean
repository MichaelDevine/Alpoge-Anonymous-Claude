module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

open NumberField IsDedekindDomain

namespace AuxNs2476

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerLinearMapDef_2 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def linearMapDef_54 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerLinearMapDef_2 L K L' K')

private lemma kaehler_lem_6 (v : Fin g → Ω[K⁄L]) :
    linearMapDef_54 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [linearMapDef_54, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma alg_hom_eq_lem_198 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    linearMapDef_54 L K L' K' (k • x) = algebraMap K K' k • linearMapDef_54 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma alg_hom_ne_zero_of_number_field_lem {L K : Type} [Field L] [NumberField L]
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

private lemma alg_hom_ne_zero_of_number_field_subring_lem {L K : Type} [Field L] [NumberField L]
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

private lemma aux_mem_lem_663 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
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

private lemma of_number_field_alg_hom_lem_6 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : AuxNs1953 L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (h_step_26873 : ∀ k, RegularOnInternal L (S k : Set K) (algebraMap L K c • m.kaehlerAlgHomCoeffDef L K)) :
    auxDef_10208 m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have h_step_12763 : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => h_step_12763 x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [smoothMultipliers_2, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, h_step_12763]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := h_step_26873 k
  have h1 : linearMapDef_54 L K L' K' (m.kaehlerAlgHomCoeffDef L K) = m.kaehlerAlgHomCoeffDef L' K' := by
    rw [AuxNs1953.kaehlerAlgHomCoeffDef, AuxNs1953.kaehlerAlgHomCoeffDef, alg_hom_eq_lem_198, kaehler_lem_6]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (linearMapDef_54 L K L' K') hω
  rw [alg_hom_eq_lem_198, h1, map_sum, h_step_12763] at h2
  unfold RegularOnInternal
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [alg_hom_eq_lem_198, kaehler_lem_6]
    simp only [KaehlerDifferential.map_D]

private lemma of_number_field_mvpoly_lem_15 {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g)
    (hcov : ∀ O : ValuationSubring (intermediateFieldMvpolyAlgHomDef_5 hM ρ), ∃ b, ∀ c,
      auxDef_13540 hM ρ c / auxDef_13540 hM ρ b ∈ O)
    (h_step_26873 : ∀ b, ∃ (n : ℕ) (a : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ)
      (I : Fin n → Fin g → aux_sym_10374 g M), (∀ j, a j ∈ aux_sym_9361 hM ρ b) ∧
        m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) = ∑ j, a j • kaehlerMvpolyAlgHomDef hM ρ b (I j)) :
    auxDef_10208 m := by
  choose n a I ha aux_sym_4336 using h_step_26873
  have hsub : ∀ b, (Set.range fun c => auxDef_13540 hM ρ c / auxDef_13540 hM ρ b) ⊆
      (numberFieldMvpolyAlgHomDef_5 hM ρ b : Set (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (algebraMap (𝓞 L) L d) ∈
      numberFieldMvpolyAlgHomDef_5 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => auxDef_13540 hM ρ c / auxDef_13540 hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          numberFieldMvpolyAlgHomDef_5 hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := alg_hom_ne_zero_of_number_field_lem hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d aux_sym_6653 hdmem using fun p : (Σ b, Fin (n b)) =>
    alg_hom_ne_zero_of_number_field_subring_lem (numberFieldMvpolyAlgHomDef_5 hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => aux_sym_6653 p)
  have h_step_47264 : ∀ b j, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ numberFieldMvpolyAlgHomDef_5 hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine of_number_field_alg_hom_lem_6 m _ hD (numberFieldMvpolyAlgHomDef_5 hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => aux_mem_lem_663 O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold RegularOnInternal
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => auxDef_13540 hM ρ (I b j k) / auxDef_13540 hM ρ b,
      fun j => ⟨h_step_47264 b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [aux_sym_4336 b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kaehlerMvpolyAlgHomDef, smul_smul]

end AuxNs2476

open AuxNs2476 in
public theorem aux_lem_28904 : AuxNs2476 := by
  unfold AuxNs2476
  intro h_step_37631 h_step_53547 h_step_48224 h_step_14858 h_step_39148 h_step_47298
  unfold auxDef_17 numberFieldFinrankDef_82
  intro n K _ A hpp S h_step_52168 m hm
  obtain ⟨σ, Ω, h_step_54887, h_step_40307⟩ := hpp
  obtain ⟨M₀, h_step_7816, h_step_1638⟩ := h_step_53547 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have h_step_21241 : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := h_step_48224 (8 * M₀) hM h_step_21241 A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, h_step_30331, -⟩ := hL K A σ Ω S rfl rfl h_step_54887 h_step_40307 h_step_52168
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    h_step_14858 (8 * M₀) hM h_step_21241 K A σ Ω h_step_54887 h_step_40307 L j i y hi hy h_step_30331
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ :=
    h_step_39148 A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) φ hcomp m
  refine (h_step_47298 A.dim K L A.auxDef_212 (intermediateFieldMvpolyAlgHomDef_5 hM ρ) φ m m' hcomp h_step_40667 hcoeff
    h_step_4221).1.1 ?_
  have hm' : m'.AuxNs315 := by
    intro s
    rw [h_step_4221 s]
    exact hm _
  exact of_number_field_mvpoly_lem_15 hM ρ m' (h_step_37631 A.dim (8 * M₀) hM Ω h_step_54887 L i F ρ hcone)
    (h_step_1638 (8 * M₀) hM (dvd_mul_left M₀ 8) Ω h_step_54887 L i y hy F ρ hcone m' hm')

end aux_sym_5167.aux_sym_6953.AuxNs4886
