module
public import Proofs.PolynomialRings.AbelianHeightsNs164MvpolyPolyPred146
public import Proofs.SchemesCurves.SchemesCurvesNs210SchemesCurvesMem
public import Proofs.WittSubspace.SchemesCurvesNs210ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisConstantsNsConstantsArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.CombinatoricsGraphNs168
open NumberField IsDedekindDomain Module KaehlerDifferential SchemesCurvesNs210
open scoped Nat

section WittSubspaceWeightsNs4
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem sum_exists_lem_262 (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
    (hα : ∀ i k, α i k ∈ O) : ∃ F ∈ O,
    exteriorPower.ιMulti K n (fun i => ∑ k, α i k • v k) = F • exteriorPower.ιMulti K n v := by
  classical
  have hsum := (exteriorPower.ιMulti K n (M := V)).toMultilinearMap.map_sum (fun i k => α i k • v k)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  have key : ∀ s : Fin n → Fin n, ∃ F ∈ O,
      exteriorPower.ιMulti K n (fun i => α i (s i) • v (s i)) = F • exteriorPower.ιMulti K n v := by
    intro s
    rw [AlternatingMap.map_smul_univ]
    by_cases hs : Function.Injective s
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have h_step_hyp_21166 : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [h_step_hyp_21166, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have core_arithmetic_eq_lem_15176 : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ core_arithmetic_eq_lem_15176, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end WittSubspaceWeightsNs4

theorem combinatorics_graph_exists_of_sum_lem_2 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (h_mem_hyp_2074 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : RegularOn L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => h_mem_hyp_2074 (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, h_eq_hyp_8116⟩ := sum_exists_lem_262 O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← h_eq_hyp_8116]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section CoreArithmeticNs1800
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem combinatorics_graph_eq_lem_6364 (j : L →+* L')
    (hj : IsCompositum j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ := by
  set A := IntermediateField.adjoin L' (Set.range (algebraMap K K'))
  have hsub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      A.toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact A.algebraMap_mem l
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hj.2.2] at hsub
  exact eq_top_iff.mpr fun z _ => hsub (Subfield.mem_top z)

theorem combinatorics_graph_eq_lem_3700 [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : AbelianHeightsNs168 L K g) (j : L →+* L')
    (hj : IsCompositum j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := combinatorics_graph_eq_lem_6364 j hj
  have h_step_hyp_18522 := ArtinGaloisConstantsNs.artin_galois_prop_lem_506 (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    ArtinGaloisConstantsNs.inj_prop_lem_238 h_step_hyp_18522 (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := schemes_curves_prop_of_inj_lem_4 (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact schemes_curves_eq_lem_2838 _ hx.1
    (schemes_curves_eq_lem_3380 (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end CoreArithmeticNs1800

theorem combinatorics_graph_eq_lem_652 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (u : Fin g → K') (u₀ : Fin g → L') (r : ℕ) (hr : (r : K') ≠ 0 ∨ g = 0) :
    exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) = ((r : K') ^ g) •
      exteriorPower.ιMulti K' g (fun i => D L' K' ((u i - algebraMap L' K' (u₀ i)) / r)) := by
  rcases hr with hr | rfl
  · have hinv : ((r : K'))⁻¹ = algebraMap L' K' ((r : L'))⁻¹ := by rw [map_inv₀, map_natCast]
    have hT : (fun i => D L' K' (u i)) =
        fun i => (r : K') • D L' K' ((u i - algebraMap L' K' (u₀ i)) / r) := by
      funext i
      rw [div_eq_mul_inv, hinv, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
        map_sub, Derivation.map_algebraMap, sub_zero, smul_smul, ← hinv, mul_inv_cancel₀ hr,
        one_smul]
    rw [hT, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [pow_zero, one_smul]
    congr 1
    funext i
    exact i.elim0

theorem combinatorics_graph_eq_lem_2160 : AbelianHeightsNs164.CombinatoricsGraphNs168 := by
  intro h_step_hyp_54796 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt sumDef_264 halg L' K' _ _ _ _ _ j hj w'
    ⟨matrix_linear_eq_lem_2192, u₀, r, O, hdvd, prop_fld_1970, hx0, h_mem_hyp_3644, h_step_hyp_260⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (mvpolyPolyDef_804 hM ρ) K').comp (algebraMap L (mvpolyPolyDef_804 hM ρ))).toAlgebra
  haveI : IsScalarTower L (mvpolyPolyDef_804 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have h_lt_hyp_4 : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := combinatorics_graph_eq_lem_3700 m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := schemes_curves_ne_zero_lem_112 B
  set κ := algebraMap (mvpolyPolyDef_804 hM ρ) K' (m₀.coeff : mvpolyPolyDef_804 hM ρ) with h_step_hyp_39250
  have hκ : κ ≠ 0 := by
    rw [h_step_hyp_39250]
    refine (map_ne_zero_iff _ (algebraMap (mvpolyPolyDef_804 hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have h_step_hyp_43744 : m₀.primeSpectrumCoeffDef L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [AbelianHeightsNs168.primeSpectrumCoeffDef]
    congr 2
    funext i
    exact (hB i).symm
  have h_ne_zero_hyp_640 : m₀.primeSpectrumCoeffDef L' K' ≠ 0 := by
    rw [h_step_hyp_43744]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => mvpolyPolyDef_894 hM ρ (matrix_linear_eq_lem_2192 i.succ) / mvpolyPolyDef_894 hM ρ (matrix_linear_eq_lem_2192 0)
    with h_step_hyp_27284
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with h_step_hyp_58650
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have h_step_hyp_36800 := combinatorics_graph_eq_lem_652 u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with h_step_hyp_34342
  have h_step_hyp_27566 : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    det_eq_lem_320 B _
  have hreg : RegularOn L' (O : Set K') (algebraMap L' K' c • m.primeSpectrumCoeffDef L' K') :=
    hc O h_step_hyp_260.smooth fun x => O.algebraMap_mem x
  obtain ⟨MatrixLinearNs1762, hFc, h_norm_lt_hyp_86⟩ := combinatorics_graph_exists_of_sum_lem_2 O.toSubring T h_step_hyp_260.span _ hreg
  have h_step_hyp_61992 := h_step_hyp_54796 g L (mvpolyPolyDef_804 hM ρ) m m₀ a L' K' sumDef_264
  have h_eq_hyp_322 : algebraMap L' K' c * algebraMap L' K' (j a) * κ = MatrixLinearNs1762 * τ := by
    apply smul_left_injective K' he
    simp only
    rw [h_step_hyp_61992, h_step_hyp_43744, h_step_hyp_27566, smul_smul, smul_smul, h_lt_hyp_4] at h_norm_lt_hyp_86
    rw [smul_smul] at h_norm_lt_hyp_86
    rw [← h_norm_lt_hyp_86, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, h_step_hyp_37882⟩ := fin_place_val_exists_of_prime_spectrum_lem w' (fun b => j (y b)) hy'
  have h_step_hyp_7144 : j (y b) ≠ 0 := hyb
  have h_ne_zero_hyp_1638 : y b ≠ 0 := fun h => h_step_hyp_7144 (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with h_step_hyp_30266
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with h_step_hyp_11606
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.primeSpectrumCoeffDef L' K') := by
    rw [h_step_hyp_36800, h_step_hyp_27566, h_step_hyp_43744, smul_smul, smul_smul, smul_smul, h_lt_hyp_4, map_pow, map_pow]
    congr 1
    rw [h_step_hyp_11606, ← h_step_hyp_30266]
    field_simp
  have hI := hInt L' K' b matrix_linear_eq_lem_2192 β h_ne_zero_hyp_1638 hx0 h_ne_zero_hyp_640 hβ
  let h_step_hyp_3572 : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := h_step_hyp_260.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ h_step_hyp_3572 :=
    fun e he => (h_step_hyp_260.above e).2 he
  have h_not_hyp_44 : (N₁ : K') * β ∈ h_step_hyp_3572 := by
    refine schemes_curves_mem_lem_406 h_step_hyp_3572 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨IsDerivExistsPred14, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (prop_fld_1970 _ _)
    · show algebraMap L K' (y c' / y b) ∈ h_step_hyp_3572
      rw [h_lt_hyp_4, map_div₀]
      exact hcst _ (by simpa using h_step_hyp_37882 c')
    · exact h_mem_hyp_3644 c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      MatrixLinearNs1762 * ((N₁ : K') * β) := by
    rw [h_step_hyp_11606]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← h_step_hyp_30266]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * h_eq_hyp_322
  have zmodDef_48 : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (h_step_hyp_260.above _).1 (hz ▸ O.mul_mem hFc h_not_hyp_44)
  obtain ⟨q, hq⟩ := hdvd
  have polynomial_rings_eq_lem_774 : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' zmodDef_48 polynomial_rings_eq_lem_774) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.CombinatoricsGraphNs168
