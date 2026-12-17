module
public import Proofs.NumberField.NumberFieldMvpolyRingHom4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem
public import Proofs.NumberField.NumberFieldPlaceValuation3
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs1271
open NumberField IsDedekindDomain Module KaehlerDifferential AuxNs1508
open scoped Nat

section AuxNs5246
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem sum_eq_of_subring_lem_3 (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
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
      have h_step_18722 : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [h_step_18722, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have aux_sym_6589 : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ aux_sym_6589, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end AuxNs5246

theorem eq_of_subring_sum_lem_2 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (h_step_26873 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : RegularOnInternal L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => h_step_26873 (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, h_step_46593⟩ := sum_eq_of_subring_lem_3 O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← h_step_46593]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section AuxNs3093
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem intermediate_field_alg_hom_eq_of_ring_hom_lem (j : L →+* L')
    (hj : IsCompositumInternal j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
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

theorem alg_hom_eq_of_number_field_ring_hom_lem_2 [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : AuxNs1953 L K g) (j : L →+* L')
    (hj : IsCompositumInternal j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := intermediate_field_alg_hom_eq_of_ring_hom_lem j hj
  have h_step_16375 := GaloisIntermediateFieldNs8.of_alg_hom_lem_38 (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    GaloisIntermediateFieldNs8.aux_injective_lem_384 h_step_16375 (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := alg_hom_of_intermediate_field_lem (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact aux_eq_lem_11632 _ hx.1
    (of_intermediate_field_lem_49 (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end AuxNs3093

theorem alg_hom_eq_lem_49 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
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

theorem aux_sym_4046 : AuxNs1945.AuxNs1271 := by
  intro h_step_48519 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt aux_sym_4336 halg L' K' _ _ _ _ _ j hj w'
    ⟨aux_sym_1895, u₀, r, O, hdvd, aux_sym_9233, hx0, h_step_46878, h_step_206⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))).toAlgebra
  haveI : IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have h_step_316 : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := alg_hom_eq_of_number_field_ring_hom_lem_2 m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := aux_ne_zero_lem_671 B
  set κ := algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (m₀.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) with h_step_34691
  have hκ : κ ≠ 0 := by
    rw [h_step_34691]
    refine (map_ne_zero_iff _ (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have h_step_38646 : m₀.kaehlerAlgHomCoeffDef L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [AuxNs1953.kaehlerAlgHomCoeffDef]
    congr 2
    funext i
    exact (hB i).symm
  have h_step_18381 : m₀.kaehlerAlgHomCoeffDef L' K' ≠ 0 := by
    rw [h_step_38646]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => mvpolyAlgHomSumDef hM ρ (aux_sym_1895 i.succ) / mvpolyAlgHomSumDef hM ρ (aux_sym_1895 0)
    with h_step_24134
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with h_step_51921
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have h_step_32482 := alg_hom_eq_lem_49 u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with h_step_30261
  have h_step_24382 : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    det_eq_lem_70 B _
  have hreg : RegularOnInternal L' (O : Set K') (algebraMap L' K' c • m.kaehlerAlgHomCoeffDef L' K') :=
    hc O h_step_206.smooth fun x => O.algebraMap_mem x
  obtain ⟨aux_sym_6941, hFc, h_step_47360⟩ := eq_of_subring_sum_lem_2 O.toSubring T h_step_206.span _ hreg
  have h_step_54887 := h_step_48519 g L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) m m₀ a L' K' aux_sym_4336
  have h_step_2030 : algebraMap L' K' c * algebraMap L' K' (j a) * κ = aux_sym_6941 * τ := by
    apply smul_left_injective K' he
    simp only
    rw [h_step_54887, h_step_38646, h_step_24382, smul_smul, smul_smul, h_step_316] at h_step_47360
    rw [smul_smul] at h_step_47360
    rw [← h_step_47360, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, h_step_33460⟩ := place_i_sup_ne_zero_of_number_field_lem w' (fun b => j (y b)) hy'
  have h_step_6250 : j (y b) ≠ 0 := hyb
  have h_step_44736 : y b ≠ 0 := fun h => h_step_6250 (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with h_step_26718
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with h_step_10192
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.kaehlerAlgHomCoeffDef L' K') := by
    rw [h_step_32482, h_step_24382, h_step_38646, smul_smul, smul_smul, smul_smul, h_step_316, map_pow, map_pow]
    congr 1
    rw [h_step_10192, ← h_step_26718]
    field_simp
  have hI := hInt L' K' b aux_sym_1895 β h_step_44736 hx0 h_step_18381 hβ
  let h_step_3138 : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := h_step_206.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ h_step_3138 :=
    fun e he => (h_step_206.above e).2 he
  have h_step_11470 : (N₁ : K') * β ∈ h_step_3138 := by
    refine aux_mem_lem_2585 h_step_3138 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨aux_sym_7980, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (aux_sym_9233 _ _)
    · show algebraMap L K' (y c' / y b) ∈ h_step_3138
      rw [h_step_316, map_div₀]
      exact hcst _ (by simpa using h_step_33460 c')
    · exact h_step_46878 c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      aux_sym_6941 * ((N₁ : K') * β) := by
    rw [h_step_10192]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← h_step_26718]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * h_step_2030
  have aux_sym_1515 : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (h_step_206.above _).1 (hz ▸ O.mul_mem hFc h_step_11470)
  obtain ⟨q, hq⟩ := hdvd
  have aux_sym_1386 : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' aux_sym_1515 aux_sym_1386) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs1271
