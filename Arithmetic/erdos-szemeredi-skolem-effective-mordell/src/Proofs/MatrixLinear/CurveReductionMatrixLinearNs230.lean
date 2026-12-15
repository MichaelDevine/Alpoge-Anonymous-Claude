module
public import Proofs.MatrixLinear.CurveReductionCoreArithmeticNs30
public import Proofs.MatrixLinear.CurveReductionCoeffSum22
public import Proofs.MatrixLinear.CurveReductionTriangleMatrixLinearLe

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → SchemesCurvesNs262 g d} {J : Ω → ℝ} {e : ∀ o, Fin (abelianHeightsDef_646 g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)}

variable (X J e la) in
structure MatrixLinearNs230 (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).SchemesCurvesStruct118 k
  bounded : (fun o => s o / matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k) ∈
    ArtinGaloisNs702 (fun o => (X o).F) J (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))
      fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).CoreArithmeticNs10 (J o) (e o))
include hg he

theorem MatrixLinearNs230.mvpoly_poly_exists_of_coeff_lem (h : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G)
    {G' : (PolynomialRingsNs822 (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).PolynomialRingsNs2092 (e o) la' (G'.map (mapRingHom (PolynomialRingsNs822.value_2 o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : MatrixLinearNs230 X J e la k s) :
    ∃ N : (PolynomialRingsNs822 (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      ArtinGaloisNs2758 (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).DerivInjStruct2 (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la'))
        (artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la')) (G'.map (mapRingHom (PolynomialRingsNs822.value_2 o))) k (s o)
        (N.map (mapRingHom (PolynomialRingsNs822.value_2 o))) := by
  obtain ⟨IsNatDegLePred24, -, -, h_eq_hyp_696⟩ := matrix_linear_eq_lem_13686 hg he h
  have hG := fun o => (h_eq_hyp_696 o).artin_galois_eq_lem_3658
  obtain ⟨hu', hv'⟩ := matrix_linear_mem_lem_2618 hg he h la'
  have hD := ArtinGaloisNs702.matrix_linear_mem_lem_2698 hG (fun o => matrixLinearDef_196 (X o).F (X o).x) hu'
  have hY := ArtinGaloisNs702.core_arithmetic_mem_lem_552 hu' hv' (derivative G')
  have hw := ArtinGaloisNs702.core_arithmetic_mem_lem_34 (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ ArtinGaloisNs2758 (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k) *
        (fun o => IsCoreArithmeticEqPred2526 (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la')) (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la')) /
          matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))) ^ k) o =
        aevalAeval (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la')) (artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).matrix_linear_exists_lem_832 hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.coeff_nat_deg_le_lem_88, ?_⟩
    obtain ⟨G, h_ne_zero_hyp_72⟩ := h o
    have h1 := h_ne_zero_hyp_72.matrix_linear_ne_zero_lem_18.2.2
    have h2 := (h' o).matrix_linear_ne_zero_lem_18.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, core_arithmetic_eq_lem_15256, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, h_le_hyp_12776, h_step_hyp_14030⟩ := ArtinGaloisNs702.deg_lt_lem_8 hG hu' hv' hw hN
  refine ⟨q, hq, h_le_hyp_12776, fun o => ⟨(degree_map_le).trans_lt hq, h_le_hyp_12776.map _, ?_⟩⟩
  obtain ⟨G, h_ne_zero_hyp_72⟩ := h o
  have h1 := h_ne_zero_hyp_72.matrix_linear_ne_zero_lem_18.2.2
  have h2 := (h' o).matrix_linear_ne_zero_lem_18.2.2
  have hq := h_step_hyp_14030 o
  simp only [Pi.mul_apply, Pi.pow_apply, core_arithmetic_eq_lem_15256] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem lin_indep_submodule_eq_lem_6 (h : ∀ o, ∃ G G', (X o).PolynomialRingsNs2092 (e o) la G ∧ (X o).PolynomialRingsNs2092 (e o) la' G' ∧
      (X o).CoreArithmeticNs150 (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, MatrixLinearNs230 X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).SchemesCurvesStruct118 k := by
  have hla : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_step_hyp_49148 : ∀ o, ∃ G', (X o).PolynomialRingsNs2092 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨IsNatDegLePred24, -, -, h_eq_hyp_696⟩ := matrix_linear_eq_lem_13686 hg he hla
  have hG := fun o => (h_eq_hyp_696 o).artin_galois_eq_lem_3658
  obtain ⟨h_step_hyp_42450, -, -, h_step_hyp_47728⟩ := matrix_linear_eq_lem_13686 hg he h_step_hyp_49148
  have hcov : ∀ o, (X o).CoreArithmeticNs150 (e o) la la' (IsNatDegLePred24.map (mapRingHom (PolynomialRingsNs822.value_2 o)))
      (h_step_hyp_42450.map (mapRingHom (PolynomialRingsNs822.value_2 o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.artin_galois_eq_lem_3658.convex_measure_mem_lem_14 (h_eq_hyp_696 o).artin_galois_eq_lem_3658, h2.artin_galois_eq_lem_3658.convex_measure_mem_lem_14 (h_step_hyp_47728 o).artin_galois_eq_lem_3658] at h3
  obtain ⟨hu', hv'⟩ := matrix_linear_mem_lem_2618 hg he hla la'
  have hq := ArtinGaloisNs702.matrix_linear_mem_lem_2698 hG (fun o => matrixLinearDef_196 (X o).F (X o).x) hu'
  have hY := ArtinGaloisNs702.core_arithmetic_le_lem_10 (F := fun o => (X o).F) (H := J) (x := fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))
    (y := fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) (derivative IsNatDegLePred24)
  have hY' := ArtinGaloisNs702.core_arithmetic_mem_lem_552 hu' hv' (derivative h_step_hyp_42450)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ ArtinGaloisNs702 (fun o => (X o).F) J (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))
        (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) →
      v ∈ ArtinGaloisNs702 (fun o => (X o).F) J (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))
        (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) →
      (fun o => IsMatrixLinearLePred4 D n (u o) (v o) t) ∈ ArtinGaloisNs702 (fun o => (X o).F) J
        (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) := fun {u v D n} t hu core_arithmetic_eq_lem_15176 => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [IsMatrixLinearLePred4, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem core_arithmetic_eq_lem_15176 _)
    · simp only [IsMatrixLinearLePred4, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => SchemesCurvesNs262.derivDef_40 (e o) la la' (IsNatDegLePred24.map (mapRingHom (PolynomialRingsNs822.value_2 o)))
      (h_step_hyp_42450.map (mapRingHom (PolynomialRingsNs822.value_2 o))) k i) ∈ ArtinGaloisNs702 (fun o => (X o).F) J
        (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) := by
    rintro (t | t)
    · have := ArtinGaloisNs702.core_arithmetic_mem_lem_34 (hmono t ArtinGaloisNs702.core_arithmetic_mem_lem_1010 ArtinGaloisNs702.core_arithmetic_mem_lem_960)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [SchemesCurvesNs262.derivDef_40, core_arithmetic_eq_lem_15256, derivative_map] using this
    · have := ArtinGaloisNs702.core_arithmetic_mem_lem_34 (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [SchemesCurvesNs262.derivDef_40, core_arithmetic_eq_lem_15256, derivative_map]
  obtain ⟨z, hz⟩ := ArtinGaloisNs702.submodule_sum_iff_lem_6 hG (fun (_ : Unit) => _) fun _ => hf
  have h_norm_lt_hyp_26 := fun o => SchemesCurvesNs262.submodule_sum_eq_lem_6 hg (h_eq_hyp_696 o) (h_step_hyp_47728 o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (h_eq_hyp_696 o).matrix_linear_ne_zero_lem_18.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => ArtinGaloisNs702.sum_mem_lem_1558 (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := ArtinGaloisNs702.sum_exists_lem _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← submodule_eq_lem_22, h_norm_lt_hyp_26 o,
      finrank_eq_lem_310 (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).finrank_mem_lem_8]; exact hg), (X o).finrank_mem_lem_8]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k) = (X o).SchemesCurvesStruct118 k := fun o => by
    rw [submodule_eq_lem_22, (hbo o).2, ← submodule_eq_lem_22, h_norm_lt_hyp_26 o]
  refine ⟨fun a o => b a o * matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, mvpoly_poly_coeff_eq_lem_106 o⟩⟩
  · rw [← mvpoly_poly_coeff_eq_lem_106 o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem matrix_linear_ne_zero_lem_624 (h : ∀ o, ∃ G G', (X o).PolynomialRingsNs2092 (e o) la G ∧
      (X o).PolynomialRingsNs2092 (e o) la' G' ∧ (X o).CoreArithmeticNs150 (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, MatrixLinearNs230 X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_step_hyp_49148 : ∀ o, ∃ G', (X o).PolynomialRingsNs2092 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨IsNatDegLePred24, -, -, h_eq_hyp_696⟩ := matrix_linear_eq_lem_13686 hg he hla
  have hG := fun o => (h_eq_hyp_696 o).artin_galois_eq_lem_3658
  obtain ⟨b, hb, hbo⟩ := lin_indep_submodule_eq_lem_6 hg he h (k := 4) (by norm_num)
  have hρ := matrix_linear_mem_lem_1816 hg he hla
  have hD : ∀ o, matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (h_eq_hyp_696 o).matrix_linear_ne_zero_lem_18.2.2
  have hs0 : ∀ o, artinGaloisDef_1340 (e o) la 0 ≠ 0 := fun o => (h_eq_hyp_696 o).matrix_linear_ne_zero_lem_18.1
  let sumDef_606 : Fin (abelianHeightsDef_646 g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (abelianHeightsDef_646 g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ 4 * (e o a / artinGaloisDef_1340 (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ 4) else 0
  have hu : ∀ a i, sumDef_606 a i ∈ ArtinGaloisNs702 (fun o => (X o).F) J (fun o => artinGaloisDef_278 (artinGaloisDef_1340 (e o) la))
      (fun o => artinGaloisDef_1564 (artinGaloisDef_1340 (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [sumDef_606, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [sumDef_606, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := ArtinGaloisNs702.submodule_sum_iff_lem_6 hG sumDef_606 hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (abelianHeightsDef_646 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • sumDef_606 a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / artinGaloisDef_1340 (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ 4 := by
    intro o c a
    simp only [sumDef_606, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (abelianHeightsDef_646 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / artinGaloisDef_1340 (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have core_arithmetic_eq_lem_7230 : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun coeff_ne_zero_of_val_lem => hex ⟨a, coeff_ne_zero_of_val_lem⟩
    have hmem : ∀ s ∈ (X o).SchemesCurvesStruct118 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have h_lt_hyp_2108 : ∀ a, e o a ∈ (X o).SchemesCurvesStruct118 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have h_step_hyp_48080 : artinGaloisDef_1340 (e o) la 0 ∈ (X o).SchemesCurvesStruct118 4 := by
      rw [← (he o).span_eq]
      simp only [artinGaloisDef_1340, submoduleSumDef]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ h_step_hyp_48080)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (h_lt_hyp_2108 a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (abelianHeightsDef_646 g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (abelianHeightsDef_646 g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (core_arithmetic_eq_lem_7230 a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / artinGaloisDef_1340 (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => SchemesCurvesNs262.matrix_linear_eq_of_submodule_lem_38 hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert ArtinGaloisNs702.schemes_curves_exists_lem_242 _ (fun a' => ArtinGaloisNs702.sum_mem_lem_1558
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem MatrixLinearNs230.sum_eq_lem_1220 (h : ∀ o, ∃ G, (X o).PolynomialRingsNs2092 (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, MatrixLinearNs230 X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : MatrixLinearNs230 X J e la k s)
    (h_mem_hyp_2074 : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → PolynomialRingsNs822 (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨IsNatDegLePred24, -, -, h_eq_hyp_696⟩ := matrix_linear_eq_lem_13686 hg he h
  have hG := fun o => (h_eq_hyp_696 o).artin_galois_eq_lem_3658
  have coeff_ne_zero_of_val_lem : ∀ o, matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.matrix_linear_ne_zero_lem_18.2.2
  obtain ⟨t, ht⟩ := ArtinGaloisNs702.sum_eq_lem_1220 hG
    (fun i o => b i o / matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h_mem_hyp_2074 o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * matrixLinearDef_196 (X o).F (X o).x (artinGaloisDef_278 (artinGaloisDef_1340 (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem o), Finset.sum_mul, smul_mul_assoc] using this

end Arithmetic2.CurveReduction
