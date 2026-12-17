import Proofs.General.AuxLemmas851
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly38

noncomputable section

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5921.AuxNs5975

namespace aux_sym_5167.AuxNs4562.IntermediateFieldPolyNs28

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : AuxNs400 L K} {b : Fin (X.M + 1)}

theorem aux_iff_lem_727 {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ aux_decl_369 R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem aux_eq_lem_11399 (q : PrimeSpectrum (X.aux_sym_7565 b)) (g : X.aux_sym_7565 b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : aux_decl_369 (X.aux_sym_5398 b q) ![(g : K)] = aux_decl_313 X b q := by
  ext w
  rw [aux_iff_lem_727]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := aux_ne_zero_lem_578 hs
    have h2 := aux_ne_zero_lem_578 ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (aux_decl_367 q).mul_mem ((aux_decl_367 q).mul_mem (aux_mem_lem_2205 q c.2)
      (aux_mem_lem_290 hs)) (aux_mem_lem_290 ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem aux_lem_4458 (Δ : AuxNs4000 X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.aux_sym_7565 b)] (e : X.aux_sym_7565 b) (he : Squarefree e) (hΔ : ∀ j l, aux_sym_4716 Δ b j l = e)
    (q : PrimeSpectrum (X.aux_sym_7565 b)) : ∃ (z : Fin 1 → K) (ι : _), AuxNs4806 Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.aux_sym_7565 b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have h_step_28411 : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, aux_eq_lem_11399 q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, h_step_28411, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [aux_iff_lem_727, hΔ]
  · refine ⟨![(P : K)], fun _ => none, aux_eq_lem_11399 q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [aux_iff_lem_727, aux_iff_lem_727, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (aux_decl_367 q).mul_mem hc (aux_mem_lem_2205 q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (aux_decl_367 q).mul_mem hc (aux_mem_lem_290 hq), by simp [aux_ne_zero_lem_578 hq]⟩

theorem aux_lem_29120 {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem aux_lem_21938 (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def aux_sym_843 : AuxNs4000 aux_sym_215 :=
  ⟨1, 1, fun _ _ => mvpolyDef_13, fun _ => 6, 2, fun _ => 1, two_pos, auxDef_13688.homogeneous, auxDef_13688.proper⟩

theorem aux_lem_27523 (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ aux_sym_215.aux_sym_7565 b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, aux_sym_4716 aux_sym_843 b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, aux_sym_4716 aux_sym_843 b j l = auxDef_5222 / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← aeval_eq_lem_86]; rfl
  have hc : aux_sym_215.aux_sym_7565 b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, aux_lem_21938 _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [auxDef_5222]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      aux_lem_21938 _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [auxDef_5222]
      field_simp

theorem aux_lem_18256 : auxDef_6863 aux_sym_843 1 := by
  refine ⟨⟨aux_sym_363, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ aux_sym_363 :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range aux_sym_363 = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := aux_lem_27523 b
    obtain ⟨φ, -⟩ := aux_lem_29120 hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := aux_lem_27523 b
    obtain ⟨φ, hφ⟩ := aux_lem_29120 hs hA
    have : IsPrincipalIdealRing (aux_sym_215.aux_sym_7565 b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin aux_sym_843.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin aux_sym_843.size) := inferInstanceAs (Unique (Fin 1))
    refine aux_lem_4458 aux_sym_843 (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end aux_sym_5167.AuxNs4562.IntermediateFieldPolyNs28

namespace aux_sym_5167.AuxNs4562

theorem aux_lem_22795 : auxDef_12468 := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) aux_sym_215 IntermediateFieldPolyNs28.aux_sym_843 1 IntermediateFieldPolyNs28.aux_lem_18256
  refine ⟨RatFunc ℚ, inferInstance, h_step_3257, aux_sym_215, IntermediateFieldPolyNs28.aux_sym_843, rfl, fun _ => rfl, IntermediateFieldPolyNs28.aux_lem_18256,
    fun hs => h₁.1 hs ⟨1, 2, aux_sym_363, coeff, (h₂ _ _ _ _ 1 1 2 aux_sym_363 coeff IntermediateFieldPolyNs28.aux_lem_18256).2 coeff_lem_38⟩,
    fun G e _ hG => ?_⟩
  have h0 : aux_decl_105 G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (aux_lem_16843 t)
    simpa using (poly_aeval_eq_of_mvpoly_lem_13 G t).symm.trans this
  exact (poly_aeval_eq_of_mvpoly_lem_13 G RatFunc.X).trans (by rw [h0, map_zero])

end aux_sym_5167.AuxNs4562
