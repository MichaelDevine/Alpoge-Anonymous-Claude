import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs2360

section

variable {F K L : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] [Field L]
  [Algebra F L] (ρ : (ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) →* (K ≃+* K)) (j : L →+* K)

theorem mvpoly_poly_val_le_lem (h_step_hyp_38330 : ∀ γ c, ρ γ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap ArtinGaloisStruct462 K (algebraMap F ArtinGaloisStruct462 a))
    (h_step_hyp_25914 : ∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, γ a = a) → ∃ c : F, algebraMap F ArtinGaloisStruct462 c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → ArtinGaloisStruct462, ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  by_contra h0
  have polynomial_rings_eq_lem_496 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f / a linear_recurrence_eq_lem_96) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f / a linear_recurrence_eq_lem_96) * j f
        = algebraMap ArtinGaloisStruct462 K (a linear_recurrence_eq_lem_96)⁻¹ * ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have h_step_hyp_45836 : ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, ∀ f ∈ s, γ (a f / a linear_recurrence_eq_lem_96) = a f / a linear_recurrence_eq_lem_96 := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (γ (a f / a linear_recurrence_eq_lem_96) - a f / a linear_recurrence_eq_lem_96) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f / a linear_recurrence_eq_lem_96) * j f)
          = ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (γ (a f / a linear_recurrence_eq_lem_96)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, h_step_hyp_38330, hfix]
      rw [polynomial_rings_eq_lem_496, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, polynomial_rings_eq_lem_496, sub_zero]
    have h3 : γ (a linear_recurrence_eq_lem_96 / a linear_recurrence_eq_lem_96) - a linear_recurrence_eq_lem_96 / a linear_recurrence_eq_lem_96 = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ core_arithmetic_eq_zero_lem_46, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase linear_recurrence_eq_lem_96).card < n := by
      rw [Finset.card_erase_of_mem core_arithmetic_eq_zero_lem_46, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩) one_pos
    have h4 := ih _ hcard (s.erase linear_recurrence_eq_lem_96) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = linear_recurrence_eq_lem_96
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F ArtinGaloisStruct462 c = a f / a linear_recurrence_eq_lem_96 :=
    fun f hf => h_step_hyp_25914 _ fun γ => h_step_hyp_45836 γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← polynomial_rings_eq_lem_496]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have core_arithmetic_eq_lem_23628 := he linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  rw [h5, map_zero, div_self h0] at core_arithmetic_eq_lem_23628
  exact zero_ne_one core_arithmetic_eq_lem_23628

theorem core_arithmetic_prop_lem_28 (E : Type) [Field E] [Algebra E ArtinGaloisStruct462] (R : Set K)
    (h_step_hyp_38330 : ∀ γ c, ρ γ (algebraMap ArtinGaloisStruct462 K c) = algebraMap ArtinGaloisStruct462 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap ArtinGaloisStruct462 K (algebraMap F ArtinGaloisStruct462 a))
    (h_step_hyp_25914 : ∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, γ a = a) → ∃ c : F, algebraMap F ArtinGaloisStruct462 c = a)
    (h_step_hyp_11166 : ∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ x : E, γ (algebraMap E ArtinGaloisStruct462 x) =
      algebraMap E ArtinGaloisStruct462 x) → γ a = a) → ∃ c : E, algebraMap E ArtinGaloisStruct462 c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (algebraMap E ArtinGaloisStruct462 (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → ArtinGaloisStruct462) (y : K),
      y = ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f) * j f →
      (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ x : E, γ (algebraMap E ArtinGaloisStruct462 x) = algebraMap E ArtinGaloisStruct462 x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have matrix_eq_lem_2288 : ∀ f ∈ s, ∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ x : E, γ (algebraMap E ArtinGaloisStruct462 x) =
        algebraMap E ArtinGaloisStruct462 x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, h_step_hyp_38330, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (mvpoly_poly_val_le_lem ρ j h_step_hyp_38330 hfix hj h_step_hyp_25914 _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E ArtinGaloisStruct462 c = a f :=
      fun f hf => h_step_hyp_11166 _ (matrix_eq_lem_2288 f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (algebraMap E ArtinGaloisStruct462 (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (algebraMap F ArtinGaloisStruct462 (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase linear_recurrence_eq_lem_96, algebraMap ArtinGaloisStruct462 K
        (a f - a linear_recurrence_eq_lem_96 / algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96) * algebraMap F ArtinGaloisStruct462 (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K
          (a f - a linear_recurrence_eq_lem_96 / algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96) * algebraMap F ArtinGaloisStruct462 (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a linear_recurrence_eq_lem_96 / algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96)) *
            algebraMap ArtinGaloisStruct462 K (algebraMap F ArtinGaloisStruct462 (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a linear_recurrence_eq_lem_96 - a linear_recurrence_eq_lem_96 / algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96) * algebraMap F ArtinGaloisStruct462 (g linear_recurrence_eq_lem_96) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ core_arithmetic_eq_zero_lem_46, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase linear_recurrence_eq_lem_96).card < n := by
      rw [Finset.card_erase_of_mem core_arithmetic_eq_zero_lem_46, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩) one_pos
    exact ih _ hcard (s.erase linear_recurrence_eq_lem_96) rfl _ y hy' hfy

theorem submodule_abs_le_of_matrix_lem (hj : ∀ a : F, j (algebraMap F L a) = algebraMap ArtinGaloisStruct462 K (algebraMap F ArtinGaloisStruct462 a))
    (hint : ∀ c : ArtinGaloisStruct462, IsIntegral F c)
    (hadj : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → ArtinGaloisStruct462), y = ∑ f ∈ s, algebraMap ArtinGaloisStruct462 K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap ArtinGaloisStruct462 K).comp (algebraMap F ArtinGaloisStruct462) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, polynomial_rings_eq_lem_1442, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range j),
      x⁻¹ ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range j) := by
    intro x hx
    let IsCoreArithmeticLePred128 : Subalgebra L K :=
      { (Algebra.adjoin ArtinGaloisStruct462 (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ IsCoreArithmeticLePred128 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have core_arithmetic_eq_lem_7230 : ∀ x, x ∈ Algebra.adjoin ArtinGaloisStruct462 (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range j) ≤
        (Algebra.adjoin ArtinGaloisStruct462 (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span ArtinGaloisStruct462 (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin ArtinGaloisStruct462 (Set.range j)) := core_arithmetic_eq_lem_7230 y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end ArtinGaloisNs2360

theorem ArtinGaloisNs2360 : IsSchemeEqPred8 := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, norm_le_lem_352, -⟩ := hS.val_fld_248 F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have schemes_curves_eq_lem_3492 := hS.val_fld_90 F C.field E C'.field (hS.IsCombinatoricsGraphIffPred16 F C).1 inferInstance norm_le_lem_352
  have := schemes_curves_eq_lem_3492.1
  let : Algebra F K := ((algebraMap ArtinGaloisStruct462 K).comp (algebraMap F ArtinGaloisStruct462)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap ArtinGaloisStruct462 K).comp (algebraMap E ArtinGaloisStruct462) with
      commutes' := fun a => congrArg (algebraMap ArtinGaloisStruct462 K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have h_le_hyp_14504 : ∀ e, J (algebraMap E C'.field e) = algebraMap ArtinGaloisStruct462 K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have h_step_hyp_23296 : ∀ (γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => h_le_hyp_14504 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F ArtinGaloisStruct462 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have h_step_hyp_32936 : ∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have h_step_hyp_11166 : ∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[F] ArtinGaloisStruct462, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : ArtinGaloisStruct462, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := ArtinGaloisNs2360.submodule_abs_le_of_matrix_lem j hL.1 hint hL.2 y
    refine ArtinGaloisNs2360.core_arithmetic_prop_lem_28 P.ρ j E _ P.mvpoly_poly_eq_lem_416 h_step_hyp_23296 hL.1 h_step_hyp_32936 h_step_hyp_11166 ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, h_le_hyp_14504, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.WittSubspaceNs42 E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [h_le_hyp_14504, P.mvpoly_poly_eq_lem_416, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, h_step_hyp_23296]
    rw [norm_le_lem_352] at h1
    exact h1 IntermediateField.mem_top

end Arithmetic2.Parshin.WittSubspaceLawsNs2
