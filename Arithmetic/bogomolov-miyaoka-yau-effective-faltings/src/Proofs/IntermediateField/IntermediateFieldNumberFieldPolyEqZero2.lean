import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs5182

section

variable {F K L : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [Field L]
  [Algebra F L] (ρ : (aux_sym_7787 ≃ₐ[F] aux_sym_7787) →* (K ≃+* K)) (j : L →+* K)

theorem aux_lem_150 (h_step_33848 : ∀ γ c, ρ γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap aux_sym_7787 K (algebraMap F aux_sym_7787 a))
    (h_step_22911 : ∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, γ a = a) → ∃ c : F, algebraMap F aux_sym_7787 c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → aux_sym_7787, ∑ f ∈ s, algebraMap aux_sym_7787 K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha aux_sym_1305 aux_sym_706
  by_contra h0
  have aux_sym_989 : ∑ f ∈ s, algebraMap aux_sym_7787 K (a f / a aux_sym_1305) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap aux_sym_7787 K (a f / a aux_sym_1305) * j f
        = algebraMap aux_sym_7787 K (a aux_sym_1305)⁻¹ * ∑ f ∈ s, algebraMap aux_sym_7787 K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have h_step_40475 : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∀ f ∈ s, γ (a f / a aux_sym_1305) = a f / a aux_sym_1305 := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap aux_sym_7787 K (γ (a f / a aux_sym_1305) - a f / a aux_sym_1305) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap aux_sym_7787 K (a f / a aux_sym_1305) * j f)
          = ∑ f ∈ s, algebraMap aux_sym_7787 K (γ (a f / a aux_sym_1305)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, h_step_33848, hfix]
      rw [aux_sym_989, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, aux_sym_989, sub_zero]
    have h3 : γ (a aux_sym_1305 / a aux_sym_1305) - a aux_sym_1305 / a aux_sym_1305 = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ aux_sym_706, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase aux_sym_1305).card < n := by
      rw [Finset.card_erase_of_mem aux_sym_706, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨aux_sym_1305, aux_sym_706⟩) one_pos
    have h4 := ih _ hcard (s.erase aux_sym_1305) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = aux_sym_1305
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F aux_sym_7787 c = a f / a aux_sym_1305 :=
    fun f hf => h_step_22911 _ fun γ => h_step_40475 γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← aux_sym_989]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum aux_sym_1305 aux_sym_706
  have aux_sym_10106 := he aux_sym_1305 aux_sym_706
  rw [h5, map_zero, div_self h0] at aux_sym_10106
  exact zero_ne_one aux_sym_10106

theorem aux_sym_188 (E : Type) [Field E] [Algebra E aux_sym_7787] (R : Set K)
    (h_step_33848 : ∀ γ c, ρ γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap aux_sym_7787 K (algebraMap F aux_sym_7787 a))
    (h_step_22911 : ∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, γ a = a) → ∃ c : F, algebraMap F aux_sym_7787 c = a)
    (h_step_9804 : ∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ x : E, γ (algebraMap E aux_sym_7787 x) =
      algebraMap E aux_sym_7787 x) → γ a = a) → ∃ c : E, algebraMap E aux_sym_7787 c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap aux_sym_7787 K (algebraMap E aux_sym_7787 (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → aux_sym_7787) (y : K),
      y = ∑ f ∈ s, algebraMap aux_sym_7787 K (a f) * j f →
      (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ x : E, γ (algebraMap E aux_sym_7787 x) = algebraMap E aux_sym_7787 x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have aux_sym_8343 : ∀ f ∈ s, ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ x : E, γ (algebraMap E aux_sym_7787 x) =
        algebraMap E aux_sym_7787 x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap aux_sym_7787 K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap aux_sym_7787 K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, h_step_33848, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (aux_lem_150 ρ j h_step_33848 hfix hj h_step_22911 _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E aux_sym_7787 c = a f :=
      fun f hf => h_step_9804 _ (aux_sym_8343 f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap aux_sym_7787 K (algebraMap E aux_sym_7787 (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, aux_sym_1305, aux_sym_706, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap aux_sym_7787 K (algebraMap F aux_sym_7787 (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F aux_sym_7787 (g aux_sym_1305) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase aux_sym_1305, algebraMap aux_sym_7787 K
        (a f - a aux_sym_1305 / algebraMap F aux_sym_7787 (g aux_sym_1305) * algebraMap F aux_sym_7787 (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap aux_sym_7787 K
          (a f - a aux_sym_1305 / algebraMap F aux_sym_7787 (g aux_sym_1305) * algebraMap F aux_sym_7787 (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap aux_sym_7787 K (a aux_sym_1305 / algebraMap F aux_sym_7787 (g aux_sym_1305)) *
            algebraMap aux_sym_7787 K (algebraMap F aux_sym_7787 (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a aux_sym_1305 - a aux_sym_1305 / algebraMap F aux_sym_7787 (g aux_sym_1305) * algebraMap F aux_sym_7787 (g aux_sym_1305) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ aux_sym_706, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase aux_sym_1305).card < n := by
      rw [Finset.card_erase_of_mem aux_sym_706, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨aux_sym_1305, aux_sym_706⟩) one_pos
    exact ih _ hcard (s.erase aux_sym_1305) rfl _ y hy' hfy

theorem aux_decl_369 (hj : ∀ a : F, j (algebraMap F L a) = algebraMap aux_sym_7787 K (algebraMap F aux_sym_7787 a))
    (hint : ∀ c : aux_sym_7787, IsIntegral F c)
    (hadj : IntermediateField.adjoin aux_sym_7787 (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → aux_sym_7787), y = ∑ f ∈ s, algebraMap aux_sym_7787 K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin aux_sym_7787 (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, aux_sym_2439⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap aux_sym_7787 K).comp (algebraMap F aux_sym_7787) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, aux_sym_2439, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin aux_sym_7787 (Set.range j),
      x⁻¹ ∈ Algebra.adjoin aux_sym_7787 (Set.range j) := by
    intro x hx
    let aux_sym_3033 : Subalgebra L K :=
      { (Algebra.adjoin aux_sym_7787 (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ aux_sym_3033 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have aux_sym_3246 : ∀ x, x ∈ Algebra.adjoin aux_sym_7787 (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin aux_sym_7787 (Set.range j) ≤
        (Algebra.adjoin aux_sym_7787 (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin aux_sym_7787 (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span aux_sym_7787 (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin aux_sym_7787 (Set.range j)) := aux_sym_3246 y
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

end AuxNs5182

theorem AuxNs5182 : auxDef_5090 := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, aux_sym_3241, -⟩ := hS.fld_113 F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have aux_sym_9549 := hS.fld_39 F C.field E C'.field (hS.aux_sym_4681 F C).1 inferInstance aux_sym_3241
  have := aux_sym_9549.1
  let : Algebra F K := ((algebraMap aux_sym_7787 K).comp (algebraMap F aux_sym_7787)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap aux_sym_7787 K).comp (algebraMap E aux_sym_7787) with
      commutes' := fun a => congrArg (algebraMap aux_sym_7787 K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have h_step_52469 : ∀ e, J (algebraMap E C'.field e) = algebraMap aux_sym_7787 K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have h_step_20612 : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => h_step_52469 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E aux_sym_7787 := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F aux_sym_7787 := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have h_step_29029 : ∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have h_step_9804 : ∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : aux_sym_7787, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := AuxNs5182.aux_decl_369 j hL.1 hint hL.2 y
    refine AuxNs5182.aux_sym_188 P.ρ j E _ P.aux_sym_1933 h_step_20612 hL.1 h_step_29029 h_step_9804 ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, h_step_52469, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.AuxNs243 E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [h_step_52469, P.aux_sym_1933, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, h_step_20612]
    rw [aux_sym_3241] at h1
    exact h1 IntermediateField.mem_top

end aux_sym_5167.AuxNs6225.aux_sym_3661
