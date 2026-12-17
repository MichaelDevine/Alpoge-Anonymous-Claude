import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module

namespace IntermediateFieldValuationNs56

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_lem_24984 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') : aux_sym_3292.aux_sym_7859 N b' b :=
  fun a ha => (h a ha).symm

theorem aux_lem_2727 {N : AuxNs345 L t} {b b' b'' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b')
    (h' : aux_sym_3292.aux_sym_7859 N b' b'') : aux_sym_3292.aux_sym_7859 N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem aux_lem_3653 {N N' : AuxNs345 L t} (hle : N.1 ≤ N'.1) {b b' : aux_sym_3292 L t}
    (h : aux_sym_3292.aux_sym_7859 N' b b') : aux_sym_3292.aux_sym_7859 N b b' :=
  fun a ha => h a (hle ha)

theorem aux_eq_lem_9600 {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : aux_sym_3292.aux_sym_7859 N b b') :
    b.aux_sym_303 N = b'.aux_sym_303 N := by
  unfold aux_sym_3292.aux_sym_303
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def AuxNs169 (N : AuxNs345 L t) (φ : aux_sym_3292 L t → ℝ) : Prop :=
  ∀ b b', aux_sym_3292.aux_sym_7859 N b b' → φ b = φ b'

def AuxNs4160 (N : AuxNs345 L t) (φ : aux_sym_3292 L t → ℝ) : Prop :=
  ∃ s : Finset (aux_sym_3292 L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, aux_sym_3292.aux_sym_7859 N b b'

def sumDef_153 (N : AuxNs345 L t) (σ : aux_sym_9762 L N.1 → aux_sym_3292 L t) (φ : aux_sym_3292 L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).aux_sym_303 N * finrank L⟮t⟯ N.1)

theorem AuxNs169.mono {N N' : AuxNs345 L t} (hle : N.1 ≤ N'.1) {φ : aux_sym_3292 L t → ℝ}
    (h : AuxNs169 N φ) : AuxNs169 N' φ :=
  fun b b' hs => h b b' (aux_lem_3653 hle hs)

theorem AuxNs4160.add {N : AuxNs345 L t} {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs4160 N φ)
    (hψ : AuxNs4160 N ψ) : AuxNs4160 N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem AuxNs4160.smul {N : AuxNs345 L t} {φ : aux_sym_3292 L t → ℝ} (c : ℝ) (hφ : AuxNs4160 N φ) :
    AuxNs4160 N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section h_step_39951

variable {N : AuxNs345 L t} {π : aux_sym_3292 L t → aux_sym_9762 L N.1} {σ : aux_sym_9762 L N.1 → aux_sym_3292 L t}

theorem finset_lem_2 (hπ : auxDef_4526 N π) (hσ : ∀ P, π (σ P) = P) {φ : aux_sym_3292 L t → ℝ}
    (hφ : AuxNs4160 N φ) : ∃ T : Finset (aux_sym_9762 L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', h_step_44515⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (aux_lem_24984 h_step_44515), hσ]⟩

theorem finrank_sum_eq_of_finset_lem {φ : aux_sym_3292 L t → ℝ} (T : Finset (aux_sym_9762 L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    sumDef_153 N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).aux_sym_303 N * finrank L⟮t⟯ N.1) := by
  unfold sumDef_153
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem aux_eq_lem_3168 (hπ : auxDef_4526 N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : aux_sym_3292 L t → ℝ}
    (hφ : AuxNs4160 N φ) (hψ : AuxNs4160 N ψ) :
    sumDef_153 N σ (φ + ψ) = sumDef_153 N σ φ + sumDef_153 N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := finset_lem_2 hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := finset_lem_2 hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [finrank_sum_eq_of_finset_lem _ h₁', finrank_sum_eq_of_finset_lem _ h₂',
    finrank_sum_eq_of_finset_lem (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem aux_eq_lem_16250 (hπ : auxDef_4526 N π) (hσ : ∀ P, π (σ P) = P) {φ : aux_sym_3292 L t → ℝ} (c : ℝ)
    (hφ : AuxNs4160 N φ) : sumDef_153 N σ (c • φ) = c * sumDef_153 N σ φ := by
  obtain ⟨T, hT⟩ := finset_lem_2 hπ hσ hφ
  rw [finrank_sum_eq_of_finset_lem _ hT, finrank_sum_eq_of_finset_lem (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem aux_iff_lem_1671 (hM : auxDef_6227) (hc : AuxNs699 L N.1) (hπ : auxDef_4526 N π) (b : aux_sym_3292 L t)
    (hu : 0 < b.aux_sym_303 N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [aux_sym_9762.aux_decl_218]
  rw [aux_sym_9762.aux_iff_lem_967 _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have aux_sym_989 : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : aux_sym_6360 (b.1 a) < 0 := by
      unfold aux_sym_6360
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).aux_sym_61 a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ aux_sym_6360 (b.1 a) := by
      unfold aux_sym_6360
      exact neg_nonneg.mpr (Real.log_nonpos aux_sym_989.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end h_step_39951

theorem aux_eq_lem_1796 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : aux_sym_9762 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section aux_sym_10408

variable {N N' : AuxNs345 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : aux_sym_3292 L t → aux_sym_9762 L N.1} {π' : aux_sym_3292 L t → aux_sym_9762 L N'.1}

theorem aux_sym_5209 (hM : auxDef_6227) (hc : AuxNs699 L N.1) (hc' : AuxNs699 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : auxDef_4526 N π)
    (hπ' : auxDef_4526 N' π') (b : aux_sym_3292 L t) (hu : 0 < b.aux_sym_303 N) (hu' : 0 < b.aux_sym_303 N') :
    (π' b).aux_sym_277 N.1 = π b := by
  apply aux_eq_lem_1796
  ext a
  simp only [aux_sym_9762.aux_sym_277, ValuationSubring.mem_comap]
  rw [aux_iff_lem_1671 hM hc' hπ' b hu', aux_iff_lem_1671 hM hc hπ b hu, hcoe]

theorem aux_eq_lem_11458 (hC : AuxNs2638) (hc : AuxNs699 L N.1) (hc' : AuxNs699 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : auxDef_4526 N π)
    (hπ' : auxDef_4526 N' π') (b : aux_sym_3292 L t) (hu : 0 < b.aux_sym_303 N) (hu' : 0 < b.aux_sym_303 N') :
    (((π' b).aux_sym_5212 N.1 : ℕ) : ℝ) = b.aux_sym_303 N / b.aux_sym_303 N' := by
  have := hc
  have h_step_50365 := aux_sym_5209 hC.aux_sym_1768 hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).aux_sym_350)
  have h2 := hπ.2.2 b (π b).aux_sym_350
  rw [hcoe] at h1
  rw [h1, aux_sym_9762.aux_eq_lem_12895 _ hC.fld_1474] at h2
  unfold aux_sym_9762.aux_sym_5212
  rw [h_step_50365]
  set z := (π' b).aux_sym_61 (algebraMap N.1 N'.1 (π b).aux_sym_350)
  have hz : (z : ℝ) = b.aux_sym_303 N / b.aux_sym_303 N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have h_step_18726 : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg h_step_18726]

end aux_sym_10408

theorem eq_of_finrank_alg_hom_lem (hC : AuxNs2638) (hu : ∀ (M : AuxNs345 L t) (b : aux_sym_3292 L t), 0 < b.aux_sym_303 M)
    {N N' : AuxNs345 L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : AuxNs699 L N.1) (hc' : AuxNs699 L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (aux_sym_8921 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : aux_sym_3292 L t → aux_sym_9762 L N.1} {π' : aux_sym_3292 L t → aux_sym_9762 L N'.1} (hπ : auxDef_4526 N π)
    (hπ' : auxDef_4526 N' π') {σ : aux_sym_9762 L N.1 → aux_sym_3292 L t} {σ' : aux_sym_9762 L N'.1 → aux_sym_3292 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : aux_sym_3292 L t → ℝ} (hfac : AuxNs169 N φ)
    (hfin : AuxNs4160 N φ) : sumDef_153 N' σ' φ = sumDef_153 N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := finset_lem_2 hπ hσ hfin
  choose S hS hsum using fun P : aux_sym_9762 L N.1 => hC.fld_2777 L N.1 N'.1 P
  have h_step_50365 : ∀ b, (π' b).aux_sym_277 N.1 = π b := fun b =>
    aux_sym_5209 hC.aux_sym_1768 hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have h_step_44515 : ∀ Q, aux_sym_3292.aux_sym_7859 N (σ' Q) (σ (Q.aux_sym_277 N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← h_step_50365, hσ', hσ]
  have h_step_12338 : ∀ Q, φ (σ' Q) / ((σ' Q).aux_sym_303 N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.aux_sym_277 N.1)) / ((σ (Q.aux_sym_277 N.1)).aux_sym_303 N * finrank L⟮t⟯ N'.1) * Q.aux_sym_5212 N.1 := by
    intro Q
    have hr := aux_eq_lem_11458 hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (h_step_44515 Q), aux_eq_lem_9600 (h_step_44515 Q)]
    have h1 := (hu N (σ (Q.aux_sym_277 N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [aux_sym_8921]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (aux_sym_9762 L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ aux_sym_8036
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact aux_sym_8036 (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (h_step_44515 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [finrank_sum_eq_of_finset_lem _ hsupp, finrank_sum_eq_of_finset_lem _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.aux_sym_277 N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [h_step_12338 Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.aux_sym_5212 N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, aux_sym_8921]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem aux_eq_lem_16530 (hC : AuxNs2638) (hu : ∀ (M : AuxNs345 L t) (b : aux_sym_3292 L t), 0 < b.aux_sym_303 M)
    {N N' : AuxNs345 L t} (hle : N.1 ≤ N'.1) (hc : AuxNs699 L N.1) (hc' : AuxNs699 L N'.1)
    {π : aux_sym_3292 L t → aux_sym_9762 L N.1} {π' : aux_sym_3292 L t → aux_sym_9762 L N'.1} (hπ : auxDef_4526 N π)
    (hπ' : auxDef_4526 N' π') {σ : aux_sym_9762 L N.1 → aux_sym_3292 L t} {σ' : aux_sym_9762 L N'.1 → aux_sym_3292 L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : aux_sym_3292 L t → ℝ} (hfac : AuxNs169 N φ)
    (hfin : AuxNs4160 N φ) : sumDef_153 N' σ' φ = sumDef_153 N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have aux_sym_8921 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact eq_of_finrank_alg_hom_lem hC hu hc hc' hcoe aux_sym_8921 hπ hπ' hσ hσ' hfac hfin

end IntermediateFieldValuationNs56

open IntermediateFieldValuationNs56 in
theorem aux_lem_9871 : auxDef_1713 := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), 0 < b.aux_sym_303 N := fun N b => (hU L Ω t hb N b).1
  choose h_step_30410 π hπ using hR L Ω t hb
  let σ : ∀ N : AuxNs345 L t, aux_sym_9762 L N.1 → aux_sym_3292 L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have h_step_32982 : ∀ φ, AuxNs46 φ → ∀ N, AuxNs4160 N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : AuxNs345 L t) (φ : aux_sym_3292 L t → ℝ), AuxNs169 N₁ φ → AuxNs169 N₂ φ →
      AuxNs4160 N₁ φ → AuxNs4160 N₂ φ → sumDef_153 N₁ (σ N₁) φ = sumDef_153 N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : AuxNs345 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← aux_eq_lem_16530 hC hu (N := N₁) (N' := N₃) le_sup_left (h_step_30410 N₁) (h_step_30410 N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      aux_eq_lem_16530 hC hu (N := N₂) (N' := N₃) le_sup_right (h_step_30410 N₂) (h_step_30410 N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (aux_sym_3292 L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, AuxNs169 N φ then sumDef_153 h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, AuxNs169 N φ → (∀ N', AuxNs4160 N' φ) → I φ = sumDef_153 N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, AuxNs169 N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have h_step_47938 : AuxNs5836 I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : AuxNs345 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : AuxNs169 N₃ φ := AuxNs169.mono (N := N₁) le_sup_left h₁
      have h₂' : AuxNs169 N₃ ψ := AuxNs169.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (h_step_32982 φ hφ M).add (h_step_32982 ψ hψ M),
        hI N₃ φ h₁' (h_step_32982 φ hφ), hI N₃ ψ h₂' (h_step_32982 ψ hψ),
        aux_eq_lem_3168 (hπ N₃) (hσ N₃) (h_step_32982 φ hφ N₃) (h_step_32982 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (h_step_32982 φ hφ M).smul c,
        hI N φ hN (h_step_32982 φ hφ), aux_eq_lem_16250 (hπ N) (hσ N) c (h_step_32982 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (h_step_32982 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : aux_sym_3292 L t → ℝ := fun b' => if aux_sym_3292.aux_sym_7859 N b b' then b.aux_sym_303 N else 0
      show I χ = _
      have hfac : AuxNs169 N χ := by
        intro b' b'' hs
        by_cases h : aux_sym_3292.aux_sym_7859 N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (aux_lem_2727 h hs)]
        · have h' : ¬aux_sym_3292.aux_sym_7859 N b b'' := fun h' => h (aux_lem_2727 h' (aux_lem_24984 hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have h_step_55321 : AuxNs46 χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (aux_sym_9762 L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬aux_sym_3292.aux_sym_7859 N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : aux_sym_3292.aux_sym_7859 N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (h_step_32982 χ h_step_55321), finrank_sum_eq_of_finset_lem _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← aux_eq_lem_9600 hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold aux_sym_181
  exact Classical.epsilon_spec ⟨I, h_step_47938⟩

end aux_sym_5167.AuxNs6291
