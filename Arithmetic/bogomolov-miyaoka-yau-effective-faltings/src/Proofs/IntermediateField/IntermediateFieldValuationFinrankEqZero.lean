import Proofs.IntermediateField.IntermediateFieldValuationMatrix6

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module
open scoped NNReal

theorem aux_sym_3619 : aux_sym_6360 0 = 0 := by simp [aux_sym_6360]

theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by simp [aux_sym_6360]

theorem aux_lem_10854 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  simp only [aux_sym_6360, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem aux_eq_lem_503 (x : ℝ≥0) : aux_sym_6360 x⁻¹ = -aux_sym_6360 x := by
  simp [aux_sym_6360, Real.log_inv]

theorem aux_sym_6850 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : aux_sym_6360 y ≤ aux_sym_6360 x := by
  simp only [aux_sym_6360, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem sum_prod_eq_of_nnreal_lem {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    aux_sym_6360 (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_6360 (f i) := by
  simp only [aux_sym_6360, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem aux_lem_27474 (x : ℝ≥0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  simp [aux_sym_6360, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem AuxNs3290.aux_eq_zero_lem_15 (h : AuxNs3290 b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem AuxNs3290.apply (h : AuxNs3290 b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem AuxNs3290.lin_indep_lem (h : AuxNs3290 b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.aux_eq_zero_lem_15] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem AuxNs3290.aux_sym_143 (v : V) (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp aux_sym_6589
  exact ⟨a, ha.symm⟩

theorem AuxNs3290.smul (h : AuxNs3290 b ν e) (c : Ω) {v : V} (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 v aux_sym_6589
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem AuxNs3290.aux_sym_266 (h : AuxNs3290 b ν e) {v w : V} (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := AuxNs3290.aux_sym_143 v aux_sym_6589
  obtain ⟨a', rfl⟩ := AuxNs3290.aux_sym_143 w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem AuxNs420.aux_lem_142 {W : Submodule Ω V} (h : AuxNs420 b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem AuxNs420.finrank_eq_lem {W : Submodule Ω V} (h : AuxNs3290 b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.lin_indep_lem, Fintype.card_fin]

theorem aux_sym_10392 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : aux_sym_363 W i ∈ W := by
  unfold aux_sym_363
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem submodule_lin_indep_eq_lem_5 (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (aux_sym_363 W) ∧ Submodule.span Ω (Set.range (aux_sym_363 W)) = W := by
  have hb : aux_sym_363 W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold aux_sym_363
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem AuxNs3290.congr {ν' : V → ℝ≥0} (h : AuxNs3290 b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : AuxNs3290 b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem AuxNs420.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : AuxNs420 b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    AuxNs420 b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v aux_sym_6589 => hν v (hs ▸ aux_sym_6589)⟩

theorem aux_eq_lem_13753 {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    aux_sym_10069 Ω ν e = aux_sym_10069 Ω ν' e := by
  unfold aux_sym_10069
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem eq_of_submodule_nnreal_lem {ν₁ ν₂ h_step_25920 h_step_17792 : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = h_step_25920 v)
    (h₂ : ∀ v ∈ W, ν₂ v = h_step_17792 v) : drop ν₁ ν₂ W = drop h_step_25920 h_step_17792 W := by
  unfold drop
  rw [aux_eq_lem_13753 h₁ (aux_sym_10392 W), aux_eq_lem_13753 h₂ (aux_sym_10392 W)]

end Local

section auxDef_12271

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem eq_of_submodule_nnreal_lem_2 {ν ν' : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    aux_sym_2348 ν W = aux_sym_2348 ν' W := by
  unfold aux_sym_2348
  congr 1
  funext b
  rw [aux_eq_lem_13753 (hν b) (aux_sym_10392 W)]

theorem AuxNs1126.congr {ν ν' : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V} (h : AuxNs1126 ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : AuxNs1126 ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' h_step_27897 a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' h_step_27897 a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v aux_sym_6589 => hν b v (hs ▸ aux_sym_6589)⟩

def AuxNs345.aux_decl_417 : AuxNs345 L t := ⟨⊥, inferInstance⟩

theorem aux_lem_23833 : AuxNs46 (0 : aux_sym_3292 L t → ℝ) :=
  ⟨⟨AuxNs345.aux_decl_417, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem AuxNs46.map₂ (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) :
    AuxNs46 fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (aux_sym_3292 L t → ℝ) → ℝ}

theorem AuxNs5836.aux_sym_256 (hI : AuxNs5836 I) : I 0 = 0 := by
  have h := hI.smul 0 0 aux_lem_23833
  simpa using h

theorem AuxNs5836.aux_sym_60 (hI : AuxNs5836 I) (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : AuxNs46 (φ - ψ) := AuxNs46.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem AuxNs5836.mono (hI : AuxNs5836 I) (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : AuxNs46 (ψ - φ) := AuxNs46.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.aux_sym_60 hA hψ hφ] at h0
  linarith

theorem AuxNs5836.aux_sym_39 (hI : AuxNs5836 I) (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → aux_sym_3292 L t → ℝ) (h : ∀ i ∈ s, AuxNs46 (φ i)) :
    AuxNs46 (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨aux_lem_23833, hI.aux_sym_256⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨AuxNs46.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end auxDef_12271

end aux_sym_5167.AuxNs6291
