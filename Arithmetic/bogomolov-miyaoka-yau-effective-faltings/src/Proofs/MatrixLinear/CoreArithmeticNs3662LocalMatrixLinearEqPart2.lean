import Proofs.ArtinGalois.CoreArithmeticNs3662LocalMatrixLinear900

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField Module
open scoped NNReal

theorem matrix_linear_eq_zero_lem_502 : matrixLinearDef_900 0 = 0 := by simp [matrixLinearDef_900]

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by simp [matrixLinearDef_900]

theorem artin_galois_le_lem_1172 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  simp only [matrixLinearDef_900, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem log_le_lem_40 (x : ℝ≥0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  simp [matrixLinearDef_900, Real.log_inv]

theorem log_sum_prod_ne_zero_lem {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : matrixLinearDef_900 y ≤ matrixLinearDef_900 x := by
  simp only [matrixLinearDef_900, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem sum_prod_mem_lem_42 {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    matrixLinearDef_900 (∏ i ∈ s, f i) = ∑ i ∈ s, matrixLinearDef_900 (f i) := by
  simp only [matrixLinearDef_900, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem card_eq_lem_550 (x : ℝ≥0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  simp [matrixLinearDef_900, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem MatrixLinearNs1310.core_arithmetic_eq_zero_lem_6 (h : MatrixLinearNs1310 b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem MatrixLinearNs1310.apply (h : MatrixLinearNs1310 b ν e) (i : Fin r) : ν (e i) = 1 := by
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

theorem MatrixLinearNs1310.nat_deg_eq_of_lin_indep_deriv_lem (h : MatrixLinearNs1310 b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.core_arithmetic_eq_zero_lem_6] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem MatrixLinearNs1310.submodule_mem_lem_4 (v : V) (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp core_arithmetic_eq_lem_15176
  exact ⟨a, ha.symm⟩

theorem MatrixLinearNs1310.smul (h : MatrixLinearNs1310 b ν e) (c : Ω) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 v core_arithmetic_eq_lem_15176
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem MatrixLinearNs1310.log_le_lem_14 (h : MatrixLinearNs1310 b ν e) {v w : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 v core_arithmetic_eq_lem_15176
  obtain ⟨a', rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem AbelianHeightsNs22.matrix_linear_eq_lem_48 {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem AbelianHeightsNs22.finrank_matrix_eq_lem {W : Submodule Ω V} (h : MatrixLinearNs1310 b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.nat_deg_eq_of_lin_indep_deriv_lem, Fintype.card_fin]

theorem core_arithmetic_mem_lem_1252 (W : Submodule Ω V) (i : Fin (finrank Ω W)) : ArtinGaloisStruct12 W i ∈ W := by
  unfold ArtinGaloisStruct12
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem lin_indep_submodule_eq_lem_10 (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (ArtinGaloisStruct12 W) ∧ Submodule.span Ω (Set.range (ArtinGaloisStruct12 W)) = W := by
  have hb : ArtinGaloisStruct12 W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold ArtinGaloisStruct12
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem MatrixLinearNs1310.congr {ν' : V → ℝ≥0} (h : MatrixLinearNs1310 b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : MatrixLinearNs1310 b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem AbelianHeightsNs22.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    AbelianHeightsNs22 b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v core_arithmetic_eq_lem_15176 => hν v (hs ▸ core_arithmetic_eq_lem_15176)⟩

theorem convex_measure_eq_of_matrix_lem_130 {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    convex_measure_eq_lem_7024 Ω ν e = convex_measure_eq_lem_7024 Ω ν' e := by
  unfold convex_measure_eq_lem_7024
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem matrix_linear_eq_of_submodule_lem_44 {ν₁ ν₂ h_step_hyp_29344 h_step_hyp_20108 : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = h_step_hyp_29344 v)
    (h₂ : ∀ v ∈ W, ν₂ v = h_step_hyp_20108 v) : drop ν₁ ν₂ W = drop h_step_hyp_29344 h_step_hyp_20108 W := by
  unfold drop
  rw [convex_measure_eq_of_matrix_lem_130 h₁ (core_arithmetic_mem_lem_1252 W), convex_measure_eq_of_matrix_lem_130 h₂ (core_arithmetic_mem_lem_1252 W)]

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem artin_galois_eq_of_submodule_lem_18 {ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    submoduleDef_78 ν W = submoduleDef_78 ν' W := by
  unfold submoduleDef_78
  congr 1
  funext b
  rw [convex_measure_eq_of_matrix_lem_130 (hν b) (core_arithmetic_mem_lem_1252 W)]

theorem MatrixLinearLocalNs.congr {ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V} (h : MatrixLinearLocalNs ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : MatrixLinearLocalNs ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' h_cont_hyp_126 a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' h_cont_hyp_126 a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v core_arithmetic_eq_lem_15176 => hν b v (hs ▸ core_arithmetic_eq_lem_15176)⟩

def CoreArithmeticNs172.IsWittSubspaceLePred2 : CoreArithmeticNs172 L t := ⟨⊥, inferInstance⟩

theorem matrix_linear_eq_zero_lem_1228 : ConvexMeasureNs18 (0 : ArtinGaloisDefsNs6 L t → ℝ) :=
  ⟨⟨CoreArithmeticNs172.IsWittSubspaceLePred2, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem ConvexMeasureNs18.map₂ (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) :
    ConvexMeasureNs18 fun b => f (φ b) (ψ b) := by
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

variable {I : (ArtinGaloisDefsNs6 L t → ℝ) → ℝ}

theorem MatrixLinearLocalNs12.mvpoly_poly_eq_lem_20 (hI : MatrixLinearLocalNs12 I) : I 0 = 0 := by
  have h := hI.smul 0 0 matrix_linear_eq_zero_lem_1228
  simpa using h

theorem MatrixLinearLocalNs12.core_arithmetic_prop_lem_12 (hI : MatrixLinearLocalNs12 I) (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : ConvexMeasureNs18 (φ - ψ) := ConvexMeasureNs18.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem MatrixLinearLocalNs12.mono (hI : MatrixLinearLocalNs12 I) (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : ConvexMeasureNs18 (ψ - φ) := ConvexMeasureNs18.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.core_arithmetic_prop_lem_12 hA hψ hφ] at h0
  linarith

theorem MatrixLinearLocalNs12.core_arithmetic_prop_lem_8 (hI : MatrixLinearLocalNs12 I) (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → ArtinGaloisDefsNs6 L t → ℝ) (h : ∀ i ∈ s, ConvexMeasureNs18 (φ i)) :
    ConvexMeasureNs18 (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨matrix_linear_eq_zero_lem_1228, hI.mvpoly_poly_eq_lem_20⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ConvexMeasureNs18.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end IsPrimeSpectrumIdealNormIdealExistsPred50

end Arithmetic2.CoreArithmeticNs3662
