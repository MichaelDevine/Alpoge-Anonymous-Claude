module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs1750
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem core_arithmetic_mem_lem_322 (s t : Finset Ω) (primeSpectrumIdealPrimeDef : t ⊆ s) (Z : Ω → α) (z : α) :
    (CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).normDef_24 fun ω => Z ω = z := by
  rw [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428, CoreArithmeticNs616.combinatorics_graph_eq_lem_4428]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨primeSpectrumIdealPrimeDef h.1, h.2, h.1⟩⟩

theorem sum_mem_lem_1522 (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (CoreArithmeticNs1810.ncard_eq_lem t).normDef_24 (fun ω => Z ω = z) = 1 := by
  simp only [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428, ← sum_div]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise mvpoly_poly_coeff_eq_lem_106).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem core_arithmetic_mem_lem_404 (s t : Finset Ω) (primeSpectrumIdealPrimeDef : t ⊆ s) (Z : Ω → α) :
    (CoreArithmeticNs1810.ncard_eq_lem s).artinGaloisDef_934 (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).artinGaloisDef_934 Z + (#(s \ t) / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem (s \ t)).artinGaloisDef_934 Z +
        (CoreArithmeticNs1810.ncard_eq_lem s).artinGaloisDef_934 (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [CoreArithmeticNs616.sum_mem_lem_546 _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    CoreArithmeticNs616.sum_mem_lem_546 (CoreArithmeticNs1810.ncard_eq_lem s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).normDef_24 fun ω => Z ω = z := by
    intro z
    rw [← core_arithmetic_mem_lem_322 s t primeSpectrumIdealPrimeDef Z z]
    unfold CoreArithmeticNs1810.normDef_24
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem (s \ t)).normDef_24 fun ω => Z ω = z := by
    intro z
    rw [← core_arithmetic_mem_lem_322 s (s \ t) hdiff Z z]
    unfold CoreArithmeticNs1810.normDef_24
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, CoreArithmeticNs1810.ncard_eq_lem, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have h_subset_hyp_46 : ((CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428]
    simp only [decide_eq_true_eq]
    have h_eq_hyp_1016 : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨primeSpectrumIdealPrimeDef h, h⟩⟩
    rw [h_eq_hyp_1016]
  have h_finite_hyp_74 : ((CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428]
    simp only [decide_eq_false_iff_not]
    have h_eq_hyp_1016 : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [h_eq_hyp_1016]
  have core_arithmetic_le_lem_6836 : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem u).normDef_24 fun ω => Z ω = z) =
      (#u / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem u).artinGaloisDef_934 Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have h_subset_hyp_232 : (CoreArithmeticNs1810.ncard_eq_lem u).supp.image Z ⊆ S := image_subset_image hus
    rw [CoreArithmeticNs616.sum_mem_lem_546 _ _ h_subset_hyp_232, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [sum_mem_lem_1522 u hu Z h_subset_hyp_232, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, h_subset_hyp_46, h_finite_hyp_74]
  rw [sum_add_distrib, core_arithmetic_le_lem_6836 t primeSpectrumIdealPrimeDef, core_arithmetic_le_lem_6836 (s \ t) hdiff]
  ring

theorem abelian_heights_eq_of_inj_lem_4 {β : Type} (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.artinGaloisDef_934 (fun ω => f (X ω)) = μ.artinGaloisDef_934 X := by
  rw [CoreArithmeticNs616.sum_mem_lem_546 μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    CoreArithmeticNs616.sum_mem_lem_546 μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold CoreArithmeticNs1810.normDef_24
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem core_arithmetic_mem_lem_1056 {β : Type} (s t : Finset Ω) (primeSpectrumIdealPrimeDef : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 X Y + (#(s \ t) / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem (s \ t)).abelianHeightsDef_846 X Y := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  have h_eq_hyp_7968 : (CoreArithmeticNs1810.ncard_eq_lem s).artinGaloisDef_934 (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (CoreArithmeticNs1810.ncard_eq_lem s).artinGaloisDef_934 (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := abelian_heights_eq_of_inj_lem_4 (CoreArithmeticNs1810.ncard_eq_lem s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [h_eq_hyp_7968, core_arithmetic_mem_lem_404 s t primeSpectrumIdealPrimeDef (fun ω => (X ω, Y ω)), core_arithmetic_mem_lem_404 s t primeSpectrumIdealPrimeDef Y]
  ring

end Corollaries.SumProduct.CoreArithmeticNs1750
