import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_13639 : auxDef_614 := by
  intro cl hm aux_sym_5952 L _ S n m t hsum
  obtain ⟨h_step_37899, hcusp, hgen, -, -, h_step_6366, -⟩ := hm.skel L S
  let E : ∀ v, AuxNs84 L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.aux_sym_5043 v
  let T : ∀ v, Finset (aux_sym_9762 L (S.K v)) := fun v =>
    (S.aux_sym_1207.filter fun β => β.1 = v).preimage (fun P : aux_sym_9762 L (S.K v) => (⟨v, P⟩ : S.aux_sym_10325))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.aux_sym_10325) ∈ S.aux_sym_1207 := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have h_step_12489 : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : aux_sym_9762 L (S.K v)), (⟨v, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have h_step_40023 : ∀ β : S.aux_sym_10325, β ∈ S.aux_decl_114 → β.2.aux_sym_61 (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.aux_eq_lem_11419 cl.aux_sym_7194 (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have h_step_19878 : ∀ v, 0 < S.d v → ∃ f ∈ aux_sym_2217 L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.aux_decl_4 P.aux_sym_350 N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v aux_sym_6589
    refine aux_sym_5952 L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have aux_sym_10268 := h_step_12489 v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.aux_sym_61 (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [h_step_40023 ⟨v, P⟩ aux_sym_10268, hE v P aux_sym_10268]
    · have aux_sym_8921 : (E v).aux_sym_377 = 2 * (aux_sym_2928 L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.aux_sym_5043 v).aux_sym_377 := rfl
        rw [aux_lem_25787, cl.fld_1093] at hd
        show (n • (S.X v).K + (n - 1) • S.aux_sym_5043 v).aux_sym_377 = _
        rw [aux_lem_25787, aux_eq_lem_11932, aux_eq_lem_11932, cl.fld_1093, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.aux_sym_1207 with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : aux_sym_9762 L (S.K v) => (⟨v, P⟩ : S.aux_sym_10325)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (aux_sym_2928 L (S.K v) : ℤ) - 2 < (E v).aux_sym_377 - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [aux_sym_8921, hs]
        linarith [hsum v aux_sym_6589]
      exact_mod_cast key
  choose f h_step_1990 hfc using h_step_19878
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have h_step_7558 : ∀ β ∈ S.aux_decl_114, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.aux_lem_611 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := h_step_1990 β.1 h
      rw [cl.aux_sym_3971] at hf
      have hg : β.2.aux_decl_218 (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (h_step_40023 β hβ).ge
      have h1 := β.2.aux_sym_1014 cl.aux_sym_7194 (hf β.2) hg
      refine β.2.aux_lem_27824 (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.aux_sym_10205 1
  refine ⟨y, (h_step_6366 n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.aux_sym_5043 v + (0 : ∀ i, AuxNs84 L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact aux_le_lem_9854 cl.aux_sym_3971 hle (h_step_1990 v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [h_step_7558 β hβ, h_step_7558 (S.aux_sym_2786 β) (S.aux_sym_1375.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have aux_sym_6589 : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have h_step_44540 : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v aux_sym_6589 := dif_pos aux_sym_6589
    show P.aux_decl_4 P.aux_sym_350 N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v aux_sym_6589 P h_step_44540 N hN

end aux_sym_5167.AuxNs6291.AuxNs417
