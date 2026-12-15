module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

variable {L L' : PeriodPair} {s : Finset ℂ}

open scoped Classical in
private lemma has_sum_mem_lem_2 {g : ℂ → ℂ} {a t : ℂ} (hle : L.lattice ≤ L'.lattice)
    (ht : t ∈ L'.lattice) (h : HasSum (fun l : L.lattice ↦ g (l + t)) a) :
    HasSum (fun w : L'.lattice ↦ if (w : ℂ) - t ∈ L.lattice then g w else 0) a := by
  let φ : L.lattice → L'.lattice := fun l ↦ ⟨l + t, L'.lattice.add_mem (hle l.2) ht⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have h : (a : ℂ) + t = b + t := congrArg Subtype.val hab
    exact Subtype.ext (add_right_cancel h)
  have witt_subspace_eq_zero_lem_174 : ∀ w ∉ Set.range φ, (if (w : ℂ) - t ∈ L.lattice then g w else 0) = 0 := by
    intro w hw
    rw [ite_eq_right_iff]
    intro hmem
    exact absurd ⟨⟨_, hmem⟩, Subtype.ext (by simp [φ])⟩ hw
  rw [← hφ.hasSum_iff witt_subspace_eq_zero_lem_174]
  convert h using 1
  funext l
  simp [φ]

private lemma has_sum_sum_mem_lem (hs : IsAbelianHeightsExistsPred136 L L' s) {g : ℂ → ℂ} {a : ℂ}
    {b : ℂ → ℂ} (h0 : HasSum (fun l : L.lattice ↦ g l) a)
    (hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ g (l + t)) (b t)) :
    HasSum (fun w : L'.lattice ↦ g w) (a + ∑ t ∈ s, b t) := by
  classical
  obtain ⟨hle, hsL, h_inj_hyp_90, hcov⟩ := hs
  have h_deriv_hyp_28 := has_sum_mem_lem_2 hle L'.lattice.zero_mem (g := g) (a := a) (by simpa using h0)
  have hsum := h_deriv_hyp_28.add (hasSum_sum fun t ht ↦ has_sum_mem_lem_2 hle (hsL t ht).1 (hb t ht))
  convert hsum using 1
  funext w
  by_cases hw : (w : ℂ) ∈ L.lattice
  · rw [Finset.sum_eq_zero, add_zero]
    · simp only [sub_zero, hw, ↓reduceIte]
    intro t ht
    rw [ite_eq_right_iff]
    intro hwt
    exfalso
    apply (hsL t ht).2
    simpa using L.lattice.sub_mem hw hwt
  · obtain hw' | ⟨t, ht, hwt⟩ := hcov w w.2
    · exact absurd hw' hw
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp only [sub_zero, hw, hwt, ↓reduceIte, zero_add]
    intro t' ht' coeff_ne_zero_of_val_lem
    rw [ite_eq_right_iff]
    intro h_le_hyp_1834
    exfalso
    apply coeff_ne_zero_of_val_lem
    refine h_inj_hyp_90 t' ht' t ht ?_
    simpa using L.lattice.sub_mem hwt h_le_hyp_1834

theorem sum_mem_lem_390 (hs : IsAbelianHeightsExistsPred136 L L' s) (z : ℂ) :
    L'.weierstrassP z =
      L.weierstrassP z + ∑ t ∈ s, (L.weierstrassP (z - t) - L.weierstrassP t) := by
  have hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ 1 / (z - (l + t)) ^ 2 - 1 / ((l : ℂ) + t) ^ 2)
      (L.weierstrassP (z - t) - L.weierstrassP t) := by
    intro t _
    have h := (L.hasSum_weierstrassP (z - t)).sub (L.hasSum_weierstrassP (-t))
    rw [PeriodPair.weierstrassP_neg] at h
    convert h using 1
    funext l
    have e1 : z - (l + t) = z - t - l := by ring
    have e2 : ((l : ℂ) + t) ^ 2 = (-t - l) ^ 2 := by ring
    rw [e1, e2]
    ring
  exact (L'.hasSum_weierstrassP z).unique
    (has_sum_sum_mem_lem hs (g := fun w ↦ 1 / (z - w) ^ 2 - 1 / w ^ 2)
      (L.hasSum_weierstrassP z) hb)

theorem deriv_sum_mem_lem_6 (hs : IsAbelianHeightsExistsPred136 L L' s) (z : ℂ) :
    L'.derivWeierstrassP z = L.derivWeierstrassP z + ∑ t ∈ s, L.derivWeierstrassP (z - t) := by
  have hb : ∀ t ∈ s, HasSum (fun l : L.lattice ↦ -2 / (z - (l + t)) ^ 3)
      (L.derivWeierstrassP (z - t)) := by
    intro t _
    convert L.hasSum_derivWeierstrassP (z - t) using 1
    funext l
    rw [show z - ((l : ℂ) + t) = z - t - l by ring]
  exact (L'.hasSum_derivWeierstrassP z).unique
    (has_sum_sum_mem_lem hs (g := fun w ↦ -2 / (z - w) ^ 3)
      (L.hasSum_derivWeierstrassP z) hb)

end Corollaries
