import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs




def IsTensorLiouvilleEventuallyPred10 (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma tensor_liouville_eventually_lem_34 (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (IsTensorLiouvilleEventuallyPred10 k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma tensor_liouville_subset_lem_4 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsAbelianHeightsPropPred28 β)
    {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) : β M ⊆ β N := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc
    · exact h0
  have hN : N = M * c.toPNat hc0 := PNat.eq (by rw [PNat.mul_coe]; exact hc)
  rw [hN]
  exact hβ.mono _ _

theorem tensor_liouville_exists_lem_36 : IsCoreArithmeticEqPred2520 := by
  intro _ _ hLE h_le_hyp_10214 hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      IsAbelianHeightsPropPred28 β ∧ ∀ i, ¬ MatrixLinearNs102 p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := IsTensorLiouvilleEventuallyPred10
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, h_mem_hyp_1824⟩ :=
    h_le_hyp_10214 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, h_mem_hyp_3974, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, h_mem_hyp_2612⟩ := hSp X b Ω q O h_mem_hyp_1824
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have h_ideal_mem_hyp_54 : sum_eq_lem_44 q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), Value2 (p (fac k)) f z := by
    intro f artin_galois_exists_lem_314
    obtain ⟨z, h_mem_hyp_2126, hz⟩ := h_mem_hyp_2612 f ((hS i).2 f artin_galois_exists_lem_314 y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at h_mem_hyp_2126
    obtain ⟨M, hM⟩ := (hO w).1 h_mem_hyp_2126
    filter_upwards [hM, hwv, tensor_liouville_eventually_lem_34 M] with k h1 h2 h3
    exact ⟨w k, tensor_liouville_subset_lem_4 (hβ _) h3 h1, h2⟩
  have core_arithmetic_eq_lem_7230 : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), Value2 (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := ((h_mem_hyp_3974 (U i) h_ideal_mem_hyp_54).and core_arithmetic_eq_lem_7230).exists
  exact hnb (fac k) i ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
