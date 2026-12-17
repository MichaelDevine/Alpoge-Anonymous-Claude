import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409




def auxDef_13163 (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma eventually_filter_lem_6 (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (auxDef_13163 k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma aux_subset_lem_72 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : aux_decl_937 β)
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

theorem aux_lem_8315 : auxDef_11815 := by
  intro _ _ hLE h_step_36402 hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      aux_decl_937 β ∧ ∀ i, ¬ AuxNs314 p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := auxDef_13163
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, h_step_23016⟩ :=
    h_step_36402 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, h_step_51167, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, h_step_33697⟩ := hSp X b Ω q O h_step_23016
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have h_step_42409 : aux_sym_234 q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), algHomDef_4 (p (fac k)) f z := by
    intro f aux_sym_3593
    obtain ⟨z, h_step_27609, hz⟩ := h_step_33697 f ((hS i).2 f aux_sym_3593 y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at h_step_27609
    obtain ⟨M, hM⟩ := (hO w).1 h_step_27609
    filter_upwards [hM, hwv, eventually_filter_lem_6 M] with k h1 h2 h3
    exact ⟨w k, aux_subset_lem_72 (hβ _) h3 h1, h2⟩
  have aux_sym_3246 : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), algHomDef_4 (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := ((h_step_51167 (U i) h_step_42409).and aux_sym_3246).exists
  exact hnb (fac k) i ⟨aux_sym_6640, aux_sym_969⟩

end aux_sym_5167.AuxNs2369.AuxNs409
