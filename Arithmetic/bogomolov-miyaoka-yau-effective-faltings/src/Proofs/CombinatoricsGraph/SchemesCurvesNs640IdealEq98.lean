import Proofs.ArtinGalois.SchemesCurvesNs640ArtinGalois688Part2

noncomputable section

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem ideal_eq_lem_98 {Y : ArtinGaloisNs80 k K} (IsAnalyticDetDerivLePred : ∀ b, Ideal (Y.artin_galois_eq_lem_7100 b)) {R e : ℕ} (g : Fin R → K)
    (a : ∀ b, Fin R → Y.artin_galois_eq_lem_7100 b) (ha : ∀ b l, (a b l : K) = g l / Y.x b ^ e)
    (matrix_eq_zero_lem_168 : ∀ b, IsAnalyticDetDerivLePred b = Ideal.span (Set.range (a b))) (coeff_ne_zero_of_val_lem : ∃ l, g l ≠ 0) :
    ∃ G : CoreArithmeticNs3794 Y, ∀ b, IsAnalyticDetDerivLePred b = Ideal.span (Set.range (G.a b)) := by
  classical
  set S : Finset (Fin R) := Finset.univ.filter (fun l => g l ≠ 0) with hS
  have h_nonempty_hyp_44 : S.Nonempty := by
    obtain ⟨l, hl⟩ := coeff_ne_zero_of_val_lem
    exact ⟨l, by simp [hS, hl]⟩
  obtain ⟨R', hR'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h_nonempty_hyp_44)
  set f := S.orderEmbOfFin hR' with hf
  have artin_galois_exists_lem_314 : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hR' i
  have hfg : ∀ i, g (f i) ≠ 0 := fun i => by
    have := artin_galois_exists_lem_314 i
    simpa [hS] using this
  refine ⟨⟨R', e, fun i => g (f i), hfg, fun b i => a b (f i), fun b i => ha b (f i)⟩,
    fun b => ?_⟩
  rw [matrix_eq_zero_lem_168 b]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : g l = 0
    · have h0 : a b l = 0 := by
        apply Subtype.ext
        rw [ha b l, hl, zero_div]
        rfl
      rw [h0]
      exact Ideal.zero_mem _
    · have h_mem_hyp_2646 : l ∈ Set.range f := by
        rw [hf, Finset.range_orderEmbOfFin]
        simp [hS, hl]
      obtain ⟨i, rfl⟩ := h_mem_hyp_2646
      exact Ideal.subset_span ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨f i, rfl⟩

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
