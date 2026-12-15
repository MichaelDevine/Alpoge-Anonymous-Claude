module

public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def artinGaloisDef_1502 (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem artin_galois_eq_lem_8640 {k b : ℕ} (v : Fin k) (i : Fin b) :
    artinGaloisDef_1502 k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [artinGaloisDef_1502]) (Fin.ext (by simp [artinGaloisDef_1502]))

theorem artin_galois_eq_lem_2778 {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    artinGaloisDef_1502 k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [artinGaloisDef_1502]) (Fin.ext (by simp [artinGaloisDef_1502]))

theorem artin_galois_eq_lem_1268 {k b : ℕ} (v : Fin k) (j : Fin b) :
    artinGaloisDef_1502 k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [artinGaloisDef_1502]) (Fin.ext (by simp [artinGaloisDef_1502]))

theorem artin_galois_eq_lem_9676 {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      primeDef_2 h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).convex_measure_eq_lem_4092 ((primeDef_2 h u b).convex_measure_eq_lem_4092 (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (matrixDef_274 L σ) := by
  refine ⟨artinGaloisDef_1502 k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [ArtinGaloisNs1730.galois_card_lt_lem]
  ext x
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948]
  unfold primeDef_2
  constructor
  · intro hx
    rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx
    refine ⟨x ∘ artinGaloisDef_1502 k b, ?_, by ext p; simp⟩
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678]
    refine ⟨?_, ?_, ?_⟩
    · rw [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (artinGaloisDef_1502 k b (Sum.inl (v, i)))
      rw [artin_galois_eq_lem_8640] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
      rintro ⟨v, j⟩
      have hxj := hx (artinGaloisDef_1502 k b (Sum.inr (Sum.inl (v, j))))
      rw [artin_galois_eq_lem_2778] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [artin_galois_eq_lem_2778] using hxj
    · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
    intro p
    rcases hs : (artinGaloisDef_1502 k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = artinGaloisDef_1502 k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = artinGaloisDef_1502 k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, artin_galois_eq_lem_2778]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = artinGaloisDef_1502 k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, artin_galois_eq_lem_1268]
      simp only
      rw [htop v _ (by push_cast; linarith), CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212]
      exact Submodule.mem_top

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756
