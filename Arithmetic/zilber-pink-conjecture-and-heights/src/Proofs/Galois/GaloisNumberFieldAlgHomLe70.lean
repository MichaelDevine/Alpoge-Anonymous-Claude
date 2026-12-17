module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem dist_le_lem_153 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.aux_sym_27 P x) (w.aux_sym_27 P y) ≤ dist x y := by
  unfold aux_sym_27
  split_ifs with hP
  · exact w.aux_lem_20003 _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem AuxNs5963.mono {ω : AuxNs26} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.AuxNs5963 ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.AuxNs5963 ω n a β X x e' τ' ε' := by
  unfold AuxNs5963 AuxNs26.AuxNs6603 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem AuxNs5963.of_dist_lem_15 {ω : AuxNs26} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.AuxNs5963 ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.AuxNs5963 ω n a β X x' (e + r) τ ε := by
  unfold AuxNs5963 AuxNs26.AuxNs6603 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.aux_sym_27 P x') (w.aux_sym_345.aux_decl_194 P n a E)
        ≤ dist (w.aux_sym_27 P x') (w.aux_sym_27 P x) + dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_194 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (dist_le_lem_153 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem AuxStruct96.mono {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.AuxStruct96 ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.AuxStruct96 ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.aux_sym_3123, ζ.fix, fun X hX => ?_, fun X hX => AuxNs5963.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem AuxStruct96.aux_sym_181 {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.AuxStruct96 ω β q n a R B e τ ε) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) : (ζ.Y X).aux_sym_181 = 0 := by
  exact (ζ.aux_sym_3123 X hX).aux_sym_181

theorem AuxStruct96.aux_sym_2841 {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.AuxStruct96 ω β q n a R B e τ ε) : AuxStruct273 ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.aux_sym_3123 E hE⟩

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
