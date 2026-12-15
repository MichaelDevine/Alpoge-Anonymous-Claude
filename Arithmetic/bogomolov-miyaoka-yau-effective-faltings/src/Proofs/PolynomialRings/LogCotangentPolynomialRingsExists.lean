module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs394

theorem polynomial_rings_exists_lem_436 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.WittSubspaceNs60 G) (hG' : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.CoreArithmeticNs62 L} {x : Fin (S.r + 1) → L} (hx : η.ConvexMeasureNs74 x)
    (hs : ∀ l, AlgOfSize g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.IsAbelianHeightsEqZeroPred8 o z ∧ (a • η).ConvexMeasureNs74 z ∧ ∀ l, AlgOfSize (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.polynomial_rings_exists_lem_330 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, h_eq_hyp_998, hws⟩ := S.polynomial_rings_exists_lem_570 hG hG' (hS.mono (hG'.core_arithmetic_le_lem_262 _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact h_eq_hyp_998
    · rw [← Function.iterate_add_apply]; exact hG'.core_arithmetic_le_lem_2330 (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.polynomial_rings_exists_lem_668 hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.core_arithmetic_le_lem_2330 (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.polynomial_rings_exists_lem_330 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.core_arithmetic_le_lem_2330 (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end PolynomialRingsNs394

open PolynomialRingsNs394 in
theorem polynomial_rings_eq_lem_4096 : IsPolynomialRingsEqPred204 := by
  intro G G' matrix_eq_zero_lem_168 hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard core_arithmetic_eq_lem_15176 hη
  have hG' : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.artin_galois_iff_lem_510 v).1 core_arithmetic_eq_lem_15176
  have h_abs_hyp_36 : ∀ i, ∃ o z, S.ω.IsAbelianHeightsEqZeroPred8 o z ∧ (a i • η i).ConvexMeasureNs74 z ∧ ∀ l, AlgOfSize (G^[3 * g + 2] g) v (z l) :=
    fun i => polynomial_rings_exists_lem_436 hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using h_abs_hyp_36
  have hM : g ≤ G^[3 * g + 2] g := hG'.core_arithmetic_le_lem_262 _ g
  obtain ⟨o', y, hy', h_step_hyp_38010, core_arithmetic_eq_lem_9086⟩ :=
    S.sum_exists_lem_128 hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', h_step_hyp_38010, fun l => (core_arithmetic_eq_lem_9086 l).mono ?_⟩
  have hn : n ≤ g := by omega
  have core_arithmetic_eq_lem_23628 : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.tensor_liouville_le_lem_8 (by have := hG'.core_arithmetic_le_lem_2840 g; omega) (by have := hG'.artin_galois_le_lem_3310 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up core_arithmetic_eq_lem_23628 (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.core_arithmetic_le_lem_3712 hle).trans (by simpa using matrix_eq_zero_lem_168.2 g)

end Corollaries.LogCotangent
