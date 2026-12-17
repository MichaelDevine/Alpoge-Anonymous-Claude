module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Galois.GaloisNumberFieldDistLe47
public import Proofs.Measure.MeasureFilterDist28

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def finsetDef_127 (Ps : Finset (aux_sym_360 L)) (x : aux_sym_360 L → w.W.M.F) : w.AuxNs3 :=
  ⟨Ps, fun p => (w.aux_sym_195 p).aux_sym_344 (x p), fun p => ((w.aux_sym_195 p).dist_nnreal_eq_zero_lem (x p) 0).2.1⟩

theorem of_dist_finset_lem_4 {N : ℕ} (hN : 1 ≤ N) (Ps : Finset (aux_sym_360 L)) (ν : w.AuxNs3) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : aux_sym_360 L → ℝ) (h_step_41078 : ∀ p ∈ Ps, 0 ≤ ϱ p)
    (b y : Fin N → w.W.M.F) (hy : ∀ i, w.IsRat (y i) R D)
    (hyb : dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ b) ≤ √N * ε')
    (hb : aux_sym_2804 (aux_sym_4518 Finset.univ b) ≤ √N * ζ)
    (x : aux_sym_360 L → w.W.M.F) (hx0 : ∀ p, AuxNs3846 (x p))
    (hxb : ∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.aux_sym_195 p).b (y i) ((w.aux_sym_195 p).aux_sym_344 (x p)))
    (hxn : ∀ p ∈ Ps, aux_sym_2804 (x p) ≤ 3 * N * ϱ p)
    (h_step_44015 : ∀ p ∈ Ps, dist ((w.aux_sym_195 p).aux_sym_344 (x p)) (ν.n p) ≤ ϱ p) :
    let S : ℝ := N * (R + 2)
    let aux_sym_2476 : ℝ := N * w.aux_sym_9065 * S * Real.log (2 * S / δ)
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (N * D + aux_sym_2476) ∧
      dist v (aux_sym_4518 Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.aux_sym_7532 ν v ≤ N * D - ∑ p ∈ Ps, w.logCardDef_9 p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ p) + aux_sym_2476 := by
  intro S aux_sym_2476
  obtain ⟨v, h_step_51284, h_step_35170, h_step_50115⟩ := dist_log_le_of_finset_lem_2 w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have h_step_49687 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [h_step_49687] using h_step_51284
  · calc dist v (aux_sym_4518 Finset.univ b)
        ≤ dist v (aux_sym_4518 Finset.univ y) + dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add h_step_35170 hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have h_step_48820 : aux_sym_2804 v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (aux_sym_4518 Finset.univ b) + dist (aux_sym_4518 Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (aux_sym_4518 Finset.univ b) ≤ dist v (aux_sym_4518 Finset.univ y) + dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (aux_sym_4518 Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := h_step_50115 (finsetDef_127 w Ps x)
    have aux_sym_10642 : v.aux_sym_181 = 0 := h_step_51284.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have aux_sym_6035 : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        w.logCardDef_9 P * (w.aux_sym_195 P).b v ((w.aux_sym_195 P).aux_sym_344 (x P)) - w.logCardDef_9 P * (w.aux_sym_195 P).b v (ν.n P)
          - ∑ i, w.logCardDef_9 P * (w.aux_sym_195 P).b (y i) ((w.aux_sym_195 P).aux_sym_344 (x P))
          + 4 * N * δ * (w.logCardDef_9 P * aux_sym_2804 (x P))
        ≤ -(w.logCardDef_9 P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ w.logCardDef_9 P := div_nonneg (Real.log_nonneg (by exact_mod_cast (P.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      have hlip := dist_le_lem_36 (w.aux_sym_195 P) aux_sym_10642 ((w.aux_sym_195 P).dist_nnreal_eq_zero_lem (x P) 0).2.1 (ν.aux_sym_10069 P)
      have h_step_2350 := h_step_41078 P hPs
      have hac : (w.aux_sym_195 P).b v ((w.aux_sym_195 P).aux_sym_344 (x P)) - (w.aux_sym_195 P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : aux_sym_2804 v * dist ((w.aux_sym_195 P).aux_sym_344 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul h_step_48820 (h_step_44015 P hPs) dist_nonneg (le_trans (aux_sym_6881 v) h_step_48820)
        linarith
      have aux_sym_3988 : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.aux_sym_195 P).b (y i) ((w.aux_sym_195 P).aux_sym_344 (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * aux_sym_2804 (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg aux_sym_6035 h_step_2350
        nlinarith
      have h_step_42392 : (w.aux_sym_195 P).b v ((w.aux_sym_195 P).aux_sym_344 (x P)) - (w.aux_sym_195 P).b v (ν.n P)
          - ∑ i, (w.aux_sym_195 P).b (y i) ((w.aux_sym_195 P).aux_sym_344 (x P)) + 4 * N * δ * aux_sym_2804 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl h_step_42392
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [AuxStruct6.aux_sym_7532, aux_sym_2836, AuxStruct6.distSumDef, finsetDef_127] at h1
    rw [AuxStruct6.aux_sym_7532, hν]
    have h_step_12727 : ∀ P, dist ((w.aux_sym_195 P).aux_sym_344 (x P)) AuxNs423.o = aux_sym_2804 (x P) := fun P => by
      rw [(w.aux_sym_195 P).dist_eq_lem_21 (x P), aux_eq_lem_12444 (hx0 P).aux_sym_181]
    simp only [h_step_12727] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, w.logCardDef_9 P * (w.aux_sym_195 P).b (y i) ((w.aux_sym_195 P).aux_sym_344 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, w.logCardDef_9 P * (w.aux_sym_195 P).b (y i) ((w.aux_sym_195 P).aux_sym_344 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith


end aux_sym_9833.Field.AuxNs305
