module

public import Proofs.General.NnrealEqZero2
public import Proofs.Metric.DistLogNnrealLe13
public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable (w : AuxNs1686)

def finsetDef_127 (Ps : Finset Nat.Primes) (x : Nat.Primes → w.A.M.F) : aux_sym_279.AuxNs3 w.A :=
  ⟨Ps, fun P => (w.A.pl P).aux_sym_344 (x P), fun P => ((w.A.pl P).dist_nnreal_eq_zero_lem (x P) 0).2.1⟩

theorem of_dist_finset_lem_4 {N : ℕ} (hN : 1 ≤ N) (Ps : Finset Nat.Primes) (ν : aux_sym_279.AuxNs3 w.A) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : Nat.Primes → ℝ) (h_step_41078 : ∀ P ∈ Ps, 0 ≤ ϱ P)
    (b y : Fin N → w.A.M.F) (hy : ∀ i, IsRat w.d (y i) R D)
    (hyb : dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ b) ≤ √N * ε')
    (hb : aux_sym_2804 (aux_sym_4518 Finset.univ b) ≤ √N * ζ)
    (x : Nat.Primes → w.A.M.F) (hx0 : ∀ P, (x P).aux_sym_181 = 0)
    (hxb : ∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P)))
    (hxn : ∀ P ∈ Ps, aux_sym_2804 (x P) ≤ 3 * N * ϱ P)
    (h_step_44015 : ∀ P ∈ Ps, dist ((w.A.pl P).aux_sym_344 (x P)) (ν.n P) ≤ ϱ P) :
    let S : ℝ := N * (R + 2)
    let aux_sym_2476 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (N * D + aux_sym_2476) ∧
      dist v (aux_sym_4518 Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.d.aux_sym_7532 ν v ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + aux_sym_2476 := by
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
        Real.log P * (w.A.pl P).b v ((w.A.pl P).aux_sym_344 (x P)) - Real.log P * (w.A.pl P).b v (ν.n P)
          - ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P))
          + 4 * N * δ * (Real.log P * aux_sym_2804 (x P))
        ≤ -(Real.log P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast (P.2.one_lt).le)
      have hlip := dist_le_lem_36 (w.A.pl P) aux_sym_10642 ((w.A.pl P).dist_nnreal_eq_zero_lem (x P) 0).2.1 (ν.aux_sym_10069 P)
      have h_step_2350 := h_step_41078 P hPs
      have hac : (w.A.pl P).b v ((w.A.pl P).aux_sym_344 (x P)) - (w.A.pl P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : aux_sym_2804 v * dist ((w.A.pl P).aux_sym_344 (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul h_step_48820 (h_step_44015 P hPs) dist_nonneg (le_trans (aux_sym_6881 v) h_step_48820)
        linarith
      have aux_sym_3988 : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P)) := by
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
      have h_step_42392 : (w.A.pl P).b v ((w.A.pl P).aux_sym_344 (x P)) - (w.A.pl P).b v (ν.n P)
          - ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P)) + 4 * N * δ * aux_sym_2804 (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl h_step_42392
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [AuxNs273.aux_sym_7532, aux_sym_2836, distSumDef, finsetDef_127] at h1
    rw [AuxNs273.aux_sym_7532, hν]
    have h_step_12727 : ∀ P, dist ((w.A.pl P).aux_sym_344 (x P)) AuxNs423.o = aux_sym_2804 (x P) := fun P => by
      rw [(w.A.pl P).dist_eq_lem_21 (x P), aux_eq_lem_12444 (hx0 P)]
    simp only [h_step_12727] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith

end aux_sym_9833
