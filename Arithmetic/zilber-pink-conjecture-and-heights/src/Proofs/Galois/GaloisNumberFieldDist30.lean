module
public import Proofs.Galois.GaloisNumberFieldDist23
public import Proofs.Galois.GaloisNumberFieldDistLe36
public import Proofs.Measure.MeasureFilterDist34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem of_dist_finset_lem_2 (hI : distDef_18 w.toAuxStruct6) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : aux_sym_360 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (aux_sym_360 L))
    (aux_sym_7616 : (aux_sym_1797 → Γ) → w.W.M.F) (h_step_51467 : Eqv aux_sym_7616) (h_step_34274 : ∀ X, AuxNs2909 X → AuxNs3846 (aux_sym_7616 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε' ∧ aux_sym_2804 (aux_sym_10645 y₀) ≤ δ) (hζ : ∀ X, AuxNs2909 X → aux_sym_2804 (aux_sym_7616 X) ≤ ζ)
    (t : aux_sym_360 L → (aux_sym_1797 → Γ × h_step_1941) → w.W.M.F) (ht : ∀ p, AuxStruct273 (t p))
    (htp : ∀ p E, AuxNs2909 E → AuxNs6591 w.toAuxStruct6 (t p E))
    (r : (p : aux_sym_360 L) → (aux_sym_1797 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, AuxNs2909 G → AuxNs3846 (r p G)) (γ ϱ : aux_sym_360 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      γ p ≤ (w.aux_sym_195 p).b (aux_sym_7616 X) ((w.aux_sym_195 p).aux_sym_344 (t p (aux_sym_352 X Rx) ⊞₂ r p G)))
    (h_step_2350 : ∀ p ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ p), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      aux_sym_2804 (t p (aux_sym_352 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ aux_sym_2804 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.AuxNs3) (hν : ν.supp = Ps)
    (h_step_47822 : ∀ p ∈ Ps, ν.n p = (w.aux_sym_195 p).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t p (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    let S : ℝ := N * (R + 2)
    let aux_sym_2476 : ℝ := N * w.aux_sym_9065 * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + aux_sym_2476) ∧
      dist y (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' + 5 * N * δ ∧
      w.aux_sym_7532 ν y ≤ N * D - ∑ p ∈ Ps, w.logCardDef_9 p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + aux_sym_2476 := by
  intro S aux_sym_2476
  obtain ⟨y, x, h_step_41078, hy, -, hyb, hb, hx0, hxb, hxn, h_step_44015⟩ := dist_finset_lem w hI Θ Ps aux_sym_7616 h_step_51467 h_step_34274 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_step_2350 hN aux_sym_2741 h_step_16142 hU I hIn hId ν h_step_47822
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_27875 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have h_step_2798 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have h_step_37110 : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have h_step_38845 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg h_step_27875 hδ.le; linarith
  have h_step_6250 : dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, h_step_2798]; exact hyb
  have h_step_16346 : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.aux_sym_195 p).b (y i) ((w.aux_sym_195 p).aux_sym_344 (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right h_step_38845 (h_step_41078 p hp)
    linarith
  obtain ⟨v, aux_sym_6589, h_step_35170, h_step_50115⟩ := of_dist_finset_lem_4 w hN Ps ν hν hR hδ hδ1 γ ϱ h_step_41078 _ y hy h_step_6250 hb x hx0 h_step_16346 hxn h_step_44015
  refine ⟨v, aux_sym_6589, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, h_step_2798]; ring
    linarith
  · refine h_step_50115.trans ?_
    have h_step_12338 : ∀ p ∈ Ps, w.logCardDef_9 p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.logCardDef_9 p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.logCardDef_9 p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have h_step_19245 := h_step_41078 p hp
      have h_step_11155 : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le h_step_19245
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * h_step_2798
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum h_step_12338
    linarith

end aux_sym_9833.Field.AuxNs305
