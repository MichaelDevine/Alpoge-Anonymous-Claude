module

public import Proofs.Metric.DistLogNnreal10
public import Proofs.Metric.DistNnrealFinsetEqZero2
public import Proofs.Measure.MeasureFilterDist34

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable (w : AuxNs1686)

theorem of_dist_finset_lem_2 (hI : distDef_18 w.A) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (aux_sym_7616 : (aux_sym_1797 → Γ) → w.A.M.F) (h_step_51467 : Eqv aux_sym_7616) (h_step_34274 : ∀ X, AuxNs2909 X → (aux_sym_7616 X).aux_sym_181 = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε') (hζ : ∀ X, AuxNs2909 X → aux_sym_2804 (aux_sym_7616 X) ≤ ζ)
    (t : Nat.Primes → (aux_sym_1797 → Γ × h_step_1941) → w.A.M.F) (ht : ∀ P, AuxStruct273 (t P))
    (htp : ∀ P E, AuxNs2909 E → AuxNs6591 w.A (t P E))
    (r : (P : Nat.Primes) → (aux_sym_1797 → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, AuxNs2909 G → (r P G).aux_sym_181 = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ P), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      γ P ≤ (w.A.pl P).b (aux_sym_7616 X) ((w.A.pl P).aux_sym_344 (t P (aux_sym_352 X Rx) ⊞₂ r P G)))
    (h_step_2350 : ∀ P ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ P), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      aux_sym_2804 (t P (aux_sym_352 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ aux_sym_2804 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : aux_sym_279.AuxNs3 w.A) (hν : ν.supp = Ps)
    (h_step_47822 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    let S : ℝ := N * (R + 2)
    let aux_sym_2476 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + aux_sym_2476) ∧
      dist y (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.aux_sym_7532 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + aux_sym_2476 := by
  obtain ⟨y, x, h_step_41078, hy, hyb, hb, hx0, hxb, hxn, h_step_44015⟩ := dist_finset_lem w hI Θ Ps aux_sym_7616 h_step_51467 h_step_34274 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_step_2350 hN aux_sym_2741 h_step_16142 hU I hIn hId ν h_step_47822
  exact of_dist_finset_lem_4 w hN Ps ν hν hR hδ hδ1 γ ϱ h_step_41078 _ y hy hyb hb x hx0 hxb hxn h_step_44015

end aux_sym_9833
