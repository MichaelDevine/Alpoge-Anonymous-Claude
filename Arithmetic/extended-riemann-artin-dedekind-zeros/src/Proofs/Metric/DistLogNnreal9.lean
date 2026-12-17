module

public import Proofs.General.NnrealEqZero2
public import Proofs.Metric.DistLogNnrealLe13
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Metric.DistLogNnreal7

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable (w : AuxNs1686)

theorem aux_sym_182 (hI : distDef_18 w.A) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : Nat.Primes → Type)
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
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) (ν : aux_sym_279.AuxNs3 w.A) (hν : ν.supp = Ps)
    (h_step_47822 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    let S : ℝ := N * (R + 2)
    let aux_sym_2476 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + aux_sym_2476) ∧
      dist y (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.aux_sym_7532 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + aux_sym_2476 := by
  intro S aux_sym_2476
  obtain ⟨h_step_54534, h_step_21675⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := h_step_21675.aux_lem_24768
  have hU' : AuxNs2909 fun ω i => (aux_decl_574 g (aux_sym_2741 i) ω, aux_decl_574 g (h_step_16142 i) ω) := hU.aux_decl_574 g
  have h_step_53178 : ∀ P ∈ Ps, (AuxNs549.move ν g).n P =
      (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_decl_574 g (aux_sym_2741 i)) (aux_decl_574 g (h_step_16142 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [h_step_47822 P hP, ← ((w.A.aux_eq_lem_8588 P g _ 0 (ν.n P)).1), ← AuxStruct53.aux_eq_lem_22, eq_of_finset_lem_52]
    congr 2
    funext i
    exact (ht P).eqv g _ (h_step_54534 i)
  obtain ⟨y', h_step_51108, h_step_34623, h_step_41342⟩ := of_dist_finset_lem_2 w hI Θ Ps aux_sym_7616 h_step_51467 h_step_34274 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ h_step_2350 hN (fun i => aux_decl_574 g (aux_sym_2741 i)) (fun i => aux_decl_574 g (h_step_16142 i)) hU' I hIn hId (AuxNs549.move ν g) hν h_step_53178
  refine ⟨g⁻¹ • y', IsRat.g w.aux_sym_8186 h_step_51108 g⁻¹, ?_, ?_⟩
  · have hB : g • aux_sym_4518 Finset.univ (fun i => aux_sym_7616 (aux_sym_2741 i)) = aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_decl_574 g (aux_sym_2741 i)) := by
      rw [eq_of_finset_lem_52]
      congr 1
      funext i
      exact h_step_51467 g (aux_sym_2741 i) (aux_sym_3104.mp (h_step_54534 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact h_step_34623
  · have hfin : w.A.AuxNs1526 (g⁻¹ • y') := (IsRat.g w.aux_sym_8186 h_step_51108 g⁻¹).fin
    rw [← AuxNs549.aux_eq_lem_11089 w.d ν g hfin, ← AuxStruct53.aux_eq_lem_22, smul_inv_smul]
    exact h_step_41342

end aux_sym_9833
