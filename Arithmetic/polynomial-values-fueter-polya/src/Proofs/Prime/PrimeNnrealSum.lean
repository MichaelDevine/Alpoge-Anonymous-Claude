import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs4209
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [Fintype Γ]

theorem aux_lem_29612 {x y : (aux_sym_1797 → Γ) → W.M.F} (h : ∀ E, AuxNs2909 E → x E = y E) (hy : AuxStruct273 y) : AuxStruct273 x where
  eqv g E hE := by rw [h E hE, h _ (hE.aux_decl_574 g), hy.eqv g E hE]
  aux_sym_3123 E hE := h E hE ▸ hy.aux_sym_3123 E hE

theorem aux_lem_33379 [AddCommGroup Γ] {x y z : (aux_sym_1797 → Γ) → W.M.F} (h : ∀ E, AuxNs2909 E → x E = y E) (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show AuxNs2909 fun ω => E ω + E' ω from (hE.aux_lem_5600 id).aux_decl_90), h E hE.aux_decl_90, hy E E' hE]

theorem of_nnreal_lem_113 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  aux_sym_3123 E hE := (hx.aux_sym_3123 E hE).smul c

theorem aux_eq_lem_5089 {j : ℕ} (x : aux_sym_6687 W j) : pre 1 x = auxDef_6216 x :=
  funext fun L => by simp only [pre, auxDef_6216, one_smul]

theorem aux_lem_5590 {j : ℕ} (c : ℝ≥0) (x : aux_sym_6687 W j) : pre c (fun E => c • x E) = fun E => c • auxDef_6216 x E :=
  funext fun L => by simp only [pre, auxDef_6216, aux_sym_10020.aux_sym_7451]

theorem aux_eq_lem_15179 {D : AuxNs413 W} {η l : ℝ} (L : AuxNs896 D η l) (i j : ℕ) :
    aux_decl_293 L (i + 1) (j + 1) = auxDef_6216 (aux_decl_293 L i j) := by
  simp only [aux_decl_293]

theorem aux_lem_1715 [NeZero p] [W.IsDense] (h_step_7580 : primeNnrealDef_6) {D : AuxNs413 W} {η l : ℝ} (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l)
    (L : AuxNs896 D η l) : ∀ i j, AuxStruct273 (aux_decl_293 L i j) ∧ Le (aux_decl_293 L i j) (aux_sym_9505 W)
  | 0, j => ⟨(L.good j).aux_sym_2841, (L.good j).aux_sym_10656 aux_sym_5649⟩
  | i + 1, 0 => ⟨(L.good 0).aux_sym_2841, (L.good 0).aux_sym_10656 aux_sym_5649⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := aux_lem_1715 h_step_7580 aux_sym_5649 L i j
    have h := h_step_7580 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [aux_eq_lem_5089, one_smul] at h
    rw [aux_eq_lem_15179]
    exact ⟨h.1, h.2.1⟩

end AuxNs4209

open AuxNs4209 in
theorem aux_lem_15380 (h_step_29799 : AuxNs1983) (h_step_7580 : primeNnrealDef_6)
    (h_step_29817 : primeNnrealDef_4) (h_step_15442 : primeNnrealDef_3) : AuxNs4209 := by
  intro p _ _ W _ n i j l ρ t J η D L hN aux_sym_5649 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, h_step_29799 L hN aux_sym_5649 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (aux_sym_11024 η l) q, h_step_29817 hN.aux_sym_650 hN.sum hq, ?_⟩
    have eq := h_step_15442 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.aux_sym_2841.2.2
    have hu := aux_lem_1715 h_step_7580 aux_sym_5649 L i (j + 1)
    have h := h_step_7580 hm (aux_lem_2224 (hq.aux_sym_2841.2.2.eqv.smul ρ) l)
    refine ⟨aux_lem_29612 eq h.1, aux_lem_33379 eq ?_⟩
    have := h.2.2 _ (of_nnreal_lem_113 hu.1 l) hle
    rwa [aux_lem_5590] at this

end aux_sym_5167.E.AuxNs6906
