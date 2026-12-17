import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem aux_sym_4069 : auxDef_1847 := by
  intro k hY hH hG L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d hd ι _ s m z s0 hs hz hm
  have aux_sym_6281 := k.aux_sym_5298 hb
  have := hb.aux_lem_595
  obtain ⟨⟨aux_sym_7933, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨u0, u1⟩, ⟨aux_sym_6713, g1⟩, -⟩ := hh n d hd
  have aux_sym_1860 := hI.aux_sym_5632 F _ rfl ι s s0
  obtain ⟨Z₁, aux_sym_7014, h1⟩ := aux_sym_1860.aux_sym_7810 _ _ u0
  obtain ⟨Z₂, aux_sym_619, h2⟩ := aux_sym_1860.aux_sym_7810 _ _ aux_sym_7933
  obtain ⟨Z₃, aux_sym_2634, h3⟩ := aux_sym_1860.aux_sym_7810 _ _ aux_sym_6713
  obtain ⟨h_step_2510, aux_sym_6603, h4⟩ := hm
  obtain ⟨l', l, hl, -⟩ := (hY L Ω F ι s).1 (fun q => ∃ l : ι → L, (∀ z ∈ Z₁ ∪ Z₂ ∪ Z₃ ∪ h_step_2510, l ⬝ᵥ z ≠ 0) ∧ True)
    ⟨Z₁ ∪ Z₂ ∪ Z₃ ∪ h_step_2510, by simp [aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603], fun l hl => ⟨l, hl, trivial⟩⟩
  have aux_sym_2364 := h4 l fun z hz => hl z (by simp [hz])
  generalize hσ : ∑ i, aux_sym_2745 Ω (l i) * s i = σ at aux_sym_2364
  obtain ⟨h_step_6593, -, p1⟩ := h1 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, p2⟩ := h2 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  obtain ⟨-, -, aux_sym_838⟩ := h3 l (fun z hz => hl z (by simp [hz])) σ hσ.symm
  have p0 := aux_sym_1860.fibre
  choose ψ hψ h_step_38366 h_step_32322 using hG L Ω F t hb hg ρ r E η ξ hE n d hd
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 s0
  have fs : ∀ y : aux_sym_9762 Ω F, {n | ∃ i, s i ≠ 0 ∧ y.aux_sym_61 (s i) = n}.Finite := fun y =>
    (Set.finite_range fun i => y.aux_sym_61 (s i)).subset fun _ ⟨i, _, e⟩ => ⟨i, e⟩
  have h_step_33512 : ∀ (y : aux_sym_9762 Ω F) i, y.aux_decl_218 (low s y) (s i) := fun y i => (em _).imp id fun h =>
    csInf_le (fs y).bddBelow ⟨i, h, rfl⟩
  have fin : (Function.support fun y : aux_sym_9762 Ω F => -low s y).Finite := by
    refine (Set.finite_iUnion fun i : {i // s i ≠ 0} => k.aux_sym_5632.fld_2726 Ω F _ i.2).subset fun y hy => ?_
    obtain ⟨i, hi, e⟩ : low s y ∈ {n | ∃ i, s i ≠ 0 ∧ y.aux_sym_61 (s i) = n} := Set.Nonempty.csInf_mem ⟨_, i₀, hi₀, rfl⟩
      (fs y)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, fun h => hy (by simp [← e, h])⟩
  have pos : ∀ y, 0 ≤ (aux_decl_448 Ω σ + aux_sym_6598 Ω s) y := fun y => by
    have : y.aux_decl_218 (low s y) σ := hσ ▸ y.sum_mem_of_finset_lem_38 k.aux_sym_5632.aux_sym_3120 _ _ _ fun i _ => by
      simpa using y.aux_sym_1014 k.aux_sym_5632.aux_sym_7194 (y.aux_sym_1816 k.aux_sym_5632.fld_124 _) (h_step_33512 y i)
    rw [Finsupp.add_apply, aux_sym_171 k.aux_sym_5632.fld_2726 h_step_6593, aux_sym_6598, AuxNs84.aux_eq_lem_7444 _ fin]
    linarith [(y.aux_iff_lem_967 h_step_6593).1 this]
  have dg : ((aux_sym_6598 Ω s).aux_sym_377 : ℝ) = (aux_decl_448 Ω σ + aux_sym_6598 Ω s).sum fun _ c => (c : ℝ) := by
    have : (aux_decl_448 Ω σ + aux_sym_6598 Ω s).aux_sym_377 = (aux_sym_6598 Ω s).aux_sym_377 := by rw [AuxNs84.aux_lem_25787, k.aux_sym_5632.fld_2902 Ω F σ h_step_6593, zero_add]
    rw [← this, AuxNs84.aux_sym_377, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  set A := aux_decl_448 Ω σ + aux_sym_6598 Ω s with hA
  have aux_sym_10448 : ∀ y ∈ A.support, AuxNs46 ((A y : ℝ) • ψ y) := fun y _ =>
    aux_sym_6281.map₂ (fun u _ => (A y : ℝ) * u) _ _ (by simp) (hψ y) (hψ y)
  obtain ⟨s1, s2⟩ := aux_sym_6281.fld_1035.aux_sym_39 aux_sym_6281.both A.support _ aux_sym_10448
  have le := aux_sym_6281.fld_1035.mono aux_sym_6281.both s1 hz fun b => by
    obtain ⟨μ, aux_sym_1323, aux_sym_1492⟩ := aux_sym_2364 b
    rw [sum_aux_3, ← hs, ← hA, Finsupp.sum] at aux_sym_1492
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h_step_32322 y b μ aux_sym_1323) (by exact_mod_cast pos y)).trans aux_sym_1492
  rw [s2, Finset.sum_congr rfl fun y _ => aux_sym_6281.fld_1035.smul _ _ (hψ y)] at le
  have e : 3 * ∑ y ∈ A.support, (A y : ℝ) * aux_sym_181 (ψ y) = 3 * A.sum (fun y c => c * aux_decl_372 L (fun i : d => i.1.s) t y) +
      A.sum (fun y c => c * aux_decl_372 L (fun q : E.l => q.1) t y) - E.k * A.sum (fun _ c => (c : ℝ)) -
        3 * A.sum fun y c => c * aux_decl_372 L (fun i : d => i.1.g.2) t y := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by linear_combination (A y : ℝ) * h_step_38366 y
  rw [u1, AuxNs84.aux_lem_9692] at p1
  rw [l1, AuxNs84.aux_lem_9692] at p2
  rw [g1, AuxNs84.aux_lem_9692] at aux_sym_838
  rw [dg] at p0
  push_cast at p1 p2 aux_sym_838
  simp only [aux_decl_230, aux_sym_9065, aux_sym_10316, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Rat.smul_def]
  push_cast
  linear_combination le - e / 3 + p1 + p2 / 3 - E.k / 3 * p0 - aux_sym_838

end aux_sym_5167.AuxNs6225.AuxNs18
