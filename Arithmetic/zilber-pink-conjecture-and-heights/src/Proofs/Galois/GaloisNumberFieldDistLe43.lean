module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Galois.GaloisNumberFieldDist21
public import Proofs.Galois.GaloisNumberFieldDist26
public import Proofs.Galois.GaloisNumberFieldNnreal16
public import Proofs.Finset.NnrealFinset20
public import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

open Classical in
theorem log_sum_le_of_dist_lem {aux_sym_9065 : ℝ} {m0 : ℕ} (hL : AuxNs263 h aux_sym_9065 m0) {Γ Δ : Type} {W₀ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    (hW : Loc W₀) (aux_sym_5944 : Loc Z) (aux_sym_1113 : Indep W₀ Z) (ν : h.AuxNs3) {P₁ P₂ : Finset (aux_sym_360 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : aux_sym_360 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.aux_sym_195 p).aux_sym_344 (t p))
    (ht : ∀ p ∈ ν.supp, AuxNs3846 (t p) ∧ AuxNs6591 h (t p) ∧ aux_sym_34 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_step_11022 : F'.aux_sym_181 = 0) (h_step_46755 : AuxNs3846 F')
    (h_step_43216 : aux_sym_34 W₀ F') {Λ : ℝ} (hΛ : aux_sym_2804 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : auxDef_10762 y) (h_step_50982 : dist y ŷ ≤ E)
    (h_step_35770 : AuxNs3846 ŷ) (h_step_22250 : ŷ.aux_sym_181 = 0) (h_step_53462 : aux_sym_34 W₀ ŷ) (hU : h.aux_sym_7532 ν y ≤ U)
    (h_step_34918 : AuxNs3846 S) (hS0 : S.aux_sym_181 = 0) (h_step_18485 : aux_sym_34 Z S)
    (h_step_49188 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ auxDef_10762 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ auxDef_10762 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_step_9480 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logCardDef_9 p * (h.aux_sym_195 p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logCardDef_9 p * (a * (aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * aux_sym_9065 ^ 3 * R * Real.log (100 * aux_sym_9065 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * aux_sym_9065 * (E + κ) * h.distSumDef ν := by
  obtain ⟨g, I₀, J₀, hIJ, h_step_39144, h_step_44086⟩ := AuxNs6234.aux_lem_24768 aux_sym_1113
  have h_step_14260 : ∀ x : h.W.M.F, aux_sym_2804 (g • x) = aux_sym_2804 x := fun x => by
    unfold aux_sym_2804
    conv_lhs => rw [← aux_sym_9332 g]
    exact _root_.dist_smul g x 0
  have aux_sym_8683 : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ auxDef_10762 (g • x) := fun hx =>
    ⟨aux_lem_28318 h hx g, Ext.AuxNs1526.aux_sym_6757 (aux_lem_28318 h hx g).fin⟩
  have aux_sym_2202 : ∀ p ∈ ν.supp, AuxNs3846 (g • t p) ∧ AuxNs6591 h (g • t p) ∧ aux_sym_34 (aux_decl_574 g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (aux_eq_lem_8788 (W := h.W) g hx).symm
  have h_step_49733 : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have h_step_34363 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ auxDef_10762 S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := h_step_49188
    exact ⟨g • S₁, (aux_sym_8683 h1).1, (aux_sym_8683 h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have h_step_11534 : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ auxDef_10762 f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (aux_sym_8683 h1).1, (aux_sym_8683 h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := log_sum_le_of_dist_lem_2 h hL (hW.aux_decl_574 g) (aux_sym_5944.aux_decl_574 g) (aux_sym_1113.aux_decl_574 g) h_step_39144 h_step_44086 hIJ (auxDef_12679 h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) aux_sym_2202 h_step_49733 ((aux_eq_lem_2011 g F').2.trans h_step_11022) (h_step_46755.g g)
    (h_step_43216.smul g) ((h_step_14260 F').trans_le hΛ) (aux_sym_8683 hy).1 (aux_sym_8683 hy).2 ((_root_.dist_smul g y ŷ).trans_le h_step_50982)
    (h_step_35770.g g) ((aux_eq_lem_2011 g ŷ).2.trans h_step_22250) (h_step_53462.smul g) ((aux_eq_lem_5710 h ν t hn g hy.fin).trans_le hU)
    (h_step_34918.g g) ((aux_eq_lem_2011 g S).2.trans hS0) (h_step_18485.smul g) h_step_34363 h_step_11534 hR hB hB₁ hE hκ h_step_9480 hρ
  have e1 : ∀ p ∈ P₁, h.logCardDef_9 p * (h.aux_sym_195 p).b (g • ŷ ⊞₂ g • S) ((auxDef_12679 h ν t g).n p) =
      h.logCardDef_9 p * (h.aux_sym_195 p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← aux_sym_5795]
    show _ * (h.aux_sym_195 p).b (g • (ŷ ⊞₂ S)) ((h.aux_sym_195 p).aux_sym_344 (g • t p)) = _
    rw [aux_eq_lem_9723, hn p hp']
  have e2 : ∀ p ∈ P₂, h.logCardDef_9 p * (a * (aux_sym_6129 (g • ŷ ⊞₂ g • S) (g • F') + aux_sym_2804 (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.logCardDef_9 p * (a * (aux_sym_6129 (ŷ ⊞₂ S) F' + aux_sym_2804 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← aux_sym_5795, aux_sym_5245, h_step_14260]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, aux_eq_lem_3347 h ν t hn g] at key
  exact key

end aux_sym_9833.Field.AuxNs305.AuxNs3481
