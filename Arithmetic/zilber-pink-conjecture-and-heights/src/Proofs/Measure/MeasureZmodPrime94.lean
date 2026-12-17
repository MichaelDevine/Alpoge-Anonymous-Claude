module
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasurePolyZmodLt2
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.General.Nnreal45

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem of_zmod_lem_66 {y : M.F} (hy : ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    AuxNs5286 (zmodDef_124 B σ) y := by
  intro q hq
  have h_step_19063 := (of_zmod_lem B σ).aux_sym_2786 q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := aux_eq_lem_14929 B ha aux_sym_3145
    refine aux_lem_19767 h_step_19063 ?_ ?_
    · change 0 ≤ aux_sym_6129 y (V B a)
      rw [hV]
      exact aux_le_lem_7823 (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ aux_sym_6129 y (V' B a)
      rw [hV']
      exact aux_le_lem_7823 (hy a ha _).2 (hy a ha _).2
  · exact aux_lem_19767 h_step_19063 (hy b hb t).1 (hy b hb (zmod_aux t)).2

theorem mem_of_zmod_nnreal_lem {b : ℝ → ℝ≥0} (hb : aux_sym_5666 p b) (v : OnePoint (ZMod p)) :
    aux_sym_378 B b v ∈ AuxNs4442 (zmodDef_124 B fun _ => v) :=
  (of_zmod_lem B _).aux_sym_208 (n' := hyp B b (zmod_aux v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem mem_of_zmod_nnreal_lem_2 {a : ℝ → ℝ≥0} (ha : aux_sym_5666 p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ AuxNs4442 (zmodDef_124 B σ) :=
  (of_zmod_lem B σ).aux_sym_208 (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem aux_sym_2044 {a b d c : ℝ → ℝ≥0} (ha : aux_sym_5666 p a) (hb : aux_sym_5666 p b) (hd : aux_sym_5666 p d)
    (hc : aux_sym_5666 p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ y) (v : OnePoint (ZMod p)) :
    (aux_sym_378 B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • aux_sym_378 B a v ⊞₂ β • V B b) ⊞₂ ((aux_sym_378 B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (of_zmod_lem B (fun _ => v)).aux_lem_3518
  have h1 : aux_sym_378 B (ω • a + d) v = ω • aux_sym_378 B a v ⊞₂ aux_sym_378 B d v := by
    show B.F (ω • a + d) (zmodDef_275 v) = ω • B.F a (zmodDef_275 v) ⊞₂ B.F d (zmodDef_275 v)
    rw [B.aux_sym_8892 (ha.smul ω) hd (ne_zero_of_zmod_lem_21 v), B.aux_sym_3689 ha ω (ne_zero_of_zmod_lem_21 v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [aux_eq_lem_6787 B (hb.smul β) hc, eq_of_nnreal_lem_465 B hb β]
  have x1 : ω • aux_sym_378 B a v ∈ AuxNs4442 (zmodDef_124 B fun _ => v) := hC.smul ω _ (mem_of_zmod_nnreal_lem B ha v)
  have aux_sym_9368 : aux_sym_378 B d v ∈ AuxNs4442 (zmodDef_124 B fun _ => v) := mem_of_zmod_nnreal_lem B hd v
  have aux_sym_7014 : β • V B b ∈ AuxNs4442 (zmodDef_124 B fun _ => v) := hC.smul β _ (mem_of_zmod_nnreal_lem_2 B hb _)
  have aux_sym_619 : V B c ∈ AuxNs4442 (zmodDef_124 B fun _ => v) := mem_of_zmod_nnreal_lem_2 B hc _
  rw [h1, h2]
  have h4 : ω • aux_sym_378 B a v ⊞₂ aux_sym_378 B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • aux_sym_378 B a v ⊞₂ β • V B b ⊞₂ (aux_sym_378 B d v ⊞₂ V B c) := by
    rw [hC.aux_lem_58 x1 aux_sym_9368 (hC.box _ aux_sym_7014 _ aux_sym_619), ← hC.aux_lem_58 aux_sym_9368 aux_sym_7014 aux_sym_619, aux_sym_7494 (aux_sym_378 B d v) (β • V B b),
      hC.aux_lem_58 aux_sym_7014 aux_sym_9368 aux_sym_619, ← hC.aux_lem_58 x1 aux_sym_7014 (hC.box _ aux_sym_9368 _ aux_sym_619)]
  rw [h4]
  exact AuxNs4442.aux_lem_58 (hC.box _ x1 _ aux_sym_7014) (AuxNs4442.aux_sym_4773 (hC.box _ aux_sym_9368 _ aux_sym_619)) (of_zmod_lem_66 B hy _)

theorem of_zmod_nnreal_lem_30 {γ d c : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hd : aux_sym_5666 p d) (hc : aux_sym_5666 p c)
    (h_step_20077 : ∀ μ, γ μ * d μ = 0) (h_step_34663 : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ y)
    (v : OnePoint (ZMod p)) : AuxNs11 B γ ((aux_sym_378 B d v ⊞₂ V B c) ⊞₂ y) := by
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have aux_sym_6653 : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_step_20077 μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_step_34663 μ
  refine AuxNs11.box (AuxNs11.box (aux_lem_15040 hd hγ aux_sym_6653 v) ?_) (hy γ hγ)
  rw [(aux_eq_lem_14929 B hc aux_sym_3145).1]
  exact AuxNs11.box (aux_lem_15040 hc hγ hc0 _) (aux_lem_15040 hc hγ hc0 _)

theorem eq_zero_of_zmod_finset_lem_2 (N : Finset (OnePoint (ZMod p))) : aux_sym_3839 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sum_le_lem_209 N _).trans (by simp)) (by positivity)

end aux_sym_9833.Cone.AuxNs4040
