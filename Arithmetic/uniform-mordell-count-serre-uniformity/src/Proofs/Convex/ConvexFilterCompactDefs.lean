module

public import Proofs.Topology.TendstoNhdsFilterEqZero
import Proofs.Integration.IntegralComplexEventuallyLt
import Proofs.Measure.MeasurableMeasureIntegralDefs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B : Type} [Fintype B] [DecidableEq B]

structure AuxNs6751 (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [h_step_48100 : Fintype A]
  [h_step_42723 : DecidableEq A]
  [h_step_28907 : Fintype C]
  [h_step_1373 : DecidableEq C]
  [h_step_19860 : Fintype J]
  [h_step_6798 : DecidableEq J]
  node : A → B
  pos : A → AuxNs119
  aux_sym_3239 : A → Option C
  aux_sym_1657 : C → B
  aux_sym_4640 : J → A
  fld_1598 : J → C
  aux_sym_6377 : J → AuxNs119
  γ : J → ℝ
  pt : B → Bool

attribute [instance] AuxNs6751.h_step_48100 AuxNs6751.h_step_42723 AuxNs6751.h_step_28907 AuxNs6751.h_step_1373 AuxNs6751.h_step_19860 AuxNs6751.h_step_6798

namespace AuxNs6751
variable (D : AuxNs6751 B)

def aux_sym_31 (b : B) : Set AuxNs119 := aux_sym_278 D.node D.pos b
def auxDef_12353 (j : D.J) : B := D.node (D.aux_sym_4640 j)
def aux_sym_272 (j : D.J) : ℝ := dist (D.pos (D.aux_sym_4640 j)) (D.aux_sym_6377 j)
def sumDef_127 (i : D.C) : ℝ := ∑ j with D.fld_1598 j = i, D.γ j
def aux_sym_6637 (j : D.J) (t : ℝ) : AuxNs119 := AffineMap.lineMap (D.pos (D.aux_sym_4640 j)) (D.aux_sym_6377 j) t
def aux_sym_3301 (t : D.J → ℝ) (b : B) : Set AuxNs119 :=
  D.pos '' {a | D.node a = b ∧ D.aux_sym_3239 a = none} ∪ (fun j => D.aux_sym_6637 j (t j)) '' {j | D.auxDef_12353 j = b}
def aux_sym_5108 (i : D.C) : Set AuxNs119 :=
  D.pos '' {a | D.node a = D.aux_sym_1657 i ∧ D.aux_sym_3239 a ≠ some i} ∪ D.aux_sym_6377 '' {j | D.fld_1598 j = i}
def aux_decl_922 (a : D.A) : Prop := D.aux_sym_3239 a ≠ none ∨ D.pt (D.node a) = true

structure aux_sym_8606 (ε γ₀ : ℝ) : Prop where
  aux_sym_1139 : Function.Surjective D.node
  fld_213 : ∀ a i, D.aux_sym_3239 a = some i → D.node a = D.aux_sym_1657 i
  fld_1352 : ∀ j, D.aux_sym_3239 (D.aux_sym_4640 j) = some (D.fld_1598 j)
  fld_2619 : ∀ i, D.pt (D.aux_sym_1657 i) = false
  aux_sym_1995 : ∀ b, D.pt b = true → aux_sym_8658 (D.aux_sym_31 b) = 0
  aux_sym_9379 : ∀ j, D.aux_sym_6377 j ∈ convexHull ℝ (D.aux_sym_31 (D.auxDef_12353 j))
  aux_sym_8964 : ∀ j, 0 < D.aux_sym_272 j
  fld_1678 : ∀ j, 0 ≤ D.γ j
  fld_521 : ∀ i, γ₀ ≤ D.sumDef_127 i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    aux_sym_8658 (D.aux_sym_31 b) - ∑ j with D.auxDef_12353 j = b, t j * D.γ j ≤ aux_sym_8658 (D.aux_sym_3301 t b)
  rem : ∀ i, aux_sym_8658 (D.aux_sym_5108 i) ≤ aux_sym_8658 (D.aux_sym_31 (D.aux_sym_1657 i)) - D.sumDef_127 i
  small : ∑ i, aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) ≤ ε
  aux_sym_8788 : ∀ b, (∃ a, D.node a = b ∧ D.aux_decl_922 a) ∧ aux_sym_8658 (D.aux_sym_31 b) - ε ≤ aux_sym_8658 (D.pos '' {a | D.node a = b ∧ D.aux_decl_922 a})

end AuxNs6751

section h_step_10614
open AuxNs754
variable {K : B → Set AuxNs119} {ε r γ₀ : ℝ} {P : B → Finset AuxNs119}

private theorem dist_option_iff_of_finset_lem (hC : AuxNs6214 K ε P r γ₀) (V : B → Finset AuxNs119) :
    ∃ aux_sym_3239 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, aux_sym_3239 a = some i ↔ a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i'.2 : AuxNs119) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra aux_sym_8036
      have h_step_54295 := hC.aux_sym_6434 b p' hp' p hp fun hpp => aux_sym_8036 (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : AuxNs119), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem aux_sym_3478 (hC : AuxNs6214 K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset AuxNs119) (aux_sym_8036 : ∀ b, (V b).Nonempty) (h_step_9001 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set AuxNs119) ⊆ K b)
    (h_step_20624 : ∀ b, aux_sym_8658 (K b) - γ₀ ≤ aux_sym_8658 (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : AuxNs6751 B, D.aux_sym_8606 ε γ₀ ∧ ∀ b, D.aux_sym_31 b = V b := by
  classical
  obtain ⟨aux_sym_3239, hcap⟩ := dist_option_iff_of_finset_lem hC V
  let pos : (Σ b, V b) → AuxNs119 := fun a => a.2
  have h_step_23977 : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have h_step_20501 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have h_step_1037 : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (aux_sym_8036 b).choose_spec⟩, rfl⟩
  have h_step_9470 : ∀ (i : Σ b, P b) a, a ∈ aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : AuxNs119) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => aux_exists_lem_129 pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (h_step_1037 b)
  choose x hx using fun i : Σ b, P b => aux_exists_lem_129 pos (Set.toFinite (aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i)) <|
    let ⟨q, hq, h_step_49821⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (h_step_9470 _ _).2 ⟨rfl, h_step_49821⟩⟩
  have hM : AuxNs5590 Sigma.fst pos aux_sym_3239 Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.aux_lem_200 (node := Sigma.fst) (aux_sym_3239 := aux_sym_3239) (aux_sym_1657 := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst aux_sym_3239 Sigma.fst)
  let D : AuxNs6751 B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst aux_sym_3239 Sigma.fst, node := Sigma.fst, pos := pos,
      aux_sym_3239 := aux_sym_3239, aux_sym_1657 := Sigma.fst, aux_sym_4640 := Pair.aux_sym_4640, fld_1598 := Pair.aux_sym_8227, aux_sym_6377 := fun j => pos j.aux_sym_1878,
      γ := fun j => j.aux_sym_257 pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.sumDef_127 i = aux_sym_8658 (D.aux_sym_31 i.1) - aux_sym_8658 (pos '' aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i) := hM.sum_eq_lem_738
  have aux_sym_2202 : ∀ b, (K b).Subsingleton → aux_sym_8658 (D.aux_sym_31 b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := aux_sym_8036 b
    have hsub : (V b : Set AuxNs119).Subsingleton := hb.anti (hVK b)
    exact (congrArg aux_sym_8658 ((h_step_20501 b).trans (hsub.eq_singleton_of_mem hq))).trans (aux_eq_zero_lem_1794 q)
  have h_step_46109 : ∀ b p (hp : p ∈ P b), D.aux_decl_922 ⟨b, p, h_step_9001 b hp⟩ := fun b p hp => Or.inl <| by
    have : aux_sym_3239 ⟨b, p, h_step_9001 b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨h_step_1037, hM.fld_213, Pair.aux_eq_lem_11764, fun i => ?_, fun b hb => aux_sym_2202 b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.aux_le_lem_70, fun i => ?_, fun t _ b => hM.aux_sym_378 t b, fun i => ?_, ?_,
    fun b => ?_⟩, h_step_20501⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.aux_sym_1878, j.aux_mem_lem_2328.1.trans (hM.aux_eq_lem_6781 j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((h_step_9470 _ _).1 j.aux_mem_lem_2328).2 ?_
    exact (show pos j.aux_sym_4640 = pos j.aux_sym_1878 from heq) ▸ ((hcap _ _).1 j.aux_eq_lem_11764).2
  ·
    have h_step_12352 : aux_sym_8658 (pos '' aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i) ≤ aux_sym_8658 (K i.1 \ Metric.ball i.2 r) := by
      refine aux_le_lem_2406 ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((h_step_9470 _ _).1 ha).1 ▸ h_step_23977 a, ((h_step_9470 _ _).1 ha).2⟩
    have hV : aux_sym_8658 (D.aux_sym_31 i.1) = aux_sym_8658 (V i.1) := congrArg aux_sym_8658 (h_step_20501 i.1)
    linarith [hγ i, hC.aux_sym_10411 i.1 i.2 i.2.2, h_step_20624 i.1]
  ·
    have h_step_12352 : D.aux_sym_5108 i = pos '' aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.aux_sym_1878, j.aux_mem_lem_2328, rfl⟩
    rw [h_step_12352, hγ, sub_sub_cancel]
  ·
    have h_step_28355 : ∀ i : Σ b, P b, aux_sym_8658 (pos '' {a | aux_sym_3239 a = some i}) ≤ Real.pi * r := fun i => by
      have h := le_of_dist_lem_14 (K := pos '' {a | aux_sym_3239 a = some i}) (K' := {(i.2 : AuxNs119)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [aux_eq_zero_lem_1794, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => h_step_28355 i).trans ?_
    simpa using hC.small
  ·
    have aux_sym_7917 : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.aux_decl_922 a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := h_step_1037 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [aux_sym_2202 _ hb, aux_le_lem_9185 aux_sym_7917]⟩
    · obtain ⟨⟨p, hp⟩, h_step_27684⟩ := hC.full b hb
      have h1 : aux_sym_8658 (D.aux_sym_31 b) ≤ aux_sym_8658 (K b) := aux_le_lem_2406 ((h_step_20501 b).subset.trans (hVK b)) (hK b)
      have h2 : aux_sym_8658 (P b) ≤ aux_sym_8658 (pos '' {a | a.1 = b ∧ D.aux_decl_922 a}) :=
        aux_le_lem_2406 (fun q hq => ⟨⟨b, q, h_step_9001 b hq⟩, ⟨rfl, h_step_46109 b q hq⟩, rfl⟩) aux_sym_7917
      exact ⟨⟨_, rfl, h_step_46109 b p hp⟩, by linarith⟩

end h_step_10614

theorem finset_subset_of_convex_compact_lem (K : B → Set AuxNs119) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset AuxNs119, (∀ b, (S b : Set AuxNs119) ⊆ K b) →
      ∃ D : AuxNs6751 B, D.aux_sym_8606 ε γ₀ ∧ ∀ b, (S b : Set AuxNs119) ⊆ D.aux_sym_31 b ∧ D.aux_sym_31 b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := AuxNs754.exists_of_compact_lem K hK' hε
  refine ⟨γ₀, hC.fld_329, fun S hS => ?_⟩
  choose V aux_sym_8036 h_step_52900 h_step_9001 hVK h_step_20624 hout using hC.dist_finset_le_of_compact_lem hK' S hS
  obtain ⟨D, hD, h_step_20501⟩ := aux_sym_3478 hC hε (fun b => (hK b).2.1.isBounded) V aux_sym_8036 h_step_9001 hVK h_step_20624 hout
  exact ⟨D, hD, fun b => h_step_20501 b ▸ ⟨coe_subset.2 (h_step_52900 b), hVK b⟩⟩

end aux_sym_4249.AuxNs65
