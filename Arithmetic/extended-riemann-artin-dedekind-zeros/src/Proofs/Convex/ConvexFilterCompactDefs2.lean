module

public import Proofs.Topology.TendstoNhdsFilterEqZero2
import Proofs.Integration.IntegralComplexTendstoLt
import Proofs.Measure.MeasurableMeasureIntegralDefs10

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
  aux_sym_8788 : ∀ b, (∃ a, D.node a = b ∧ D.aux_decl_922 a) ∧
    aux_sym_8658 (D.aux_sym_31 b) - ε ≤ aux_sym_8658 (D.pos '' {a | D.node a = b ∧ D.aux_decl_922 a})

end AuxNs6751

section h_step_10614
open AuxNs754
variable {K : B → Set AuxNs119} {ε r γ₀ : ℝ} {P : B → Finset AuxNs119}

private theorem dist_option_iff_of_finset_lem (hC : AuxNs6214 K ε P r γ₀) (V : B → Finset AuxNs119) :
    ∃ aux_sym_3239 : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, aux_sym_3239 a = some i ↔ a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r →
      a.1 = i'.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i'.2 : AuxNs119) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra aux_sym_8036
    have hpq : p ≠ q := fun e => aux_sym_8036 (by subst e; rfl)
    linarith [hC.aux_sym_6434 _ p hp q hq hpq, dist_triangle_left p q (v : AuxNs119)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : AuxNs119) ∈ Metric.ball (i.2 : AuxNs119) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem aux_sym_3478 (hC : AuxNs6214 K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset AuxNs119) (aux_sym_8036 : ∀ b, (V b).Nonempty)
    (h_step_9001 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set AuxNs119) ⊆ K b)
    (h_step_20624 : ∀ b, aux_sym_8658 (K b) - γ₀ ≤ aux_sym_8658 (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : AuxNs6751 B, D.aux_sym_8606 ε γ₀ ∧ ∀ b, D.aux_sym_31 b = V b := by
  classical
  obtain ⟨aux_sym_3239, hcap⟩ := dist_option_iff_of_finset_lem hC V
  let pos : (Σ b, V b) → AuxNs119 := fun a => a.2
  have h_step_20501 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, aux_sym_6589⟩, rfl, rfl⟩
    exact aux_sym_6589
  have aux_sym_7917 : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have aux_sym_10268 : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, aux_sym_6589⟩ := aux_sym_8036 b; ⟨⟨b, v, aux_sym_6589⟩, rfl⟩
  have h_step_46109 : ∀ b, ∀ p (hp : p ∈ P b), aux_sym_3239 ⟨b, p, h_step_9001 b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have h_step_25638 : ∀ i : Σ b, P b, (aux_sym_9187 Sigma.fst aux_sym_3239 Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => aux_exists_lem_129 pos (Set.toFinite _) (aux_sym_10268 b)
  choose x hx using fun i => aux_exists_lem_129 pos (Set.toFinite _) (h_step_25638 i)
  have hM : AuxNs5590 Sigma.fst pos aux_sym_3239 Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) aux_sym_3239 Sigma.fst) :=
    @Fintype.ofFinite _ Pair.aux_lem_200
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) aux_sym_3239 Sigma.fst,
      node := Sigma.fst, pos := pos, aux_sym_3239 := aux_sym_3239, aux_sym_1657 := Sigma.fst, aux_sym_4640 := Pair.aux_sym_4640,
      fld_1598 := Pair.aux_sym_8227, aux_sym_6377 := fun j => pos j.aux_sym_1878, γ := fun j => j.aux_sym_257 pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => aux_sym_10268 b, fun a i h => ((hcap a i).1 h).1, fun j => j.aux_eq_lem_11764, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.aux_sym_1878, j.aux_mem_lem_2328.1.trans (hM.aux_eq_lem_6781 j).symm, rfl⟩, fun j => ?_,
      fun j => hM.aux_le_lem_70 j, fun i => ?_, fun t _ b => hM.aux_sym_378 t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => h_step_20501 b⟩
  · obtain ⟨v, aux_sym_6589⟩ := aux_sym_8036 b
    dsimp only [AuxNs6751.aux_sym_31, aux_sym_278]
    rw [h_step_20501, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem aux_sym_6589, aux_eq_zero_lem_1794]
  · refine dist_pos.2 fun he => j.aux_mem_lem_2328.2 ((hcap _ _).2 ⟨j.aux_mem_lem_2328.1, ?_⟩)
    rw [← show (j.aux_sym_4640.2 : AuxNs119) = j.aux_sym_1878.2 from he]
    exact ((hcap _ _).1 j.aux_eq_lem_11764).2
  · dsimp only [AuxNs6751.sumDef_127]
    rw [hM.sum_eq_lem_738 i, h_step_20501]
    refine le_trans ?_ (sub_le_sub_left (aux_le_lem_2406 ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : AuxNs119) r)))) _)
    · linarith [h_step_20624 i.1, hC.aux_sym_10411 i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, aux_sym_6589⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ aux_sym_6589, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [AuxNs6751.aux_sym_5108, AuxNs6751.aux_sym_31, AuxNs6751.sumDef_127, aux_sym_278]
    rw [hM.sum_eq_lem_738 i, sub_sub_cancel]
    refine (congrArg aux_sym_8658 (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.aux_sym_1878, j.aux_mem_lem_2328, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (le_of_dist_lem_14 (Bornology.isBounded_singleton (x := (i.2 : AuxNs119))) hC.r_pos.le
        ?_).trans (by rw [aux_eq_zero_lem_1794, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [AuxNs6751.aux_sym_31, aux_sym_278]
    rw [h_step_20501]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := aux_sym_10268 b
      obtain ⟨v, aux_sym_6589⟩ := aux_sym_8036 b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem aux_sym_6589, aux_eq_zero_lem_1794]
      exact le_trans (by linarith) (aux_le_lem_9185 (aux_sym_7917 _))
    · obtain ⟨⟨p, hp⟩, h_step_27684⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, h_step_9001 b hp⟩, rfl, Or.inl (h_step_46109 b p hp)⟩,
        le_trans ?_ (aux_le_lem_2406 (K := P b) (fun q hq => ?_) (aux_sym_7917 _))⟩
      · linarith [aux_le_lem_2406 (hVK b) (hK b)]
      · exact ⟨⟨b, q, h_step_9001 b hq⟩, ⟨rfl, Or.inl (h_step_46109 b q hq)⟩, rfl⟩

end h_step_10614

theorem finset_subset_of_convex_compact_lem (K : B → Set AuxNs119)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset AuxNs119, (∀ b, (S b : Set AuxNs119) ⊆ K b) →
      ∃ D : AuxNs6751 B, D.aux_sym_8606 ε γ₀ ∧ ∀ b, (S b : Set AuxNs119) ⊆ D.aux_sym_31 b ∧ D.aux_sym_31 b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := AuxNs754.exists_of_compact_lem K hK' hε
  refine ⟨γ₀, hC.fld_329, fun S hS => ?_⟩
  choose V aux_sym_8036 h_step_52900 h_step_9001 hVK h_step_20624 hout using hC.dist_finset_le_of_compact_lem hK' S hS
  obtain ⟨D, hD, aux_sym_6589⟩ :=
    aux_sym_3478 hC hε (fun b => (hK b).2.1.isBounded) V aux_sym_8036 h_step_9001 hVK h_step_20624 hout
  exact ⟨D, hD, fun b => by rw [aux_sym_6589]; exact ⟨Finset.coe_subset.2 (h_step_52900 b), hVK b⟩⟩

end aux_sym_4249.AuxNs65
