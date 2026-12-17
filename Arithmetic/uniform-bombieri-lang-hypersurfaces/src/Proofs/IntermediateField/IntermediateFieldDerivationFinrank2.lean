import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule5
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly68
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq20
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs4357
open IntermediateField GT aux_sym_10583 Submodule Set Filter
open AuxNs5267.aux_sym_2504 (aux_sym_2504 AuxNs720 aux_sym_8188 aux_sym_5292 aux_sym_4713 aux_sym_9773 aux_sym_2528)
open AuxNs5267.aux_sym_9203 (aux_sym_7723 aux_sym_7879 aux_sym_22 aux_sym_6199 aux_sym_6815)
open AuxNs5267.aux_sym_9203.aux_sym_10644 (aux_eq_lem_8291 alg_hom_eq_lem_114)
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_5923 {K : Type} [Field K] [Algebra aux_sym_7787 K] (h : AuxNs15 aux_sym_7787 K) : aux_sym_7723 aux_sym_7787 K :=
  { aux_sym_7755 aux_sym_7787 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem aux_sym_53 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : AuxStruct153 z D) : aux_sym_2504 z D := ⟨h.dual, h.tb.1, h.fin, h.aux_decl_321⟩

theorem aux_sym_1297 (fix : aux_sym_9017.auxDef_10392) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : aux_sym_9017.finrankSubmoduleAlgHomDef_3 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_54887 ht hD _ _ W hW m hm N ρ E V K D' h' aux_sym_3082 lt aux_sym_6202 ch aux_sym_9845 ld
  have := aux_sym_5923 h_step_54887
  have := aux_sym_5923 h'.fg
  obtain ⟨D₀, h₀⟩ := (aux_sym_7649 aux_sym_7787 Ω h_step_54887 τ t ht).1.exists
  have := Module.Finite.iff_fg.2 aux_sym_3082
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold aux_sym_5268 aux_sym_9184 at ld
  unfold AuxNs2883 aux_sym_9184 at aux_sym_9845
  unfold aux_sym_9184
  filter_upwards [aux_sym_9845, ld, (aux_sym_6199 W hW aux_sym_7787 Ω).1, (aux_sym_6199 W hW aux_sym_7787 R).1, AuxNs5267.aux_sym_9203.aux_sym_3759.prime_eventually_lem, (aux_sym_6815 W hW Ω R).2 τ t D₀ (aux_sym_53 h₀),
    (aux_sym_6815 W hW R R).2 _ _ D' (aux_sym_53 h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop),
    (aux_sym_6199 W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 aux_sym_9003 aux_sym_6212 pp aux_sym_5336 aux_sym_5555 aux_sym_7269 aux_sym_5862 _ C j J hC hp aux_sym_5952
  replace c1 := c1 C j J hC hp aux_sym_5952
  replace c2 := c2 C j J hC hp aux_sym_5952
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨E₀, f₀, -⟩ := aux_sym_5336
  obtain ⟨Δ, f, hΔ⟩ := aux_sym_5555
  have : IsScalarTower (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := AuxNs5267.aux_sym_9203.aux_sym_3759.aux_lem_27184 _ c
    rw [← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← alg_hom_eq_lem_114, ← IsScalarTower.algebraMap_apply]
  have aux_sym_3994 : aux_sym_4713 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) ∘ aux_sym_4713 (W Ω p) ∘ t) (aux_sym_4713 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact alg_hom_eq_lem_114 _
    · rfl
  rw [aux_sym_3994] at f hC
  have aux_sym_10544 : aux_sym_2528 (W Ω p) (W R p) V = span _ (range (aux_sym_4713 (W R p) ∘ g)) :=
    (congrArg (aux_sym_2528 (W Ω p) (W R p)) hg.symm).trans (aux_sym_5862.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have aux_sym_9404 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → aux_sym_4713 _ a * aux_sym_4713 _ b ∈ aux_sym_2528 (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, aux_eq_lem_8291 p q⟩
  refine fix p (aux_sym_5292 (W aux_sym_7787 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (aux_sym_2528 _ _ E) (aux_sym_2528 _ _ V) (fun i => aux_sym_2528 _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono aux_sym_6202)) (fun i hi v aux_sym_6589 η hη => ?_) c1 c2
  · rw [aux_sym_10544]
    exact fg_span (finite_range _)
  · rw [aux_sym_10544]
    exact ((finrank_range_le_card (aux_sym_4713 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((aux_sym_6199 W hW Ω R).2.1 p _ _).1 aux_sym_6589
    obtain ⟨η, e1, e2, rfl⟩ := ((aux_sym_6199 W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨aux_sym_9404 v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨aux_sym_9404 (hΔ _ v v2).1 e2 (a2 a).1, aux_sym_9404 v2 (hΔ _ η e2).1 (a2 a).2⟩

end aux_sym_9017.AuxNs4357
