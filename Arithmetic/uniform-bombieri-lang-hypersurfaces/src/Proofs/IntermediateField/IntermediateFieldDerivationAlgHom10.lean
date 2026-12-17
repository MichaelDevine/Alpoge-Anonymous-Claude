import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff8
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5879.W
open Set IntermediateField aux_sym_9017 AuxNs2186.W
open aux_sym_10583 (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem aux_sym_1669 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : aux_sym_9729 k T A β h) (ε : τ ≃ σ) :
    aux_sym_9729 k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.aux_sym_1508.elim fun D d => ⟨D ∘ ε, of_derivation_lem_76 d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem aux_sym_3374 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem aux_sym_7565 (aux_sym_4050 : finsetDef_265) (aux_sym_5353 : auxDef_4493) (aux_sym_8515 : auxDef_4557) (aux_sym_7649 : aux_sym_9017.auxDef_12162) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (aux_sym_8248 : Transcendental F w) (top : adjoin F {w} = ⊤) (aux_sym_6707 : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (aux_sym_1771 : aux_sym_9729 k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    aux_sym_9729 k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have aux_sym_6643 : w ≠ 0 := fun e => aux_sym_8248 (e ▸ isAlgebraic_zero)
  have aux_sym_8463 : Transcendental F u := by
    rcases aux_sym_6707 with rfl | rfl
    exacts [aux_sym_8248, fun a => aux_sym_8248 (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => aux_sym_8463 (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have h_step_31829 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 aux_sym_1771.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have aux_sym_9946 : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have aux_sym_3185 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have aux_sym_442 : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact aux_sym_9946 _ (aux_sym_1771.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, AuxStruct101 k A c → AuxStruct101 k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (aux_sym_3374 o) fun b q => m _ (aux_sym_9946 b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero h_step_31829 aux_sym_6643, aux_sym_442⟩, fun O o m b => ?_, ?_⟩
  · have aux_sym_3482 : O.valuation w = 1 := aux_sym_10539 (m _ m1) (m _ (aux_sym_9946 _ aux_sym_1771.mem.1)) (by rw [mul_comm]; exact b)
    have h_step_29664 : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (aux_sym_5049 _).1
      (aux_sym_1771.unit (O.comap (algebraMap F K)) (aux_sym_3374 o) (fun c q => m _ (aux_sym_9946 c q)) ((aux_sym_5049 _).2 (aux_sym_10539 (m _ (aux_sym_9946 _ aux_sym_1771.mem.1)) (m _ m1) b)) τ p)
    have aux_sym_7407 : O.valuation u = 1 := by
      rcases aux_sym_6707 with e | e
      · rw [e, aux_sym_3482]
      · rw [e, map_inv₀, aux_sym_3482, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact h_step_29664 τ (.inl p)
    · have h_step_42461 : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (aux_decl_395.1 (h_step_29664 c (.inl (hS c p z)))).2.1
      exact aux_sym_10539 (sub_mem (aux_decl_395.1 aux_sym_7407).2.1 h_step_42461) (m _ (aux_sym_3185 c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact aux_sym_7407)
    · exact h_step_29664 _ (.inr ⟨i, rfl⟩)
    · exact aux_sym_3482
  obtain ⟨D, aux_sym_9992, hD⟩ := aux_sym_1771.aux_sym_1508
  have fg : AuxNs15 k K := AuxNs15.trans aux_sym_9992.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', h_step_34257, -⟩ := (aux_sym_7649 k K fg _ _ (alg_hom_lem_93 aux_sym_9992.tb (aux_lem_4887 aux_sym_8248 top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, AuxStruct101 k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, AuxStruct101 k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have aux_sym_1252 : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have aux_sym_4330 : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β aux_sym_1771.mem.1) r1, r2 c fun _ _ m => m c q, aux_sym_1252 b q]
  have h_step_16535 : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := aux_lem_29753 top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den aux_sym_9992.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (aux_sym_1771.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (AuxStruct101 k A c → AuxStruct101 k A c') ∧ (c = β ∨ c ∈ T → AuxStruct101 k A (c' / c))) →
      AuxStruct101 k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, AuxStruct101 k A' a → AuxStruct101 k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => aux_sym_4050 k K fg _ _ D' h_step_34257 A' (aux_lem_16309 (range_subset_iff.2 aux_sym_442) h_step_34257.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self aux_sym_6643]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => aux_sym_7916 q.1
    obtain ⟨e, he⟩ := aux_sym_1254 δ aux_sym_6643 aux_sym_6707 p1
    refine (aux_sym_5353 k K fg _ A' O δ pa).1 (Algebra.adjoin k s) aux_sym_4330 h_step_16535 (fun x m => ⟨aux_sym_60 o (fun y aux_sym_7479 => ?_) m, aux_sym_472 δ (fun y aux_sym_7479 => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 aux_sym_7479 with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (aux_sym_3185 b q)]
    rcases (hs y).1 aux_sym_7479 with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, aux_sym_1247⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [aux_decl_452 δ (ub b) he aux_sym_1247]
    exact mul_mem (mul_mem (aux_sym_1252 b q) (sub_mem (aux_sym_1252 b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', h_step_34257, fun i => ?_⟩
  have du := h_step_34257.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((aux_sym_9992.aux_sym_363 h_step_34257 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (aux_sym_8515 k F aux_sym_9992.fg _ h D aux_sym_9992 T A β aux_sym_1771).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((aux_sym_9992.aux_sym_363 h_step_34257 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem aux_sym_1776 (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.W.auxDef_13312 := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS aux_sym_3836 j G O o
  obtain ⟨A, β, h, h_step_33549, aux_sym_10271, aux_sym_1771⟩ := aux_sym_3836 (O.comap (algebraMap F K)) (aux_sym_3374 o)
  obtain ⟨a₀, m₀, aux_sym_6281⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have aux_sym_538 : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have aux_sym_8463 : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have h_step_22128 : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, h_step_5050, aux_sym_6707, aux_sym_3521⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, h_step_22128, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, h_step_22128, (one_div u).symm⟩
  have aux_sym_8248 : Transcendental F w := fun a => aux_sym_8463 (by
    rcases aux_sym_6707 with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases aux_sym_6707 with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := aux_sym_1669 (aux_sym_7565 aux_sym_4050 aux_sym_5353 aux_sym_8515 aux_sym_7649 aux_sym_8248 top' aux_sym_6707 (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) aux_sym_1771 hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext aux_sym_538] at c
  obtain ⟨p, aux_sym_1208, q, h_step_3515, e⟩ := aux_sym_3521
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, aux_sym_1208, q, h_step_3515, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (h_step_33549 aux_sym_1771.mem.1), p, aux_sym_1208, q, h_step_3515, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (h_step_33549 r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, h_step_22128, _, .inr (.inl ⟨a, r, (aux_sym_538 a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact h_step_5050
    · exact mul_mem (aux_sym_10271 β aux_sym_1771.mem.1) h_step_5050
    · exact aux_sym_10271 x r
    · beta_reduce
      rw [aux_sym_538, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (aux_sym_6281 a r) zero_le

end AuxNs2186.AuxNs5879.W
