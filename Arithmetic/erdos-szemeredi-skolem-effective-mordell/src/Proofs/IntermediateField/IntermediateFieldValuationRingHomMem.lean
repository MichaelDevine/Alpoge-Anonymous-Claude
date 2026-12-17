module
public import Proofs.General.AuxDefs20
public import Proofs.Valuation.ValuationEnnrealNnrealLe
public import Proofs.Valuation.ValuationAlgHomSubfield

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open IntermediateField

private theorem alg_hom_lem_108 {Φ : Type} [Field Φ] [Algebra aux_sym_7787 Φ] {B : Set Φ} {y : Φ} (hy : y ∈ adjoin aux_sym_7787 B) :
    ∃ C : Finset aux_sym_7787, y ∈ Subfield.closure (B ∪ algebraMap aux_sym_7787 Φ '' C) := by
  classical
  have l : ∀ {C D : Finset aux_sym_7787}, C ⊆ D → Subfield.closure (B ∪ algebraMap aux_sym_7787 Φ '' C) ≤
      Subfield.closure (B ∪ algebraMap aux_sym_7787 Φ '' D) := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))
  induction hy using adjoin_induction with
  | mem x h => exact ⟨∅, Subfield.subset_closure (.inl h)⟩
  | algebraMap c => exact ⟨{c}, Subfield.subset_closure (.inr ⟨c, by simp, rfl⟩)⟩
  | add _ _ _ _ p q => exact p.elim fun C p => q.elim fun D q =>
      ⟨C ∪ D, add_mem (l Finset.subset_union_left p) (l Finset.subset_union_right q)⟩
  | inv _ _ p => exact p.imp fun _ => inv_mem
  | mul _ _ _ _ p q => exact p.elim fun C p => q.elim fun D q =>
      ⟨C ∪ D, mul_mem (l Finset.subset_union_left p) (l Finset.subset_union_right q)⟩

public theorem aux_lem_5174 : auxDef_5132 := by
  classical
  intro K₀ hP hT hC hL hV hN F _ _ G s g φ x v v' inv fin ⟨T, c⟩ ⟨T', c'⟩
  obtain ⟨S, top, hφ, hx⟩ : ∃ S : Finset F, adjoin aux_sym_7787 (S : Set F) = ⊤ ∧ φ ∈ S ∧ ∀ i, x i ∈ S := by
    have := inv.1.2
    obtain ⟨y, hy⟩ := Field.exists_primitive_element (adjoin aux_sym_7787 (Set.range x)) F
    refine ⟨insert φ (insert y (Finset.univ.image x)), eq_top_iff.2 ?_, by simp, by simp⟩
    rw [← restrictScalars_top (K := aux_sym_7787) (F := adjoin aux_sym_7787 (Set.range x)), ← hy, adjoin_adjoin_left]
    exact adjoin.mono _ _ _ (by rintro _ (⟨i, rfl⟩ | rfl) <;> simp)
  obtain ⟨Φ, _, _, i₁, i₂, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨d, gen⟩ := ((hP F F).2 Φ i₁ i₂).2.1.1 p
  obtain ⟨μ, hμ, -⟩ := G.add i₁ i₂ d
  have aux_sym_10436 : adjoin aux_sym_7787 (i₁ '' S ∪ i₂ '' S) = ⊤ := by
    rw [adjoin_union, ← adjoin_map, ← adjoin_map, top, ← gen, adjoin_union, ← AlgHom.fieldRange_eq_map,
      ← AlgHom.fieldRange_eq_map, ← AlgHom.coe_fieldRange, ← AlgHom.coe_fieldRange, adjoin_self, adjoin_self]
  choose C hC' using fun y => alg_hom_lem_108 (show μ y ∈ _ from aux_sym_10436 ▸ mem_top)
  obtain ⟨L, π, full, hπ, sub, l₁, l₂⟩ := hV F s v v' S (S.biUnion C) c.place c'.place
  set K := Subfield.closure ((S : Set F) ∪ algebraMap aux_sym_7787 F '' L) with hK
  have hS : (S : Set F) ⊆ K := fun y h => Subfield.subset_closure (.inl h)
  have hL' : ∀ c ∈ L, algebraMap aux_sym_7787 F c ∈ K := fun c h => Subfield.subset_closure (.inr ⟨c, h, rfl⟩)
  have aux_sym_10975 : ∀ {u : Valuation F ℝ≥0} {T : Fin g → F}, ValuationNnrealStruct s u T → ∃ t, valuationNnrealDef_17 s u (aux_sym_198 aux_sym_7787 φ x) t :=
    fun h => (((K₀.aux_sym_7109 aux_sym_7787 F g _).2.2 h.frame.basis).1 _).exists.elim fun ψ e =>
      ⟨_, h.place, _, ψ, h.frame, e, rfl⟩
  choose! N norm using fun (u : Valuation F ℝ≥0) (h : ∃ t, valuationNnrealDef_17 s u (aux_sym_198 aux_sym_7787 φ x) t) => h
  refine ⟨{u | (∃ t, valuationNnrealDef_17 s u (aux_sym_198 aux_sym_7787 φ x) t) ∧ AuxNs2493 s u K π}, N, ⟨aux_sym_10975 c, l₁⟩, ⟨aux_sym_10975 c', l₂⟩,
    fun y hy => norm y hy.1, ?_, fun Ψ _ _ a b e q he w hw f ha hb => ⟨?_, ?_⟩⟩
  · have pos : 0 < s.v π := pos_iff_ne_zero.2 ((map_ne_zero s.v).2 l₁.2.1)
    have aux_sym_9569 : ∀ u, (∃ t, valuationNnrealDef_17 s u (aux_sym_198 aux_sym_7787 φ x) t) ∧ AuxNs2493 s u K π → ∃ n : ℤ, N u = s.v π ^ n := fun u hu =>
      hN F s u g φ x L K π _ full hπ hL' hu.2 (eq_top_iff.2 (top ▸ adjoin.mono _ _ _ hS)) (hS hφ) (fun i => hS (hx i))
        inv.1 inv.2.1 (norm u hu.1)
    obtain ⟨n, ⟨z, hz, e⟩, min⟩ := Int.exists_least_of_bdd (P := fun n => ∃ u,
      ((∃ t, valuationNnrealDef_17 s u (aux_sym_198 aux_sym_7787 φ x) t) ∧ AuxNs2493 s u K π) ∧ N u = s.v π ^ n) (by
        lift valuationEnnrealNnrealDef s φ x to ℝ≥0 using fin.ne with B hB
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ pos).2 l₁.2.2.1)
        refine ⟨-k, fun n ⟨u, hu, e⟩ => (zpow_le_zpow_iff_right_of_lt_one₀ pos l₁.2.2.1).1 ?_⟩
        rw [← e, zpow_neg, zpow_natCast, ← inv_pow]
        exact (ENNReal.coe_le_coe.1 ((ennreal_nnreal_le_of_valuation_lem (norm u hu.1)).trans hB.ge)).trans hk.le)
      ((aux_sym_9569 v ⟨aux_sym_10975 c, l₁⟩).imp fun n e => ⟨v, ⟨aux_sym_10975 c, l₁⟩, e⟩)
    refine ⟨z, hz, fun y hy => ?_⟩
    obtain ⟨m, e'⟩ := aux_sym_9569 y hy
    rw [e, e']
    exact (zpow_le_zpow_iff_right_of_lt_one₀ pos l₁.2.2.1).2 (min m ⟨y, hy, e'⟩)
  · obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Ψ a b (AlgHom.id _ _) inv.1 q
    rw [G.injective _ e (e'.trans he.symm)] at p'
    exact (hC F Ψ a b e s w g φ x _ _ q p' inv.1 inv.2.1 (inv.2.2 Ψ a b e q he) hw f (norm _ ha.1) (norm _ hb.1)).imp
      fun _ h => h.1
  · obtain ⟨l, rfl, rfl⟩ := ((hP F F).2 Ψ a b).2.2 Φ i₁ i₂ p (((hP F F).2 Ψ a b).2.1.1 q).1
    obtain rfl : l.comp μ = e := G.injective _ _ (by rw [he, ← G.map_pt, ← G.map_pt, ← G.map_pt, hμ, map_add])
    have lv := (hL F F Ψ _ _ s w (aux_lem_26304 hw) L K K π π f full hπ hL' hL' ha.2 hb.2).1
    generalize hK' : Subfield.closure (l.comp i₁ '' K ∪ l.comp i₂ '' K) = K' at lv
    have aux_sym_2745 : ∀ c ∈ L, algebraMap aux_sym_7787 Ψ c ∈ K' := fun c h =>
      hK' ▸ Subfield.subset_closure (.inl ⟨_, hL' c h, AlgHom.commutes _ c⟩)
    have le : K ≤ K'.comap (l.comp μ : F →+* Ψ) := Subfield.closure_le.2 (by
      rintro y (h | ⟨c, h, rfl⟩)
      · refine (Subfield.closure_le (t := K'.comap (l : Φ →+* Ψ))).2 ?_ (hC' y)
        rintro _ ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨c, hc, rfl⟩)
        · exact hK' ▸ Subfield.subset_closure (.inl ⟨z, hS hz, rfl⟩)
        · exact hK' ▸ Subfield.subset_closure (.inr ⟨z, hS hz, rfl⟩)
        · exact show l _ ∈ K' from l.commutes c ▸ aux_sym_2745 c (sub (Finset.mem_biUnion.2 ⟨y, h, hc⟩))
      · exact show l.comp μ _ ∈ K' from (l.comp μ).commutes c ▸ aux_sym_2745 c h)
    exact ⟨hL' π hπ, lv.2.1, lv.2.2.1, fun y hy y₀ => lv.2.2.2 _ (le hy) (by simpa using y₀)⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
