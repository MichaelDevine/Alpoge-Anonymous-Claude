import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq11
import Proofs.MvPolynomial.MvpolyIdealRingHomExists2

set_option autoImplicit false
noncomputable section
open MvPolynomial aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B
open Filter hiding map

namespace aux_sym_7646.C

theorem aux_lem_3322 : AuxStruct259 → ringHomAlgHomDef_46 → auxDef_10461 → auxDef_5359 → eventuallyFilterDef_8 → ringHomDef_42 → ringHomAlgHomComplexDef_4 → numberFieldRingHomDef_8 →
    E.AuxNs416 complexDef_628 := by
  rintro o fb aux_sym_7356 ii cc aux_sym_1771 bi aux_sym_1168 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, evalProdDef_2 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, mvpolyEvalDef_6 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ mvpolyEvalSumDef n d a e G ∧ auxDef_13723 (aux_sym_6188 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have aux_sym_10448 := (o.aux_sym_710 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ aux_sym_10448).2 h2
  have fa : auxDef_2101 n d 0 0 G := ⟨hG, aux_sym_10448, 0, (o.fld_2000 N d ℂ _ G hG n 0 0 0 hN aux_sym_10448).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := aux_sym_4033.aux_sym_7037.aux_sym_2359.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → aux_sym_6188 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O aux_sym_7933 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, aux_sym_7933, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := aux_sym_10357.aux_decl_44 (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := aux_sym_10357.lift (K := K)
  have f₀ := aux_sym_10357.aux_sym_425 o.fld_2736 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.fld_577 N n d K _ G₀ f₀ (aux_sym_10357.aux_sym_297 o.field o.gen φ _ (by rwa [aux_sym_10357.aux_sym_1749, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.fld_2073 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := aux_sym_10357.aux_decl_19 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.aux_sym_7649 ℂ R₂ (o.fld_2073 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (aux_sym_7356 N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top aux_sym_7635 aux_sym_4725 fun O hO => by
    have h := aux_sym_6145 O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ auxDef_3249 (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (aux_sym_1168.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (aux_sym_10091 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) aux_sym_5959
  rw [aux_sym_10357.aux_sym_1749, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨aux_sym_5336, aux_sym_5555⟩, aux_sym_3657⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, aux_sym_3657, _, (aux_sym_1771 _ K ℂ _ E k p z _).2 ⟨τ, rfl, aux_sym_5336 E⟩, aux_sym_5555⟩⟩

end aux_sym_7646.C
