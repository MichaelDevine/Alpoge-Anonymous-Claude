import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_sym_10241 : auxDef_946 := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, submodule_eq_zero_of_nnreal_lem hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, aux_sym_1305, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have aux_sym_5055 : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun aux_sym_1305 ⟨z, hz⟩
  have aux_sym_7998 : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v aux_sym_6589 => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [aux_sym_5055 z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v aux_sym_6589 => by
    obtain ⟨z, hz, e⟩ := dec v aux_sym_6589.1
    rwa [e, LinearMap.mem_ker.1 aux_sym_6589.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, aux_sym_5055 z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ aux_sym_7998, by simp [f1]⟩
  have hU := of_submodule_nnreal_lem hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (hA.degree Ω K x hx W K K).aux_sym_8109 _ f _ hU
  obtain ⟨aux_sym_4257, aux_sym_9620⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 aux_sym_1323 (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have aux_sym_4243 := hM L Ω K t x ht hx B hB M (fun p => (aux_decl_310 (aux_sym_156 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have aux_sym_9945 : ∀ v, v ∈ aux_sym_208 p.1.valuationSubring 1 (G : Set W) ↔ aux_sym_156 p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [aux_iff_lem_47, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * aux_decl_310 (aux_sym_156 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.alg_hom_le_lem _) a, ← aux_eq_lem_10001 (aux_sym_1323.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, aux_sym_6589, rfl, e⟩ := ((hA.norm K W K p.1).linear_map_nnreal_fld_2 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v aux_sym_6589
        exact ⟨z, hz, e' ▸ (aux_sym_9945 v).2 (e.trans_le h)⟩
      · have := aux_le_lem_3150 (ν := aux_sym_156 p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a aux_sym_7998) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, aux_sym_5055 z hz]] at this
        exact this.trans ((aux_sym_9945 _).1 h)
    obtain ⟨a, a0, ha⟩ := aux_ne_zero_lem_556 (aux_sym_1323.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : aux_sym_3292 Ω x => aux_sym_6360 (aux_decl_310 (aux_sym_156 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => aux_sym_6360 (aux_decl_310 (aux_sym_156 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [aux_eq_lem_503]
  rw [e2, (hA.mean Ω K x hx).fld_1035.smul _ _ aux_sym_4257] at aux_sym_4243
  have aux_sym_7858 := (hc.step A w M hS).1.right hB (aux_sym_347 K t)
  rw [map_sub, map_sub] at aux_sym_7858
  rw [ker, e1, aux_sym_9620, aux_sym_6081] at aux_sym_1492
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
