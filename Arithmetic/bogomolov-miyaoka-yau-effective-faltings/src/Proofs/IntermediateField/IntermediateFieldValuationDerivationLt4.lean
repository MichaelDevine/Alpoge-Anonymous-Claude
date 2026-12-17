import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem lt_of_ring_hom_alg_hom_lem (hb : AuxNs2722 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem eq_of_poly_ring_hom_lem_7 (hK : ValuationPolyMatrixStruct L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    aux_sym_10007 b (p.map γ) = aux_sym_10007 b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.aux_sym_6565 (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.aux_sym_6565 p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem lt_of_poly_ring_hom_lem (hb : AuxNs2722 L b) (hK : ValuationPolyMatrixStruct L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : aux_sym_10007 b p ≤ 1) :
    aux_sym_10007 b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.aux_sym_6565 (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact lt_of_ring_hom_alg_hom_lem hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem ring_hom_aeval_eq_of_poly_lem (C : AuxNs409 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.aux_sym_1933, C.fix]

theorem alg_hom_eq_lem_244 (C : AuxNs409 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem aux_lem_719
    (h_step_20175 : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → aux_sym_3292 L t → Prop), (∀ j, AuxNs1717 (p j)) → AuxNs1717 fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := h_step_20175 _ _ (h 0) (aux_lem_719 h_step_20175 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem lt_of_valuation_poly_lem_2 {b : Valuation Ω ℝ≥0} (hb : AuxNs2722 L b) (hK : ValuationPolyMatrixStruct L b) (C : AuxNs409 L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = aux_sym_10007 b p) {c : F} {p q : Polynomial Ω} (hq : aux_sym_10007 b q = 1) (hp : aux_sym_10007 b p ≤ 1)
    (h_step_9736 : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := alg_hom_eq_lem_244 C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← ring_hom_aeval_eq_of_poly_lem, ← ring_hom_aeval_eq_of_poly_lem, ← map_mul, h_step_9736]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, eq_of_poly_ring_hom_lem_7 hK _ hγ', hq]
  have h_step_43467 : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, eq_of_poly_ring_hom_lem_7 hK _ hγ'] at h1
    rw [h1]
    exact hp
  have aux_sym_8526 : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - h_step_9736
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [aux_sym_8526]
    apply w.map_sub_lt
    · rw [hw]
      exact lt_of_poly_ring_hom_lem hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) h_step_43467)
        (lt_of_poly_ring_hom_lem hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem aux_lem_13737 : auxDef_11664 := by
  intro hC hA hPL h_step_15831 h_step_52494 h_step_19932 h_step_52900 h_step_14152 hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.aux_sym_5160 Ω F C.X.x hnc).1
  have : CharZero Ω := AuxNs699.fld_2218 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have aux_sym_6778 : Transcendental Ω C.X.x := of_alg_hom_lem_203 hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose aux_sym_7762 h_step_13391 using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := aux_lem_719 hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b → ∀ a ∈ (aux_sym_7762 i).1, γ a = a) ∧
      (∀ w, AuxNs4021 b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, AuxNs4021 b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (aux_sym_7762 i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have h_step_35645 : AuxNs2722 L b.1 := h_step_52900 L Ω t ht b
  have hK : ValuationPolyMatrixStruct L b.1 := hPL L Ω b.1 h_step_35645
  obtain ⟨n, v, -, aux_sym_6589⟩ := h_step_52494 L Ω F b.1 h_step_35645 C.X.x aux_sym_6778 hfd
  obtain ⟨j, rfl⟩ := (aux_sym_6589 w).1 hw
  have h_step_6200 : ∀ j', AuxNs4021 b.1 (v j') C.X.x := fun j' => (aux_sym_6589 (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (h_step_19932 L Ω F b.1 h_step_35645 C.X.x (Fin (n + 1)) v aux_sym_6589 (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (h_step_6200 j')) ((H' i).2.2 _ (h_step_6200 j'))) j).1
  have aux_sym_4200 : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have h_step_11460 := h_step_15831 L Ω F b.1 h_step_35645 (v j) C.X.x hw
  rw [aux_sym_4200, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, h_step_13391 i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := h_step_11460.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : aux_sym_10007 b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (lt_of_valuation_poly_lem_2 h_step_35645 hK C γ hγ h_step_11460.1 hq hp (hpq ()).2)

end aux_sym_5167.AuxNs6291.AuxNs6813
