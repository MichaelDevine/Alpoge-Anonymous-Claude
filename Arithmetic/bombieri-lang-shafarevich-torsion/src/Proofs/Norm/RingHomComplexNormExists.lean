import Proofs.Topology.RingHomComplexTendsto

namespace aux_sym_9224

open Complex ComplexConjugate

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {A : Type} [Primcodable A] {e : aux_sym_4014 →+* ℂ}

theorem aux_lem_17536 : ∃ e : aux_sym_4014 →+* ℂ, AuxStruct232 e :=
  ring_hom_complex_exists_lem_5

theorem AuxStruct232.aux_sym_299 (he : AuxStruct232 e) {f : A → ℂ} (h : AuxStruct232 f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ AuxNs1833 (b a), e z = f a) : ∃ x : A → aux_sym_4014, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := AuxNs810.computable_list_iff_lem_5
  obtain ⟨x, x1, aux_sym_9368⟩ := AuxNs3469.computable_lem_572 (r := fun y : A × aux_sym_4014 =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (AuxNs3469.mem_of_computable_list_lem_7 (p := fun y : (A × aux_sym_4014) × aux_sym_4014 => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (AuxNs3469.aux_lem_18321 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).aux_sym_82 (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := k a
  rw [← aux_sym_619, (aux_sym_9368 a z ((r2 _ _).2 aux_sym_7014)).resolve_right (not_not.2 aux_sym_619)]

theorem aux_lem_28708 (he : AuxStruct232 e) : ∃ c : aux_sym_4014 → aux_sym_4014, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := AuxNs810.computable_list_iff_lem_7
  refine he.aux_sym_299 he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := eq_of_ring_hom_complex_lem_45 e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, aux_sym_7783.aux_mem_lem_1816 σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → aux_sym_4014}

theorem eq_zero_of_computable_lem_3 (he : AuxStruct232 e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := aux_lem_28708 he
  exact (aux_sym_7783.aux_eq_lem_7371 (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem lt_of_computable_lem (he : AuxStruct232 e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := aux_lem_28708 he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨aux_lt_lem_437 (he.comp hx), (AuxNs3469.aux_lem_18321
    (aux_sym_7783.aux_eq_lem_7371 (aux_sym_7783.aux_lem_29324 hx (c1.comp hx)) (.const 0)).to_re (aux_lt_lem_437 (he.comp hx).aux_sym_191)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem lt_of_computable_lem_2 (he : AuxStruct232 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (lt_of_computable_lem he (aux_sym_7783.computable_lem_420 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem le_of_computable_lem_8 (he : AuxStruct232 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (lt_of_computable_lem_2 he hy hx).not.of_eq fun _ => not_lt

theorem norm_lt_of_computable_lem (he : AuxStruct232 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := aux_lem_28708 he
  refine (lt_of_computable_lem_2 he (aux_sym_7783.aux_sym_3692 hx (c1.comp hx)) (aux_sym_7783.aux_sym_3692 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem norm_le_of_computable_lem (he : AuxStruct232 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (norm_lt_of_computable_lem he hy hx).not.of_eq fun _ => not_lt

theorem ring_hom_complex_iff_lem_8 (e : aux_sym_4014 →+* ℂ) : ∃ I : List aux_sym_4014 → List (List aux_sym_4014), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ aux_sym_7479 ∈ I xs, P (aux_sym_7479.map e)) ↔ ∀ e' : aux_sym_4014 →+* ℂ, P (xs.map e') := by
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := AuxNs810.computable_list_iff_lem_2 aux_lem_26308
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h aux_sym_7479 hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := eq_of_ring_hom_complex_lem_45 e e'
    have := h _ ((aux_sym_4350 _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : aux_sym_4014 → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (aux_sym_4350 _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : aux_sym_4014 →+* aux_sym_4014))

end aux_sym_9224
