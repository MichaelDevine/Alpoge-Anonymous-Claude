import Proofs.Measure.MeasurableMeasureIntegralLe18
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLt2
import Proofs.Scheme.SchemeIntermediateFieldNumberField29

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open Polynomial IntermediateField NumberField Height aux_sym_7962 Module AuxNs36

variable (b : AuxNs409.AuxStruct43) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
include b

theorem AuxNs36.aux_lem_19611 {P : Pair F} (σ : P.AuxStruct11 E n) {u : P.C.field} {f : F[X]} (h : P.polyAevalDef_25 u f) :
    ∃ (U : σ.C.field) (α : Fin n → E), f.map (algebraMap F E) = ∏ j, (.X - C (α j)) ∧ Function.Injective α ∧ E⟮U⟯ = ⊤ ∧
      U ∉ aux_sym_5398 σ.x.aux_decl_415 ∧ ∀ j, AuxNs4283 (σ.y j).aux_decl_415 (U - algebraMap E _ (α j)) := by
  obtain ⟨e, he, aux_sym_6589, hp, inj, ht⟩ := aux_iff_lem_1986 b σ.C
  obtain ⟨i, hi, top, hr⟩ := b.fld_113 F E P.C σ.C σ.p σ.change
  have ev (p : F[X]) : i (aeval u p) = aeval (i u) (p.map (algebraMap F E)) :=
    map_aeval_eq_aeval_map (RingHom.ext fun a => (hi a).symm) p u
  have hg : E⟮i u⟯ = ⊤ := eq_top_iff.2 (top ▸ adjoin_le_iff.2 (by
    rintro _ ⟨g, rfl⟩
    obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F g).1 (h.1 ▸ mem_top)
    exact (mem_adjoin_simple_iff E _).2 ⟨_, _, by rw [map_div₀, ev, ev]⟩))
  have hx : i u ∉ aux_sym_5398 σ.x.aux_decl_415 := fun c => h.2.1 (σ.point ▸ (hr _ _).1.1 c)
  have m := h.2.2.1.map (algebraMap F E)
  have aux_sym_4565 (j) : (e (σ.y j).aux_decl_415).1.valuation (aeval (i u) (f.map (algebraMap F E))) < 1 := ev f ▸ (aux_sym_6589 _ _).1
    ((hr _ _).2.2 ((h.2.2.2 f).1 dvd_rfl _ (σ.divisor.ge ⟨j, rfl⟩)))
  have mu (j) := mem_of_poly_lem_15 (e _).2 m (aux_sym_4565 j)
  choose α hα using fun j => (hp (σ.y j)).2 _ (mu j)
  have hα' (j) : (e (σ.y j).aux_decl_415).1.valuation (aeval (i u) (.X - C (α j) : E[X])) < 1 := by simpa using hα j
  have le (j l) (c : α j = α l) := aux_le_lem_94 hg (e _).2 (mu j) (e _).2 (mu l) (irreducible_X_sub_C _) (hα' j) (c ▸ hα' l)
  have h_step_24263 : Function.Injective α := fun j l c =>
    σ.injective (inj (e.injective (Subtype.ext (le_antisymm (le j l c) (le l j c.symm)))))
  refine ⟨i u, α, eq_of_monic_of_associated m (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    (associated_of_dvd_dvd ?_ (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C h_step_24263) fun j =>
      dvd_iff_isRoot.2 (aux_sym_8031 (e _).2 (hα j) (aux_sym_4565 j)))), h_step_24263, hg, hx, fun j => (aux_sym_6589 _ _).2 (hα j)⟩
  obtain ⟨N, hN⟩ := aux_exists_lem_94 (p := ∏ j, (.X - C (α j))) m.ne_zero fun r hr' ⟨s, hs⟩ => by
    obtain ⟨W, hW, aux_sym_5687, l⟩ := aux_lem_24376 (ht _ _ hx) hr'.not_isUnit
    obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
    obtain rfl : (e z).1 = W := congrArg _ hz
    obtain ⟨j, rfl⟩ := σ.divisor.le (mem_of_poly_aeval_lem_4 b h ((hr z _).2.1 ((aux_sym_6589 _ _).2 (by
      rw [ev, hs, mul_comm, map_mul]; exact aux_lt_lem_1035 (aux_sym_8037 hW aux_sym_5687 s) l))))
    exact (of_aeval_lem_18 hW aux_sym_5687 hr' l (hα' j)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  exact (((b.aux_sym_5083 F).1 P).2 u f h).1.map.squarefree.isRadical N _ hN

theorem AuxNs36.of_alg_hom_lem_88 {C : AuxNs2369 E} {x : C.AuxStruct13} {y : Fin n → C.AuxStruct13} {U : C.field} {α : Fin n → E}
    {i j : Fin n} {H : ℝ} (hα : α j ≠ α i) (hU : E⟮U⟯ = ⊤) (hx : U ∉ aux_sym_5398 x.aux_decl_415)
    (hy : ∀ l, AuxNs4283 (y l).aux_decl_415 (U - algebraMap E _ (α l))) (hH : diffHeight_2 α ≤ H) :
    intermediateFieldNumberFieldMvpolyDef_8 (insert x (Set.range y)) 1 H := by
  obtain ⟨e, he, aux_sym_6589, -, -, ht⟩ := aux_iff_lem_1986 b C
  have h0 := (_root_.map_ne_zero (algebraMap E C.field)).2 (sub_ne_zero.2 hα)
  obtain ⟨z, rfl⟩ : ∃ z, U = algebraMap E _ (α j - α i) * z + algebraMap E _ (α i) :=
    ⟨(U - algebraMap E _ (α i)) / algebraMap E _ (α j - α i), by field_simp; ring⟩
  have hz : z ∉ (e x.aux_decl_415).1 := fun c => hx ((he _ _).1 (add_mem (mul_mem ((e _).2 _) c) ((e _).2 _)))
  refine ⟨E, C.field, _, inferInstance, _, inferInstance, inferInstance, .id _, ![z, 0], .X 1, fun _ => rfl, by simp,
    ⟨aux_sym_5582 hU (add_mem (mul_mem (_root_.algebraMap_mem _ _) (subset_adjoin _ _ ⟨0, rfl⟩))
      (_root_.algebraMap_mem _ _)), MvPolynomial.X_ne_zero _, by simp, (MvPolynomial.totalDegree_X _).le⟩,
    ht _ _ (mt (he _ _).2 hz), ?_, ?_⟩
  · simpa [numberFieldMvpolyCoeffDef, MvPolynomial.support_X] using (logHeight_nonneg _).trans hH
  · rintro _ (rfl | ⟨l, rfl⟩)
    · exact ⟨_, he _, .inl hz⟩
    refine ⟨_, he _, .inr ⟨(α l - α i) / (α j - α i), ?_, ?_⟩⟩
    · convert aux_lt_lem_1035 ((e _).2 (α j - α i)⁻¹) ((aux_sym_6589 _ _).1 (hy l)) using 2
      rw [map_div₀, map_inv₀, map_sub _ (α l)]; field_simp; simp; ring
    · rw [finrank_self, Nat.cast_one, one_mul, logHeight₁_div_eq_logHeight]
      convert (logHeight_comp_le ![(l, i), (j, i)] _).trans hH using 2
      exact List.ofFn_injective rfl

omit b in
theorem aux_lem_1854 : AuxNs409.AuxStruct43 → auxDef_13746 := fun b n hn => by
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨fun d ε B h F E _ _ _ _ _ P σ S hd g good m hm => ?_, fun h d => ?_⟩
  · obtain ⟨u, f, hf⟩ := ((b.aux_sym_5083 F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := aux_lem_19611 b σ hf
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)
    intro t s a s' a' h1 h2 h3 h4
    rw [σ.divisor] at h2 h3
    refine (of_number_field_alg_hom_lem_8 b AuxNs5246.aux_lem_8063 (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
    rw [mul_assoc]
    gcongr
    refine this.trans ?_
    unfold bound
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨B, h⟩ := h d
    refine ⟨1, max 2 B, fun F E _ _ _ _ _ P σ S hd g good => ?_⟩
    obtain ⟨u, f, hf⟩ := ((b.aux_sym_5083 F).1 P).1.1 g
    obtain ⟨U, α, e, inj, hU, hx, hy⟩ := aux_lem_19611 b σ hf
    refine of_alg_hom_lem_88 b (inj.ne ne) hU hx hy
      (((div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 (h F E P u f α S hd hf e good)).trans ?_)
    unfold bound
    rw [Real.log_abs]
    gcongr <;> simp

end aux_sym_5167.AuxNs2369.aux_sym_126
