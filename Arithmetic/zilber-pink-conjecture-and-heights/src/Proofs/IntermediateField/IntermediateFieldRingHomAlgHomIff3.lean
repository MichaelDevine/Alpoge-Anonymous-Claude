import Proofs.MvPolynomial.MvpolyMatrixDet114

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10200
open Set

theorem aux_iff_lem_2080 (K : Subfield ℂ) (S : Set ℂ) (t : ℂ) :
    IsAlgebraic ↥(K ⊔ Subfield.closure S) t ↔ IsAlgebraic (Algebra.adjoin K S) t := by
  have e : K ⊔ Subfield.closure S = (IntermediateField.adjoin K S).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union,
      show range (algebraMap K ℂ) = K from Subtype.range_coe, Subfield.closure_eq]
  rw [e]
  exact IntermediateField.isAlgebraic_adjoin_iff

abbrev aux_decl_43 (K : Subfield ℂ) : Matroid ℂ := AlgebraicIndependent.matroid K ℂ

theorem aux_sym_6566 {K : Subfield ℂ} {S : Set ℂ} {t : ℂ} :
    t ∈ (aux_decl_43 K).closure S ↔ IsAlgebraic ↥(K ⊔ Subfield.closure S) t := by
  rw [aux_iff_lem_2080, AlgebraicIndependent.matroid_closure_eq]
  rfl

theorem aux_lem_18200 {K L : Subfield ℂ} (h : K ≤ L) {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic L t :=
  ht.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id ℂ) (Subfield.inclusion h).injective rfl

theorem eq_of_complex_lem_614 (M : Matroid ℂ) {T : Set ℂ} {e : ℂ} (h : e ∈ M.closure T) : M.eRk (insert e T) = M.eRk T := by
  rw [← M.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure h, M.eRk_closure_eq]

theorem eq_of_subfield_complex_lem_9 (K : Subfield ℂ) (S : Set ℂ) {T : Set ℂ} (hT : T.Finite) :
    (aux_decl_43 K).eRk (S ∪ T) = (aux_decl_43 K).eRk S + (aux_decl_43 (K ⊔ Subfield.closure S)).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    have k : e ∈ (aux_decl_43 K).closure (S ∪ T) ↔ e ∈ (aux_decl_43 (K ⊔ Subfield.closure S)).closure T := by
      rw [aux_sym_6566, aux_sym_6566, Subfield.closure_union, sup_assoc]
    rw [union_insert]
    by_cases h : e ∈ (aux_decl_43 K).closure (S ∪ T)
    · rw [eq_of_complex_lem_614 _ h, eq_of_complex_lem_614 _ (k.1 h), ih]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩, Matroid.eRk_insert_eq_add_one ⟨mem_univ e, fun c => h (k.2 c)⟩, ih,
        add_assoc]

theorem le_of_subfield_complex_lem_6 {K L : Subfield ℂ} (hL : K ≤ L) {T : Set ℂ} (hT : T.Finite) : (aux_decl_43 L).eRk T ≤ (aux_decl_43 K).eRk T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert e T _ _ ih =>
    by_cases h : e ∈ (aux_decl_43 K).closure T
    · rwa [eq_of_complex_lem_614 _ h, eq_of_complex_lem_614 _ (aux_sym_6566.2 (aux_lem_18200 (sup_le_sup_right hL _) (aux_sym_6566.1 h)))]
    · rw [Matroid.eRk_insert_eq_add_one ⟨mem_univ e, h⟩]
      exact (Matroid.eRk_insert_le_add_one _ e T).trans (add_le_add ih le_rfl)

theorem aux_sym_1503 {K : Subfield ℂ} {T : Set ℂ} : (aux_decl_43 K).eRk T = 0 ↔ ∀ t ∈ T, IsAlgebraic K t := by
  rw [Matroid.eRk_eq_zero_iff (subset_univ T), ← Matroid.closure_empty]
  refine forall₂_congr fun t _ => ?_
  rw [aux_sym_6566, Subfield.closure_empty, sup_bot_eq]

theorem iff_of_subfield_complex_lem_2 {κ : Type} (K : Subfield ℂ) (z : κ → ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ (aux_decl_43 K).eRk (range z) ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => z (j i) := by
  rw [Matroid.le_eRk_iff]
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    obtain ⟨m, f, f1, rfl⟩ := (finite_of_encard_eq_coe h3).fin_param
    obtain rfl : m = n := by simpa [f1.encard_range] using h3
    choose j hj using fun i => h1 (mem_range_self i)
    exact ⟨j, by simpa only [hj] using (algebraicIndependent_subtype_range f1).1 h2⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, range_comp_subset_range j z, hj.to_subtype_range, hj.injective.encard_range.trans (by simp)⟩

def aux_sym_638 {κ : Type} (x : κ → ℂ) : Set ℂ := {t | ∃ c₀ c, t = x c / x c₀}

variable {κ : Type} [Fintype κ] (K : Subfield ℂ) {x : κ → ℂ}

theorem aux_lem_31479 (x : κ → ℂ) : (aux_sym_638 x).Finite :=
  (finite_range fun p : κ × κ => x p.2 / x p.1).subset fun _ ⟨a, b, h⟩ => ⟨(a, b), h.symm⟩

omit [Fintype κ] in
theorem aux_lem_23436 {c₀ : κ} (h : x c₀ ≠ 0) : (aux_decl_43 K).eRk (aux_sym_638 x) = (aux_decl_43 K).eRk (range fun c => x c / x c₀) := by
  refine le_antisymm (((aux_decl_43 K).eRk_mono ?_).trans_eq ((aux_decl_43 K).eRk_closure_eq _))
    ((aux_decl_43 K).eRk_mono fun _ ⟨c, e⟩ => ⟨c₀, c, e.symm⟩)
  rintro _ ⟨a, b, rfl⟩
  have m : ∀ c, x c / x c₀ ∈ K ⊔ Subfield.closure (range fun c => x c / x c₀) :=
    fun c => (le_sup_right : _ ≤ K ⊔ _) (Subfield.subset_closure ⟨c, rfl⟩)
  rw [aux_sym_6566, ← div_div_div_cancel_right₀ h]
  exact isAlgebraic_algebraMap (⟨_, div_mem (m b) (m a)⟩ : ↥(K ⊔ Subfield.closure (range fun c => x c / x c₀)))

theorem aux_eq_lem_9286 (hx : x ≠ 0) : (aux_sym_332 K x : ℕ∞) = (aux_decl_43 K).eRk (aux_sym_638 x) := by
  obtain ⟨c₀, h⟩ := Function.ne_iff.1 hx
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (((aux_decl_43 K).eRk_le_encard _).trans_lt (aux_lem_31479 x).encard_lt_top).ne
  rw [← hN, Nat.cast_inj]
  refine IsGreatest.csSup_eq ⟨⟨c₀, (iff_of_subfield_complex_lem_2 K (fun c => x c / x c₀) N).1 (hN.trans (aux_lem_23436 K h)).le⟩, ?_⟩
  rintro n ⟨c, hj⟩
  exact Nat.cast_le.1 ((((iff_of_subfield_complex_lem_2 K (fun a => x a / x c) n).2 hj).trans
    ((aux_decl_43 K).eRk_mono (show _ ⊆ aux_sym_638 x from fun _ ⟨a, e⟩ => ⟨c, a, e.symm⟩))).trans_eq hN.symm)

theorem aux_lem_25094 : aux_sym_8642 := by
  intro κ κ' _ _ K x y hx hy
  refine ⟨fun c₀ h n => ?_, Nat.cast_injective (R := ℕ∞) ?_, ?_, fun L hL => ?_⟩
  · rw [← iff_of_subfield_complex_lem_2 K fun c => x c / x c₀, ← aux_lem_23436 K h, ← aux_eq_lem_9286 K hx, Nat.cast_le]
  · simp only [Nat.cast_add, aux_eq_lem_9286 _ hx, aux_eq_lem_9286 _ hy]
    exact (eq_of_subfield_complex_lem_9 K _ (aux_lem_31479 y)).symm.trans (union_comm _ _ ▸ eq_of_subfield_complex_lem_9 K _ (aux_lem_31479 x))
  · rw [← Nat.cast_eq_zero (R := ℕ∞), aux_eq_lem_9286 _ hy, aux_sym_1503]
    exact ⟨fun h _ ⟨a, b, e⟩ => e ▸ h a b, fun h a b => h _ ⟨a, b, rfl⟩⟩
  · have h1 : aux_sym_332 L x ≤ aux_sym_332 K x := Nat.cast_le.1 ((aux_eq_lem_9286 L hx).trans_le ((le_of_subfield_complex_lem_6 hL (aux_lem_31479 x)).trans_eq (aux_eq_lem_9286 K hx).symm))
    refine ⟨h1, fun h => le_antisymm h1 (Nat.cast_le.1 ((aux_eq_lem_9286 K hx).trans_le (le_trans ?_ (aux_eq_lem_9286 L hx).ge)))⟩
    have e := eq_of_subfield_complex_lem_9 K L (aux_lem_31479 x)
    rw [aux_sym_1503.2 h, zero_add, Subfield.closure_eq, sup_eq_right.2 hL] at e
    exact ((aux_decl_43 K).eRk_mono subset_union_right).trans_eq e

end aux_sym_2832.aux_sym_10200
