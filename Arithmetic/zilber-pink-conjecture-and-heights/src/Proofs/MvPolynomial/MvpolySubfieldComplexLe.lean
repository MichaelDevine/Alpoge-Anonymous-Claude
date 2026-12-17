import Proofs.Complex.SubgroupComplexFinsetLe
import Proofs.Polynomial.PolyRingHomAlgHom2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3591
open Set aux_sym_9078.F AuxNs383.aux_sym_5238 aux_sym_9078.PolyRingHomNs2
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem aux_sym_3750 (h : AuxNs1384 θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, aux_sym_9078.aux_sym_5591 (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem aux_sym_347 (ne : ∀ x ∈ Y, θ x ≠ 0) (h : AuxNs200 Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    AuxNs200 Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem aux_decl_659 : auxDef_6803 := fun aut aux_sym_2470 n1 aux_sym_6806 aux_sym_3657 p2 aux_sym_838 aux_sym_8279 A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (aux_sym_9078.F.dim X (aux_sym_4243 θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, aux_sym_1403, N⟩ := n1 A X (aux_sym_4243 θ) (aux_sym_6806 A κ X θ 𝒯 M).1
  have aux_sym_3836 : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((aux_sym_3657 A κ X θ).1 V aux_sym_3836).1
  obtain ⟨K, aux_sym_5653, aux_sym_5702, h_step_13629, aux_sym_1211⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := subfield_complex_of_finset_lem (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, complex_of_subfield_lem_5 _, complex_of_subfield_lem _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ mvpolyComplexCoeffDef_14 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => aux_sym_1211 (b m), d⟩
  obtain ⟨-, a3, aux_sym_5404⟩ := aux_sym_838 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S
  have aux_sym_6691 := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K aux_sym_5702
  have aux_sym_2765 : ∀ p ∈ X, p ∈ aux_sym_9078.F.aux_decl_367 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K aux_sym_5653).2
  refine aux_sym_4293 (S := fun i => aux_sym_9078.F.aux_decl_367 X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ aux_sym_9078.F.AuxNs156 X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => aux_sym_3750 (h _ (aux_sym_347 M.ne v _ _ _)) _ fun p a q b r =>
      (((aux_sym_5404 (.refl ℂ) rfl).2 p q ⟨aux_subset_lem_65 aux_sym_3836 a.1.1, aux_subset_lem_65 aux_sym_3836 b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 aux_sym_5653)
  have aux_sym_3843 := aux_subset_lem_65 w.1.1 m
  have lw : aux_sym_9078.F.aux_decl_367 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ aux_sym_9078.F.aux_decl_367 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (aux_sym_6691 p aux_sym_3843).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (aux_sym_6691 p aux_sym_3843).1 lt
    rw [(a3 K aux_sym_5702 p aux_sym_3843).2 W m l, (a3 K aux_sym_5702 p aux_sym_3843).2 _ (aux_sym_2765 p aux_sym_3843) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p aux_sym_3843)
  obtain ⟨j, hj⟩ := (((aux_sym_6691 p aux_sym_3843).2 c₀ c0).2 (aux_sym_9078.F.dim X (aux_sym_4243 θ) W)).1 (by rw [lw])
  obtain ⟨σ, h_step_15318, h_step_45600⟩ := (aux_sym_2470 K aux_sym_5653).1 _ _ _ hj (ht _)
  obtain ⟨q, aux_sym_4629, -⟩ := S.aux_sym_7594 σ (h_step_15318 ζ h_step_13629) p aux_sym_3843
  obtain ⟨a, a0, pr⟩ := aux_sym_4629.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have aux_sym_1530 : ∀ i, aux_sym_9078.F.aux_sym_138 θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, aux_sym_9078.F.aux_sym_138, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (h_step_45600 i)
  obtain rfl : aux_sym_9078.F.aux_decl_367 X θ K q = W := (((aux_sym_5404 σ (h_step_15318 ζ h_step_13629)).2 p q aux_sym_4629).2 K h_step_15318).1.trans lw
  have aux_sym_9867 := aux_sym_8279 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ M S K aux_sym_5653 aux_sym_5702 V ⟨T, hT, e⟩ q aux_sym_4629.2.1 w c₀ j c1 ((funext aux_sym_1530 : aux_sym_9078.F.aux_sym_138 θ c₀ q ∘ j = _) ▸ ht _)
  simp only [aux_sym_1530] at aux_sym_9867
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (aux_sym_1403 _ X (aux_subset_lem_65 w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (aux_sym_2765 q aux_sym_4629.2.1), fun i =>
    aux_sym_1530 i ▸ (div_mul_cancel₀ _ c1).symm⟩, aux_sym_9867⟩, rfl⟩

end aux_sym_6671.AuxNs165.AuxNs3591
