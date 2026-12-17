import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField

theorem aux_decl_124 (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) : mvpolyFinsetOptionDef_7 := by
  intro D C ζ z c₀
  have B := (C.base 3 three_pos dvd_rfl).1.model
  let φ : MvPolynomial (Option (Fin (C.r 3))) ℤ →+* MvPolynomial (Fin (C.r 3)) ℂ :=
    (aeval fun o => o.elim (MvPolynomial.C ζ) MvPolynomial.X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option (Fin (C.r 3)) => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option (Fin (C.r 3)) => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ D.X | C.θ 3 τ c₀ ≠ 0}, RingHom.ker ((eval (aux_sym_138 (C.θ 3) c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (aux_sym_138 (C.θ 3) c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun x off => ⟨fun hx => ?_, by rintro ⟨τ, a, b, rfl⟩ f c; exact (hE f).1 (Ideal.subset_span c) τ a b⟩⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ D.X, C.θ 3 τ c₀ ≠ 0 → eval (aux_sym_138 (C.θ 3) c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have aux_sym_3582 : ∀ c, MvPolynomial.X c ∈ φ.range := fun c => ⟨MvPolynomial.X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, MvPolynomial.C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap MvPolynomial.C)).2
    (Set.singleton_subset_iff.2 ⟨MvPolynomial.X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (aux_sym_3582 c₀) (one_mem _)) fun τ _ b => by simp [aux_sym_138, b]
  obtain ⟨τ, a, s, -, rfl⟩ := B.image x (by rintro rfl; simp at one) off fun k P h y => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ D.X (C.θ 3) (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v => by
          obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (aux_sym_1011 z (u ζ (Subfield.subset_closure rfl)))
          obtain ⟨p', w, a, b⟩ := e1 p v
          exact ⟨p', e2 _ _ _ a b⟩) k P h y)
    rintro Q ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
    have mono : ∀ m, ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, aux_sym_6589, w⟩ := Subfield.mem_closure_iff.1 (aux_sym_1492 m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v aux_sym_6589, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (aux_sym_3582 i) _)
    obtain ⟨b, aux_sym_3389, -, aux_sym_8407⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, MvPolynomial.C b ∈ φ.range ∧ MvPolynomial.C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ =>
        ⟨a * b, mul_ne_zero a0 aux_sym_3389, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (MvPolynomial.C a) (MvPolynomial.C b), mul_assoc]
          exact ⟨mul_mem aux_sym_8407 a1, add_mem (mul_mem aux_sym_8407 a2) (mul_mem a1 aux_sym_6691)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at aux_sym_8407
    have := hx _ aux_sym_8407 fun τ a _ => by
      rw [map_mul, show aux_sym_138 (C.θ 3) c₀ τ = (C.θ 3 τ c₀)⁻¹ • C.θ 3 τ from funext fun _ => div_eq_inv_mul _ _,
        aux_sym_9078.aux_sym_10572.eval_lem aux_sym_1323, aux_sym_4257 τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left aux_sym_3389
  replace one : s * C.θ 3 τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [aux_sym_138, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

theorem aux_lem_22738 {X Y : ℕ} (h : 2 ≤ X) : Y + (X * Y + (Y + X * Y) + X * Y * Y) ≤ (X + Y) ^ 3 := by
  have a := Nat.mul_le_mul_right Y h
  have b := Nat.mul_le_mul_right (X * Y) h
  have e : (X + Y) ^ 3 = X ^ 3 + 3 * (X * (X * Y)) + 3 * (X * Y * Y) + Y ^ 3 := by ring
  omega
theorem aux_sym_4289 (aux_sym_6922 : auxDef_5028) (aut : aux_sym_9078.F.auxDef_11238) : finrankComplexDef_7 := fun D C ζ z m n _ => ⟨3, by
  intro L _ _ _ I T ξ S X Z ev N m₀ l Y Λ G aux_sym_1403 aux_sym_5471 ok
  classical
  refine ⟨fun j a => ?_, ?_⟩
  · obtain ⟨p, ⟨p1, p2, aux_sym_838⟩, e⟩ := aux_sym_196 ok
    obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := poly_coeff_eq_zero_of_mvpoly_lem p1 (e j a) ((N : L) ^ Y)
    have nN : (N : ℝ) ≤ 2 ^ X := by exact_mod_cast aux_sym_1403.le
    have aux_sym_1186 := aux_lem_22738 (Y := Y) aux_sym_5471
    refine ((AuxNs366.aux_lem_294 _ L T aux_sym_1403.basis _ (X * Y) (2 ^ (X * Y + (Y + X * Y)) * 2 ^ (X * Y * Y)) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))).2.1 q aux_sym_1323 aux_sym_4257 fun k h => ?_).mono (by omega) ?_
    · rw [aux_sym_9620 k h]
      refine ((aux_sym_9274 aux_sym_1403 (I.u j) (aux_sym_838 k)).mul (((aux_sym_4240.natCast N).pow Y).pow _)).mono ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · simpa using Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt h)
      · rw [pow_mul, pow_mul]
        exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ N.cast_nonneg nN Y) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ one_le_two)) (by omega))
    · have : (q.natDegree : ℝ) ≤ 2 ^ Y := by exact_mod_cast (aux_sym_1492.trans_le p2).trans Nat.lt_two_pow_self.le
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two aux_sym_1186
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := aux_sym_1403.basis.isAlgebraic_field
  have aux_sym_9065 := aux_sym_4293 aux_sym_1403.basis
  have aux_sym_2616 := ((Set.finite_range (G.U false)).union (Set.finite_range (G.U true))).to_subtype
  let E := IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range (G.U false) ∪ Set.range (G.U true))
  have e : G.K T ξ = K.restrictScalars (AuxNs187 T) := by
    rw [IntermediateField.adjoin_adjoin_left, aux_sym_9917.K, ← Set.union_assoc]
  have aux_sym_6275 : FiniteDimensional (AuxNs187 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have aux_sym_7216 : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have := Fintype.ofFinite Λ.G
  have rk := aux_sym_9078.AuxNs2418.aux_lem_550 (D := Bool → Λ.G) K (fun ι d => ∀ j a h, ι ⟨G.U j a, h⟩ = Λ.aux_sym_8248 (d j) (G.U j) a)
    (fun ι => by
      obtain ⟨s, hs⟩ := aux_sym_9078.AuxNs2418.ring_hom_complex_eq_lem_23 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      choose d hd using eq_of_ring_hom_complex_lem_20 aux_sym_6922 z ok (s := s) fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      exact ⟨d, fun j a h => G.j.injective ((hs _ h).trans (hd j a))⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact (h _ _ _).trans (h' _ _ _).symm)
  rw [e]
  refine ⟨FiniteDimensional.trans (AuxNs187 T) E K, (Module.finrank_mul_finrank (AuxNs187 T) E K).ge.trans ?_⟩
  rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card] at rk
  exact Nat.mul_le_mul aux_sym_1403.rank (rk.trans (Nat.pow_le_pow_left Λ.card.2 2))⟩

end aux_sym_6671.H.U
