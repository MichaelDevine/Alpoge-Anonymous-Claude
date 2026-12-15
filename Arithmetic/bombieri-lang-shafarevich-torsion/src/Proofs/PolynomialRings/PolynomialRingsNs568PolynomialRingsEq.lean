import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq
set_option autoImplicit false

namespace PolynomialRingsNs1172.C.PolynomialRingsNs568
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : ArtinGaloisNs1316 γ τ} {P Q : PolynomialRingsNs1004 γ}

theorem polynomial_rings_eq_zero_lem (h : CoreArithmeticNs226 g p) : IsArtinGaloisEqPred256 g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => mvpoly_poly_eq_lem_2522 (coeff_eq_of_mvpoly_poly_lem_94 b _) _, fun Ω _ c => ?_⟩
  simp only [IsMvpolyPolyExistsPred234, polynomial_rings_eq_of_mvpoly_poly_lem_1116, e, supp_coeff_eq_zero_of_mvpoly_poly_lem, exists_const]
theorem polynomial_rings_exists_lem_712 [Fintype τ] (h : CoreArithmeticNs226 g p) : IsArtinGaloisEqPred256 (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => mvpoly_poly_eq_lem_512 (by omega) (polynomial_rings_eq_lem_5084 (polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_2522 b _) (mvpoly_poly_eq_lem_1942 _)) (mvpoly_poly_eq_lem_512 (Nat.zero_le _) mvpoly_poly_eq_lem_876)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, mvpoly_poly_eq_lem_2234, polynomial_rings_eq_of_mvpoly_poly_lem_22 (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [IsMvpolyPolyExistsPred234, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem polynomial_rings_eq_lem_1890 (h : IsArtinGaloisEqPred256 g P) (h' : IsArtinGaloisEqPred256 g' Q) : IsArtinGaloisEqPred256 (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => mvpoly_poly_eq_lem_512 (Nat.le_add_right _ _) (mvpoly_poly_eq_lem_2522 (s i) _), fun i => mvpoly_poly_eq_lem_512 (Nat.le_add_left _ _) (mvpoly_poly_eq_lem_2522 (s' i) _)⟩
  · simp only [e, e', IsMvpolyPolyExistsPred234, Sum.forall, Sum.elim_inl, Sum.elim_inr, matrix_linear_eq_of_matrix_lem_218, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem card_eq_lem_596 [Fintype α] {P : α → PolynomialRingsNs1004 γ} (h : ∀ i, IsArtinGaloisEqPred256 g (P i)) : IsArtinGaloisEqPred256 (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => mvpoly_poly_eq_lem_512 (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (mvpoly_poly_eq_lem_2522 (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, IsMvpolyPolyExistsPred234, Sigma.forall, matrix_linear_eq_of_matrix_lem_218, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem polynomial_rings_exists_lem_76 [Fintype α] {P : PolynomialRingsNs1004 (γ ⊕ α)} (h : IsArtinGaloisEqPred256 g P) : IsArtinGaloisEqPred256 (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => mvpoly_poly_eq_lem_512 (Nat.le_add_right _ _) (mvpoly_poly_eq_lem_2522 (s i) _), fun Ω _ c => ?_⟩
  simp only [e, IsMvpolyPolyExistsPred234, polynomial_rings_eq_of_mvpoly_poly_lem_224]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem polynomial_rings_eq_lem_3918 (j : γ → γ') (h : IsArtinGaloisEqPred256 g P) : IsArtinGaloisEqPred256 g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => mvpoly_poly_eq_lem_2522 (s i) _, fun Ω _ c => ?_⟩
  simp only [e, IsMvpolyPolyExistsPred234, matrix_linear_eq_of_matrix_lem_218, Function.comp_id]

theorem polynomial_rings_prop_lem_664 : PolynomialRingsNs1028 where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => mvpoly_poly_eq_lem_512 h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := polynomial_rings_eq_zero_lem
  ne := polynomial_rings_exists_lem_712
  and := polynomial_rings_eq_lem_1890
  all := card_eq_lem_596
  ex := polynomial_rings_exists_lem_76
  core_arithmetic_eq_lem_22754 := polynomial_rings_eq_lem_3918

end PolynomialRingsNs1172.C.PolynomialRingsNs568
