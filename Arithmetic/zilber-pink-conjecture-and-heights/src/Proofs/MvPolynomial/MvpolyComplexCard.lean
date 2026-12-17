import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.MvPolynomial.MvpolyMatrixIdeal41

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs1202
open MvPolynomial aux_sym_4729.AuxNs924
open aux_sym_6671.Z (aux_sym_3093)
open scoped Classical

theorem aux_sym_4955 (aux_sym_5721 : idealDef_80) (aux_sym_3428 : K.auxDef_9569) (he : K.mvpolyMatrixSubmoduleDef_3) (aux_sym_3597 : K.auxDef_12621) : mvpolyPolyCoeffDef_2 := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := eq_of_mvpoly_complex_lem_4 d₁
  obtain ⟨c₂, rfl⟩ := eq_of_mvpoly_complex_lem_4 d₂
  have y := aux_sym_5721 s κ η I R b n pr
  have aux_sym_8675 : ∀ k, aux_sym_6058 (A k R) := fun k => le_trans b (aux_le_lem_2368 k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from aux_sym_8675 11)
  have l1 := one_le_two.trans l
  have r := aux_le_lem_2368 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have aux_sym_3125 : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : aux_decl_368 ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : aux_decl_368 ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : aux_decl_368 ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have aux_sym_7858 : aux_decl_368 ℂ (α × (Option S → ℂ)) = aux_decl_368 ℂ α + aux_decl_368 ℂ (Option S → ℂ) := Fintype.card_sum
  have aux_sym_755 : aux_decl_368 ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = aux_decl_368 ℂ (α × (Option S → ℂ)) + aux_decl_368 ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : aux_decl_368 ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := aux_sym_32 (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := aux_le_lem_10351 R
    have := aux_le_lem_4 (aux_sym_9569 R)
    rw [aux_sym_755, aux_sym_7858, e2, e1, e0]
    exact le_trans (show _ ≤ aux_sym_9569 (aux_sym_9569 R) by nlinarith) ((aux_le_lem_5047 (k := 2) b).trans (aux_lem_29977 (by omega) R))
  have co := aux_sym_7729.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, aux_sym_7729 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, aux_sym_7729 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := aux_sym_7729.aux_sym_5331 n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := aux_sym_7729.aux_sym_5331 n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have aux_sym_838 := aux_sym_7729.mul (n0.trans (aux_sym_2349 28 _)) (l.trans (aux_sym_2349 28 _)) ((x none).mono (aux_sym_2349 28 _)) p1
  have u : ∀ k ≤ 99, aux_sym_9569^[k] (A 11 R) ≤ A 12 R := fun k h => (aux_le_lem_5047 (aux_sym_8675 11)).trans_eq (aux_eq_lem_6854 1 11 R)
  have r1 : A 11 R ≤ A 12 R := aux_lem_29977 (by omega) R
  have z := aux_sym_7729.aux_sym_256 (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have aux_sym_1186 := (Nat.le_add_right _ _).trans (aux_sym_755.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := aux_exists_lem_516 aux_sym_3597 (aux_sym_8675 12) (aux_sym_1186.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ aux_sym_3093 η ∧ eval p.2 (aux_sym_5331 R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (aux_sym_5331 R p.1.1.1) = eval p.2 (aux_sym_5331 R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((aux_sym_7729.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((aux_sym_838.mono ((Function.iterate_add_apply aux_sym_9569 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [aux_eq_lem_6854] at D
  have r2 : A 11 R ≤ A (1 + 12) R := aux_lem_29977 (by omega) R
  have aux_sym_6544 : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (aux_sym_7858.ge.trans (aux_sym_1186.trans r2))))
  have G := ((aux_sym_3428 α (Option S) _ _ (c₁, c₂) (aux_sym_8675 _) ((Nat.le_add_right _ _).trans (aux_sym_7858.ge.trans (aux_sym_1186.trans r2))) aux_sym_6544 D).2 _ (Set.mem_insert _ _)).1
  rw [aux_eq_lem_6854] at G
  obtain ⟨B, hB⟩ := complex_mem_of_mvpoly_poly_lem m (T := {x | ∃ y, y ∈ aux_sym_3093 η ∧ eval y (aux_sym_5331 R c₂) ≠ 0 ∧ x none * eval y (aux_sym_5331 R c₁) = eval y (aux_sym_5331 R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ =>
      ⟨eval y (aux_sym_5331 R c₁) / eval y (aux_sym_5331 R c₂), by rw [← mul_div_assoc, aux_sym_3657, div_self aux_sym_5555], by rw [funext aux_sym_9236]; exact h y aux_sym_5336 aux_sym_5555⟩
  obtain ⟨B, aux_sym_10729, aux_sym_7296⟩ := aux_sym_303 (aux_sym_6544.trans (aux_lem_29977 (by omega) R)) he (aux_sym_8675 _) G none hB
  rw [aux_eq_lem_6854] at aux_sym_10729
  obtain ⟨Q', aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := mvpoly_poly_ne_zero_lem_20 aux_sym_10729 aux_sym_7296
  refine ⟨Q', ⟨aux_sym_1323, fun y aux_sym_5336 aux_sym_5555 => aux_sym_9620 _ _ fun aux_sym_3657 => ⟨y, aux_sym_5336, aux_sym_5555, ?_, fun _ => rfl⟩⟩, aux_sym_1492.trans ?_,
    fun i => (aux_sym_4257 i).trans (aux_lem_29977 (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 aux_sym_3657).1)
  · exact ((Nat.le_mul_self _).trans ((aux_le_lem_4 _).trans (aux_le_lem_5047 (k := 1) (aux_sym_8675 _)))).trans ((aux_eq_lem_6854 1 _ R).trans_le (aux_lem_29977 (by omega) R))

end aux_sym_4729.Z.AuxNs1202
