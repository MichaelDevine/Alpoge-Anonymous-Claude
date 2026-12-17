import Proofs.NumberField.NumberFieldPlaceMvpolyLe23
import Proofs.NumberField.NumberFieldMvpolyMatrixEq11

set_option autoImplicit false
namespace AuxNs6005.AuxNs1203
open MvPolynomial aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 AuxNs3482.C.AuxNs1804 aux_sym_5167.V.aux_sym_7037 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_sym_9586 (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (aux_le_lem_10082 le_rfl).trans ((aux_le_lem_8094 _ _).trans (aux_le_lem_2757 (by
  have a := aux_le_lem_4 (aux_lem_30024 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from aux_lem_30024 8 g)
  have c : 65536 ≤ T 8 g := aux_lem_30024 8 g
  exact le_trans (by omega) (a.trans_eq (aux_eq_lem_13993 8 _).symm)) 1))
theorem aux_sym_7649 (al : auxDef_9491) (aux_sym_10622 : auxDef_4396) (lo : aux_sym_672) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : AuxNs6671 ℚ D (w ∘ S)) (h : B.AuxStruct302 g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, aux_sym_3344 ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, aux_sym_388 (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → aux_sym_8954 D (a γ) e (aux_sym_9734 · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have aux_sym_3129 : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.aux_decl_256 (aux_le_lem_4708 0 g)
  have aux_sym_10718 : g + g + (g + g) ≤ T 8 g := aux_decl_769 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, aux_sym_3344 ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [aux_sym_7753, map_one, div_one] using aux_lem_4019 al h (by omega) lam (aux_lem_6453 (by omega) (mvpoly_lem_228 (inl (S i)))) (aux_lem_6453 g.zero_le mvpoly_lem_108) (by simp)
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (aux_sym_3344 ℚ _ _) e).mp (t _), (congrArg (aux_sym_3344 ℚ _ _) e).mp (ty _)]⟩
  have aux_sym_1573 : g ≤ T (50 * T 8 g) (T 8 g) := (aux_le_lem_4708 8 g).trans (aux_le_lem_4708 _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 aux_sym_8753 aux_sym_1573 ⊢
  choose m hm using fun (u : U) i => aux_lem_22904 ((aux_sym_8753 u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.aux_decl_256 ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (aux_le_lem_8309 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).aux_sym_224 (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).aux_sym_224 (by omega)
  have aux_sym_5035 : auxDef_7729 D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have aux_sym_641 : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → auxDef_7729 D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← det_prod_eq_of_ring_hom_lem, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (aux_sym_1508 (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => aux_sym_7356 (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (auxDef_7729 D (w ∘ S)) fun u => auxDef_7729 D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact aux_decl_769 5 0 ((d2 _).add (((d2 _).aux_sym_224 (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, aux_sym_7356]
    · exact aux_lem_6453 (le_trans (by norm_num) (aux_lem_30024 6 d)) (mvpoly_lem_228 _)
    refine aux_lem_6453 ?_ (card_sum_of_mvpoly_lem_3 fun μ => aux_lem_18098 (mvpoly_lem_228 _) (card_sum_of_mvpoly_lem_3 fun l => aux_lem_6453 ((mul_one _).trans_le (μ l).2.le) (aux_lem_20122 (mvpoly_lem_228 _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact aux_decl_769 3 0 ((Le.add Le.aux_sym_373 ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨aux_sym_5035.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_3129 i)), aux_sym_641 _ _ _ (aux_sym_7753 _ _)⟩
    exact ⟨(aux_sym_8753 u u.2).1, aux_sym_641 _ _ _ fun i => (eq_of_ring_hom_lem_297 _ _ _).trans (by simp only [aux_sym_7753, aux_eq_lem_11194]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (auxDef_7729 D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := aux_sym_10939 O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (aux_sym_8753 u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, aux_sym_5270⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := aux_sym_10622 ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (aux_sym_3129 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (aux_sym_3129 i)
  exact ⟨by simp [aux_sym_5035, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) aux_sym_5270], y⟩

end
end AuxNs6005.AuxNs1203
