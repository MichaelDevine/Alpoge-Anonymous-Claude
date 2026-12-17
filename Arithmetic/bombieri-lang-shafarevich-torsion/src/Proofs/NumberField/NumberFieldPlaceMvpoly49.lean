import Proofs.NumberField.NumberFieldMvpolyMatrixLe6

set_option autoImplicit false
namespace AuxNs6005.AuxNs1203
open MvPolynomial aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 AuxNs3482.C.AuxNs1804 aux_sym_5167.V.aux_sym_7037 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem ht (al : auxDef_9491) (aux_sym_10622 : auxDef_4396) (lo : aux_sym_672) (sp : auxDef_12418) (aux_sym_8277 : numberFieldMvpolyDetDef) (ms : numberFieldPlaceFinrankDef_62) : aux_sym_6091 := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 aux_sym_6110 aux_sym_9084 bp f q0 aux_sym_5923
  classical
  simp only [aux_sym_4299] at f q0 aux_sym_5923
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544⟩ := aux_sym_7649 al aux_sym_10622 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact aux_lem_4019 al h g1 lam ((bp a).1 i) aux_sym_9084 q0
      simpa only [aux_sym_4673, map_one, div_one, elim_inr] using aux_lem_4019 al h g1 lam (aux_lem_32102 ((bp a).2 i) inl) (aux_lem_6453 g.zero_le mvpoly_lem_108) (by simp))
  choose k₀ aux_sym_4544 using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    aux_sym_4544 ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (aux_sym_5923 _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (aux_decl_268 le_rfl).trans (aux_sym_9586 g)
  have aux_sym_1876 : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (aux_le_lem_4708 8 g).trans ((aux_le_lem_4708 _ _).trans (aux_le_lem_4708 _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl aux_sym_1876
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.aux_decl_256 (b.trans (aux_le_lem_4708 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, aux_sym_388 g P → aux_sym_388 (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => aux_lem_6453 (aux_sym_1876.trans (aux_le_lem_4708 _ _)) (aux_lem_32102 b _), fun x m P => aeval_eq_of_mvpoly_lem_143 x m _ _ P⟩
  obtain ⟨aux_sym_10509, aux_sym_5860, aux_sym_7167, aux_sym_4350⟩ : ∃ aux_sym_10509 aux_sym_5860 : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, aux_sym_388 (T 3 G) (aux_sym_10509 β) ∧ aux_sym_388 (T 3 G) (aux_sym_5860 β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (aux_sym_10509 β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (aux_sym_5860 β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans aux_sym_1876)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨aux_lem_32102 (aux_lem_6453 (aux_decl_769 3 0 ((a0 _ t).mul
      ((Le.mul (Le.aux_sym_373 (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (det_card_of_mvpoly_lem_2 fun a i => (aux_sym_3452 _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      aux_lem_32102 (aux_lem_6453 (aux_decl_769 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (card_sum_of_mvpoly_lem_3 (c2 β)).2) _⟩, fun x m β => ⟨aeval_eq_of_mvpoly_lem_143 x m _ _ _, aeval_eq_of_mvpoly_lem_143 x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.aux_decl_256 (b.trans (aux_le_lem_4708 3 G))
  have aux_sym_9222 : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.aux_decl_256 le_rfl
  have aux_sym_7858 := (a3 0 (show e ≤ G by omega)).mul (aux_sym_9222 0)
  obtain ⟨aux_sym_5630, aux_sym_7125, t1, t2, aux_sym_8421⟩ : ∃ (aux_sym_5630 : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (aux_sym_7125 : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, aux_sym_388 (T 8 G) (aux_sym_5630 a β k)) ∧
      (∀ a β i, aux_sym_388 (T 8 G) (aux_sym_7125 a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (aux_sym_5860 β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (aux_sym_7125 a β i) ≠ 0) ∧ ∀ k, ev x m (aux_sym_5630 a β k) / ev x m (aux_sym_7125 a β i) =
          (ev x m (aux_sym_10509 β) / ev x m (aux_sym_5860 β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => aux_sym_10509 β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => aux_sym_5860 β ^ e * ρ (p a i) ^ e, fun a β k =>
      aux_lem_6453 (aux_decl_769 3 3 ((aux_sym_7858.add (a3 _ aux_sym_1876)).add aux_sym_7858.mono)) (aux_lem_18098 (aux_lem_18098 (aux_lem_20122 (aux_sym_7167 β).1 e) (aux_lem_32102 ((bp a).2 k) _)) (aux_lem_20122 (r1 aux_sym_9084) e)),
      fun a β i => aux_lem_6453 (aux_decl_769 2 3 (aux_sym_7858.add aux_sym_7858)) (aux_lem_18098 (aux_lem_20122 (aux_sym_7167 β).2 e) (aux_lem_20122 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, aux_sym_4673, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => aux_sym_3308 _ _ _ _ _⟩⟩
  have aux_sym_5827 := fun β => (aux_sym_10046 β).2.trans (congrArg₂ (· / ·) (aux_sym_4350 w _ β).1 (aux_sym_4350 w _ β).2).symm
  have aux_sym_3336 := fun β => div_ne_zero_iff.1 ((aux_sym_5827 β).symm.trans_ne (aux_sym_10046 β).1)
  obtain ⟨aux_sym_821, h_step_31559, aux_sym_2778, y2⟩ : ∃ aux_sym_821 h_step_31559 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, aux_sym_388 (T 8 G) (aux_sym_821 b) ∧ aux_sym_388 (T 8 G) (h_step_31559 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (h_step_31559 b) ≠ 0) ∧ ev x m (aux_sym_821 b) / ev x m (h_step_31559 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => aux_lem_6453 (g1.trans (aux_sym_1876.trans (aux_le_lem_4708 8 _))) (mvpoly_lem_228 i)
    have b := aux_lem_6453 (T 8 G).zero_le (mvpoly_lem_108 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, aux_sym_7753]
  have h_step_24890 : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨aux_sym_849, f1, f2⟩ : ∃ aux_sym_849 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, aux_sym_388 (T 8 G) aux_sym_849 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m aux_sym_849 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (aux_sym_10509 β) ≠ 0 ∧ ev x m (aux_sym_5860 β) ≠ 0 :=
    ⟨_, aux_lem_6453 (aux_decl_769 3 3 (((aux_sym_9222 _).add (aux_sym_9222 _)).add ((a3 _ h_step_24890).mul ((aux_sym_9222 _).add (aux_sym_9222 _)))))
      (aux_lem_18098 (aux_lem_18098 (r1 (aux_sym_6110 none)) (r1 aux_sym_9084)) (card_sum_of_mvpoly_lem_3 fun β => aux_lem_18098 (aux_sym_7167 β).1 (aux_sym_7167 β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, aux_sym_388 g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨aux_sym_4556, map_zero _⟩]
  have h_step_29667 : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E, _, _, m, N, s1, aux_sym_3759, aux_sym_10678, s2, aux_sym_7098⟩ := number_field_place_ne_zero_of_mvpoly_lem al aux_sym_10622 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim aux_sym_849 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (aux_sym_5630 _ none (k₀ c.1)) aux_sym_821) fun z => aux_sym_5630 _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (aux_sym_7125 _ none c.1.1.2) h_step_31559) fun z => aux_sym_7125 _ z.1 c.1.1.2)
    (aux_lem_31565 h (aux_sym_1876.trans (aux_le_lem_4708 _ _))) (g1.trans (aux_sym_1876.trans (aux_le_lem_4708 _ _))) (h_step_29667.trans (aux_decl_769 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine aux_decl_769 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans aux_sym_1876)).mul Le.aux_sym_373).add Le.aux_sym_373))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact aux_decl_769 2 0 (((a0 _ h_step_24890).mul (a0 _ (by omega))).add Le.aux_sym_373)) (by
      rintro (_ | a | i)
      exacts [f1, aux_lem_6453 (aux_decl_548 le_rfl) (r1 (aux_sym_6110 (some a))), aux_lem_6453 (aux_decl_548 le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, aux_sym_2778, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, aux_sym_3336⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(aux_sym_8421 _ _ _ _ _).1 (aux_sym_3336 _).2 i.2, (aux_sym_8421 _ _ _ _ _).1 (aux_sym_3336 _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (aux_sym_8421 _ _ _ _ _).1 (aux_sym_3336 _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := aux_sym_4544 i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (aux_sym_8421 w _ _ _ _).2, ← aux_sym_5827] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (aux_sym_8421 w _ _ _ _).2, ← aux_sym_5827, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear aux_sym_10046 aux_sym_4544 aux_sym_5827 aux_sym_3336 t1 t2 aux_sym_7167 r1
  have σ : E →+* aux_sym_7787 := (IsAlgClosed.lift : E →ₐ[ℚ] aux_sym_7787)
  refine ⟨σ ∘ m ∘ inl, fun x y a => (r2 x (σ ∘ m) _).symm.trans (s2 _ σ x y (inl a)), fun x H y z hx => ?_⟩
  obtain ⟨ξ, x1, aux_sym_9368⟩ : ∃ ξ : κ → E, (∀ i, (x i : E) = ξ i) ∧ ∀ P : MvPolynomial κ ℤ, ((aeval x P : ℚ) : E) = aeval ξ P :=
    ⟨_, fun _ => rfl, aeval_eq_of_mvpoly_lem_45 (Rat.castHom E) x⟩
  have aux_sym_9616 : ∀ P, aeval (Sum.elim (fun i => (x i : aux_sym_7787)) (σ ∘ m ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((aeval_eq_of_mvpoly_ring_hom_lem_8 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : aux_sym_7787) from _root_.funext fun i => (congrArg σ (x1 i)).symm.trans (map_ratCast σ _)]; rfl)).symm
  have aux_sym_647 : ∀ i, aux_sym_10004.aux_sym_2211 ![1, ξ i] ≤ H := fun i => ((congrArg aux_sym_10004.aux_sym_2211 (_root_.funext (Fin.forall_fin_two.2
    ⟨(map_one _).symm, (x1 i).symm⟩))).trans (aux_sym_10004.of_ring_hom_lem_126 (Rat.castHom E) ![1, x i])).trans_le (hx i)
  have H0 := (aux_sym_10004.aux_le_lem_8466 _).trans (hx (S 0))
  replace y : AuxNs3351 w ξ := fun P v => by rw [← aux_sym_9368, y P v, Rat.cast_zero]
  replace z : ¬aux_sym_6190 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, by
    rwa [← aeval_rename, ← aux_sym_9368, Rat.cast_eq_zero, aeval_rename] at v⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := aux_decl_268 le_rfl
  obtain ⟨v0, v1⟩ := aux_sym_7098 ξ y fun v => z (aux_lem_6517 v ((aux_decl_548 l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [aux_sym_9616]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => aux_sym_9616 (p a i), show aux_decl_372 (fun i => σ (ev ξ (m ∘ inl) (p a i))) = aux_sym_10004.aux_sym_2211 fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((aux_sym_10004.aux_eq_lem_6960 _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    show aux_sym_10004.aux_sym_2211 (fun k => aeval x (s a k)) = aux_sym_10004.aux_sym_2211 fun k => aeval ξ (s a k) from
      (aux_sym_10004.of_ring_hom_lem_126 (Rat.castHom E) _).symm.trans (congrArg _ (_root_.funext fun k => aux_sym_9368 (s a k)))]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((aux_sym_4350 ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [aux_sym_10146]; exact aux_sym_7753 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 E (.id E) ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (aux_sym_8421 ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (aux_sym_8421 ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => le_of_place_lem_46 γ P aux_sym_3759 (j := fun β => ev ξ m (aux_sym_10509 β) / ev ξ m (aux_sym_5860 β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, aux_sym_10004.aux_eq_zero_lem_513, mul_zero]
    exact add_nonneg (aux_sym_10004.aux_le_lem_8466 _) (by positivity)
  obtain ⟨k, aux_sym_5270⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (aux_sym_10509 β) / ev ξ m (aux_sym_5860 β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 aux_sym_3759 (Function.ne_iff.2 ⟨k, aux_sym_5270⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (aux_sym_8277 E _ _ _ _ m (ξ ∘ S) u H
      (le_trans (b := G + G + (G + G)) (by omega) ((aux_decl_769 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl)))).trans (aux_le_lem_4708 120 (T 8 G)))) s1 (fun β i => aux_lem_6453 ((aux_le_lem_4708 _ _).trans (aux_le_lem_4708 _ _)) (c2 β i)) H0
      (fun i => aux_sym_647 _) (fun v => z (aux_lem_6517 v ((aux_decl_268 l1).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (aux_sym_4350 ξ m β).1 (aux_sym_4350 ξ m β).2).trans (det_prod_eq_of_ring_hom_lem (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 aux_sym_5270)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact aux_lem_15138 γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨η, b⟩ := hβ ((aux_sym_9773 P).comap (Rat.castHom E)) fun i b => (congrArg P (x1 i)).trans_le (t ⟨i, b⟩)
    exact ⟨η, by simpa only [aux_sym_9368] using aux_eq_lem_157 P (fun _ => Iff.rfl) b⟩
  have aux_sym_8407 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => aux_sym_647 i
  have aux_sym_6691 : T 30 (T 120 (T 8 G)) + 3 * N ≤ W g := (aux_decl_769 2 160 ((Le.aux_decl_256 (aux_decl_268 l1)).add
    (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_decl_548 (aux_sym_10678.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at aux_sym_8407
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have aux_sym_5404 := (Nat.cast_le (α := ℝ)).2 aux_sym_6691
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at aux_sym_5404
  linarith only [aux_sym_8407, aux_sym_5404]

end
end AuxNs6005.AuxNs1203
