import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.NumberField.NumberFieldPlaceDerivationEq
import Proofs.MvPolynomial.MvpolyMatrixDet19

set_option autoImplicit false
namespace AuxNs6005.AuxNs1203
open MvPolynomial aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 AuxNs3482.C.AuxNs1804 aux_sym_5167.V.aux_sym_7037 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {y : τ → L} {w : κ → L}

theorem aux_decl_268 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := aux_decl_548 (aux_le_lem_10082 h) e le_rfl
theorem aux_lem_6517 {σ F : Type} [CommRing F] {t : σ → F} {g' : ℕ} (h : aux_sym_6190 g t) (l : g ≤ g') : aux_sym_6190 g' t :=
  h.imp fun _ u => ⟨u.1, aux_lem_6453 l u.2.1, u.2.2⟩
theorem aux_lem_31565 {g' : ℕ} (h : B.AuxStruct302 g y w) (l : g ≤ g') : B.AuxStruct302 g' y w := ⟨h.1, h.2.1.trans l, fun i => aux_lem_6517 (h.2.2 i) l⟩
theorem aux_lem_4019 (al : auxDef_9491) (h : B.AuxStruct302 g y w) (g1 : 1 ≤ g) (lam : Λ → ℚ) {n m : MvPolynomial (κ ⊕ Λ) ℤ} (a : aux_sym_388 g n)
    (b : aux_sym_388 g m) (z : ev w (fun l => (lam l : L)) m ≠ 0) :
    aux_sym_3344 ℚ (T 8 g) y (ev w (fun l => (lam l : L)) n / ev w (fun l => (lam l : L)) m) := by
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_378 w lam a.1 b.1 z
  exact (al ℚ L τ κ g y w ⟨h.1, h.2.1, fun l => (h.2.2 l).elim fun H u => toq u.1 u.2.1.1 u.2.2⟩).1 P _ (p1.trans g1) p2 aux_sym_838 aux_sym_2364
theorem of_mvpoly_card_lem_13 {σ υ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} {o : σ} {c : (σ → Fin (d + 1)) → υ} {n m : σ → MvPolynomial υ ℤ}
    (a : ∀ l, aux_sym_388 g (n l)) (b : ∀ l, aux_sym_388 g (m l)) (s : card σ ≤ g) :
    aux_sym_388 (g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1) (aux_sym_1771 o (fun μ => X (c μ)) n m) :=
  aux_lem_22836 (aux_lem_18098 (a o) (aux_lem_6453 (Nat.add_le_add_left (by simpa using Nat.pow_le_pow_right d.succ_pos s) _) (card_sum_of_mvpoly_lem_3 fun μ =>
    aux_lem_18098 (mvpoly_lem_228 _) (aux_lem_6453 (Nat.mul_le_mul_right _ s) (card_sum_of_mvpoly_lem_3 fun l => aux_lem_18098 (aux_lem_6453 (Nat.mul_le_mul_right _ (μ l).is_le) (aux_lem_20122 (a l) _))
      (aux_lem_6453 (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (aux_lem_20122 (b l) _))).2)).1)) (aux_lem_18098 (b o) (aux_lem_6453
        ((Nat.mul_le_mul s (Nat.le_add_right _ (d * g))).trans (by omega)) (card_sum_of_mvpoly_lem_3 fun l => aux_lem_20122 (b l) d).2))

theorem number_field_place_ne_zero_of_mvpoly_lem (al : auxDef_9491) (aux_sym_10622 : auxDef_4396) (sp : auxDef_12418) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.AuxStruct302 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (aux_sym_10146 : ∀ c, card (Z c) ≤ g) (aux_sym_8407 : ∀ a, aux_sym_388 g (F a))
    (aux_sym_6691 : ∀ c l, aux_sym_388 g (n c l) ∧ aux_sym_388 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), AuxNs1704 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), AuxNs3351 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ x : κ → E, AuxNs3351 w x → ¬aux_sym_6190 (T 120 g) (x ∘ S) → ev x mu (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x mu (m c l) ≠ 0) →
        (∀ p : InfinitePlace E, (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) →
          1 ≤ N * p (ev x mu (n c (o c)) / ev x mu (m c (o c)))) ∧ ∀ p : FinitePlace E,
            (∀ l, p (ev x mu (n c l) / ev x mu (m c l)) ≤ 1) → p N ≤ p (ev x mu (n c (o c)) / ev x mu (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.aux_decl_256 (aux_le_lem_4708 k g)
  choose Q aux_sym_1323 aux_sym_1492 using fun c => aux_sym_10622 ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (aux_sym_10146 c)).trans
    (aux_decl_769 1 0 ((a0 0 0).add (a0 0 0))), fun l => aux_lem_4019 al h g1 lam (aux_sym_6691 c l).1 (aux_sym_6691 c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.aux_decl_256 (aux_decl_268 le_rfl)
  generalize T 30 (T 8 g) = d at aux_sym_1323 d1
  choose t ht using fun c => aux_lem_22904 (aux_sym_1323 c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.aux_sym_373).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, aux_sym_388 g P → aux_sym_388 g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => aux_lem_32102 b _, fun _ _ x mu P => aeval_eq_of_mvpoly_lem_143 x mu _ _ P⟩
  obtain ⟨K, aux_sym_5270, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, aux_sym_388 (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * aux_sym_7356 (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      aux_decl_769 7 39 (((a0 _ _).add ((Le.add Le.aux_sym_373 ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.aux_sym_373)
    refine ⟨fun c => aux_sym_1771 (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => aux_lem_6453 s
      (of_mvpoly_card_lem_13 (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (aux_sym_6691 c l).1) (fun l => hr.1 _ (aux_sym_6691 c l).2) (aux_sym_10146 c)),
      fun Ω _ x mu c z => ?_⟩
    have := iff_of_ring_hom_lem_17 (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, aux_eq_lem_11194] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (aux_lem_31565 h (aux_le_lem_4708 _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (aux_sym_10146 c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (aux_decl_769 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [aux_lem_6453 (aux_le_lem_4708 _ _) (hr.1 _ (aux_sym_8407 none)), aux_lem_6453 (aux_le_lem_4708 _ _) (hr.1 _ (aux_sym_8407 (some a))), aux_sym_5270 c]) (by
      rintro (_ | a | c) <;> simp only [aux_sym_4299, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := aux_sym_1492 c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [aux_sym_4299, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := aux_decl_268 le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := aux_decl_268 le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, aux_sym_7098, aux_sym_9858.trans l', fun i => aux_sym_4813 _⟩,
    by positivity, aux_decl_769 1 107 ((Le.aux_decl_256 (aux_decl_769 3 39 d2)).mul (Le.aux_decl_256 (aux_sym_9858.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun x e z => ⟨fun i => z (aux_lem_6517 ((u E (.id E) x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E x mu c i).1 ((u E (.id E) x e).1.2 c)
  exact ⟨fun p b => aux_le_lem_51 p (fun μ => (aux_sym_4813 _).2 p) b this (Nat.pow_le_pow_right d.succ_pos (aux_sym_10146 c)),
    fun p b => aux_le_lem_10215 p (fun μ => (aux_sym_4813 _).1) b this _⟩

end
end AuxNs6005.AuxNs1203
