import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.NumberField.NumberFieldMvpolyMatrixLe6
import Proofs.Galois.GaloisIntermediateFieldValuation2

set_option autoImplicit false
namespace AuxNs6005.AuxNs1203
end AuxNs6005.AuxNs1203
namespace AuxNs3345.AuxNs1203
open AuxNs6005 AuxNs6005.AuxNs1203
export AuxNs6005.AuxNs1203 (aeval_eq_of_mvpoly_lem_45 aeval_eq_of_mvpoly_ring_hom_lem_8 aeval_eq_of_mvpoly_lem_143 ev aux_sym_4299 aux_sym_7753 aux_eq_lem_11194 aux_sym_4673 aux_sym_3308 det_prod_eq_of_ring_hom_lem aux_sym_7356 aux_lem_22904 aux_sym_1771 iff_of_ring_hom_lem_17 aux_sym_9773 aux_le_lem_10215 aux_le_lem_51 aux_eq_lem_157 le_of_place_lem_46 aux_lem_15138 aux_decl_268 aux_lem_6517 aux_lem_31565 aux_lem_4019 of_mvpoly_card_lem_13 number_field_place_ne_zero_of_mvpoly_lem aux_sym_9586 aux_sym_7649)
open MvPolynomial aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 AuxNs3482.C.AuxNs1804 aux_sym_5167.V.aux_sym_7037 NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem aux_sym_747 {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = aux_sym_9773 p) {s : σ → K} {s' : σ → E} {ξ : K} {aux_sym_444 : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' aux_sym_444 = f ξ) (h : aux_sym_9734 (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p aux_sym_444 ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [aux_sym_9015.comap_lem_5, ← x, ← y, ← aux_sym_9015.comap_lem_5, o] at h
    obtain ⟨t, e⟩ := ((aux_sym_9773 p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (aux_sym_444 ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem number_field_place_ne_zero_of_mvpoly_lem_4 {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : auxDef_9491) (aux_sym_10622 : auxDef_4396) (sp : auxDef_12418) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.AuxStruct302 g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (aux_sym_10146 : ∀ c, card (Z c) ≤ g) (aux_sym_8407 : ∀ a, aux_sym_388 g (F a))
    (aux_sym_6691 : ∀ c l, aux_sym_388 g (n c l) ∧ aux_sym_388 g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), AuxNs1704 (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), AuxNs3351 w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      AuxNs3351 w x → ¬aux_sym_6190 (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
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
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (aux_lem_6517 ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => aux_le_lem_51 p (fun μ => (up j (aux_sym_4813 _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (aux_sym_10146 c)),
    fun p b => aux_le_lem_10215 p (fun μ => (up j (aux_sym_4813 _)).1) b this _⟩
theorem ht (al : auxDef_9491) (aux_sym_10622 : auxDef_4396) (lo : aux_sym_672) (sp : auxDef_12418) (aux_sym_4711 : auxDef_2625) (aux_sym_8277 : numberFieldMvpolyDetDef) (ms : numberFieldPlaceFinrankDef_62) : aux_sym_6091 := by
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
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, aux_sym_3759, aux_sym_10678, s2, aux_sym_7098⟩ := number_field_place_ne_zero_of_mvpoly_lem_4 al aux_sym_10622 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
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
  have τ : E₀ →+* aux_sym_7787 := (IsAlgClosed.lift : E₀ →ₐ[ℚ] aux_sym_7787)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ aux_sym_7216 H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans aux_sym_7216
  have aux_sym_1531 := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, h_step_28677, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* aux_sym_7787) (h_step_28677 : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp h_step_28677 ∧ (∀ i, σ (ξ i) = algebraMap K.F aux_sym_7787 (x i)) ∧
        Module.finrank ℚ E + aux_sym_10004.numberFieldLogDef_14 E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := aux_sym_4711 E₀ τ K _ Δ d0 dl aux_sym_7216
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F aux_sym_7787, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have aux_sym_9368 : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F aux_sym_7787 (aeval x P) := fun P => by rw [aeval_eq_of_mvpoly_lem_45, aeval_eq_of_mvpoly_lem_45, _root_.funext x1]
  have aux_sym_3929 : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F aux_sym_7787 (a i)) → aux_sym_10004.aux_sym_2211 a = aux_sym_10004.aux_sym_2211 b := fun a b h =>
    (AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 _ a).symm.trans ((congrArg aux_decl_372 (_root_.funext h).symm).trans (AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 σ b))
  replace s1 := fun l => up h_step_28677 (s1 l)
  replace s2 := s2 E h_step_28677
  replace aux_sym_7098 := aux_sym_7098 E h_step_28677
  obtain ⟨m, hm⟩ : ∃ m, h_step_28677 ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have aux_sym_3558 : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq h_step_28677.toRatAlgHom h_step_28677.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 aux_sym_7098
  have aux_sym_9616 : ∀ P, aeval (Sum.elim (fun i => (x i : aux_sym_7787)) (σ.comp h_step_28677 ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((aeval_eq_of_mvpoly_ring_hom_lem_8 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : aux_sym_7787) from _root_.funext x1, ← hm]; rfl)).symm
  have aux_sym_647 : ∀ i, aux_sym_10004.aux_sym_2211 ![1, ξ i] ≤ H := fun i => (aux_sym_3929 _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : AuxNs3351 w ξ := fun P v => (map_eq_zero σ).1 ((@aux_sym_9368 (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬aux_sym_6190 (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F aux_sym_7787)).1 (by
    rw [← aeval_rename, ← @aux_sym_9368 (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := aux_decl_268 le_rfl
  obtain ⟨v0, v1⟩ := aux_sym_7098 ξ y fun v => z (aux_lem_6517 v ((aux_decl_548 l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [aux_sym_9616]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => aux_sym_9616 (p a i), show aux_decl_372 (fun i => σ (ev ξ (m ∘ inl) (p a i))) = aux_sym_10004.aux_sym_2211 fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (AuxNs3482.C.AuxNs5729.aux_eq_lem_7967 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((aux_sym_10004.aux_eq_lem_6960 _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    aux_sym_3929 (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => aux_sym_9368 (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((aux_sym_4350 ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [aux_sym_10146]; exact aux_sym_7753 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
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
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (aux_sym_8277 E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (aux_decl_769 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => aux_decl_548 ((aux_sym_3558 l).trans l1)) n0
      (aux_decl_548 (n'.trans l1)) s1 (fun β i => aux_lem_6453 (aux_le_lem_4708 _ _) (c2 β i)) H0 (fun i => aux_sym_647 _) (fun v => z (aux_lem_6517 v ((aux_decl_268 le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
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
    obtain ⟨O, o⟩ := aux_sym_10725.aux_lem_5192 σ (aux_sym_9773 P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F aux_sym_7787)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, aux_sym_747 P o (fun k => aux_sym_9368 (s a k)) (aux_sym_9368 η) b⟩
  have aux_sym_8407 := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => aux_sym_647 i
  have aux_sym_6691 : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (aux_decl_769 2 161 (((Le.aux_decl_256 (aux_decl_268 le_rfl)).mul (Le.aux_decl_256 (aux_decl_268 l1))).add
    (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_decl_548 (aux_sym_10678.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at aux_sym_8407
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have aux_sym_5404 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 aux_sym_6691) aux_sym_1531
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at aux_sym_5404
  linarith only [aux_sym_8407, aux_sym_5404, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end AuxNs3345.AuxNs1203
