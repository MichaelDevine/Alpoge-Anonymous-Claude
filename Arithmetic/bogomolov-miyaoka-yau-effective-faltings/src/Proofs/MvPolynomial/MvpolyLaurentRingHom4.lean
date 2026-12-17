import Proofs.General.AuxLemmas744
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968

variable {g n N : ℕ} {co : Fin N → AuxNs73 n}

private def auxDef_1540 (aux_sym_8282 : Function.Injective co) (q : AuxNs73 n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co aux_sym_8282).symm ⟨q, hq⟩

private theorem aux_sym_6834 (aux_sym_8282 : Function.Injective co) (q : AuxNs73 n) (hq : q ∈ Set.range co) :
    co (auxDef_1540 aux_sym_8282 q hq) = q :=
  Equiv.apply_ofInjective_symm aux_sym_8282 ⟨q, hq⟩

private def aux_decl_573 (g : ℕ) (k : Fin (AuxNs3968.aux_sym_8337 g).card) : ℕ × ℤ := ((AuxNs3968.aux_sym_8337 g).equivFin.symm k).1

private theorem aux_injective_lem_93 (g : ℕ) : Function.Injective (aux_decl_573 g) :=
  Subtype.val_injective.comp (AuxNs3968.aux_sym_8337 g).equivFin.symm.injective

private theorem aux_eq_lem_11142 (g : ℕ) : Set.range (aux_decl_573 g) = AuxNs3968.aux_sym_8337 g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((AuxNs3968.aux_sym_8337 g).equivFin.symm k).2, fun hq => ⟨(AuxNs3968.aux_sym_8337 g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [aux_decl_573]

private theorem mem_of_card_lem_10 (hrange : Set.range co = aux_sym_8337 g n) (k : Fin (AuxNs3968.aux_sym_8337 g).card) :
    Sum.inl (aux_decl_573 g k) ∈ Set.range co := by
  rw [hrange, aux_sym_8337, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← aux_eq_lem_11142]
  exact ⟨k, rfl⟩

private def aux_sym_418 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n)
    (k : Fin (AuxNs3968.aux_sym_8337 g).card) : Fin N :=
  auxDef_1540 aux_sym_8282 _ (mem_of_card_lem_10 hrange k)

private def aux_decl_706 {A : Type} [CommRing A] (aux_sym_8282 : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : AuxNs73 n) ∈ Set.range co then z (auxDef_1540 aux_sym_8282 _ h) else 0

private def mvpolyDef_94 {τ : Type} (aux_sym_8282 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : AuxNs73 n) ∈ Set.range co then X (v (auxDef_1540 aux_sym_8282 _ h)) else 0

private theorem aeval_eq_lem_107 {τ A : Type} [CommRing A] (aux_sym_8282 : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (mvpolyDef_94 aux_sym_8282 v i j) = aux_decl_706 aux_sym_8282 (x ∘ v) i j := by
  unfold mvpolyDef_94 aux_decl_706
  split_ifs <;> simp

private abbrev auxDef_11387 (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def aux_sym_5338 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) :
    Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g + 3) → auxDef_11387 g N :=
  Sum.map (aux_sym_418 aux_sym_8282 hrange) (Sum.map (aux_sym_418 aux_sym_8282 hrange) id)

private def aux_sym_8889 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) :
    Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g) → auxDef_11387 g N :=
  Sum.elim (fun k => Sum.inl (aux_sym_418 aux_sym_8282 hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def mvpolyFinsetCardDef_7 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (auxDef_11387 g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * mvpolyDef_94 aux_sym_8282 Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (aux_sym_8889 aux_sym_8282 hrange) (T l j) * mvpolyDef_94 aux_sym_8282 (Sum.inr ∘ Sum.inl) i j

private def eqns (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) (S : Finset ℕ)
    (P₁ : Fin (aux_decl_751 g) → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (aux_decl_751 g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (auxDef_11387 g N) ℤ :=
  Sum.elim (fun i => rename (aux_sym_5338 aux_sym_8282 hrange) (P₁ i)) (Sum.elim (fun a => mvpolyFinsetCardDef_7 aux_sym_8282 hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then mvpolyDef_94 aux_sym_8282 (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem aux_sym_6714 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_388 s p) (hst : s ≤ t) :
    aux_sym_388 t p :=
  (aux_lem_31905 σ σ s t p p).1 hst h

private theorem aux_lt_lem_842 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_2166 (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_mono_lem_73 : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem aux_le_lem_2626 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_842 _).le

private theorem aux_le_lem_3660 {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact aux_mono_lem_73.iterate k (hx.trans (aux_le_lem_2626 d x'))

private theorem aux_mono_lem_63 : Monotone aux_decl_751 := fun a b h => by
  unfold aux_decl_751
  exact aux_le_lem_3660 (aux_le_lem_3660 le_rfl h) h

private theorem aux_le_lem_2533 (g n : ℕ) :
    aux_decl_751 g + n * (4 * g + 2) + n * (4 * g + 2) ≤ auxDef_1597 g n ∧ aux_decl_751 g + (4 * g + 4) ≤ auxDef_1597 g n := by
  set H := aux_decl_751 (g + n)
  have h₁ : aux_decl_751 g ≤ H := aux_mono_lem_63 (by omega)
  have h₂ : g + n ≤ H := aux_le_lem_2626 _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := aux_le_lem_2166 H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := aux_le_lem_2166 _
  have h₅ : ex (ex H) ≤ auxDef_1597 g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (aux_lt_lem_842 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem mvpoly_lem_83 {σ : Type} (s : ℕ) : aux_sym_388 s (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ s s 0 0).2.1

private theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 1 1 0 0).2.2.1 i

private theorem mvpoly_lem_66 {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : aux_sym_388 s (C m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ s s 0 0).2.2.2.1 m hm

private theorem aux_lem_16499 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 s P) : aux_sym_388 s (-P) :=
  (aux_lem_31905 σ σ s s P P).2.2.2.2.1 h

private theorem aux_lem_33424 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (hQ : aux_sym_388 s Q) :
    aux_sym_388 (s + 1) (P + Q) :=
  (aux_lem_31905 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem aux_lem_8754 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 s P) (hQ : aux_sym_388 t Q) :
    aux_sym_388 (s + t) (P * Q) :=
  (aux_lem_31905 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_sym_10023 {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 s P) (f : σ → τ) :
    aux_sym_388 s (rename f P) :=
  (aux_lem_31905 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem sum_of_mvpoly_lem_2 {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, aux_sym_388 s (f i)) : aux_sym_388 (s + t.card) (∑ i ∈ t, f i) :=
  ((aux_lem_31905 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem aux_lem_9248 {τ : Type} (aux_sym_8282 : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    aux_sym_388 1 (mvpolyDef_94 aux_sym_8282 v i j) := by
  unfold mvpolyDef_94
  split_ifs
  · simpa using mvpoly_lem_66 (σ := τ) 1 1 (by norm_num)
  · exact mvpoly_lem_226 _
  · exact mvpoly_lem_83 1

private theorem mvpoly_aeval_iff_of_card_lem {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, aux_sym_388 B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, aux_sym_388 B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact mvpoly_lem_83 B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem of_card_lem_4 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) (S : Finset ℕ)
    (P₁ : Fin (aux_decl_751 g) → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, aux_sym_388 (aux_decl_751 g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ aux_decl_751 g)
    (hT : ∀ l j, aux_sym_388 (aux_decl_751 g) (T l j)) (a) : aux_sym_388 (aux_decl_751 g + (4 * g + 4)) (eqns aux_sym_8282 hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact aux_sym_6714 (aux_sym_10023 (hP₁ i) _) (by omega)
  · have h₁ : aux_sym_388 (aux_decl_751 g + 1) (C ((small g ^ e : ℕ) : ℤ) * mvpolyDef_94 aux_sym_8282 (Sum.inl : Fin N → auxDef_11387 g N) a.1 a.2) :=
      aux_lem_8754 (mvpoly_lem_66 _ _ (by simpa using he)) (aux_lem_9248 aux_sym_8282 _ _ _)
    have h₂ := sum_of_mvpoly_lem_2 (Finset.range (4 * g + 2))
      (fun j => rename (aux_sym_8889 aux_sym_8282 hrange) (T a.2 j) * mvpolyDef_94 aux_sym_8282 (Sum.inr ∘ Sum.inl : Fin N → auxDef_11387 g N) a.1 j)
      fun j _ => aux_lem_8754 (aux_sym_10023 (hT _ _) _) (aux_lem_9248 aux_sym_8282 _ _ _)
    rw [Finset.card_range] at h₂
    have := aux_lem_33424 (aux_sym_6714 h₁ (by omega : aux_decl_751 g + 1 ≤ aux_decl_751 g + 1 + (4 * g + 2))) (aux_lem_16499 h₂)
    rw [← sub_eq_add_neg] at this
    exact aux_sym_6714 this (by omega)
  · show aux_sym_388 _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact aux_sym_6714 (aux_lem_9248 aux_sym_8282 _ _ _) (by omega)
    · exact mvpoly_lem_83 _

private theorem eq_of_ring_hom_lem_424 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : aux_sym_126 A g n) (q : AuxNs73 n) :
    (D.map ρ).aux_sym_201 q = ρ (D.aux_sym_201 q) := by
  rcases q with q | q <;> simp [aux_sym_126.aux_sym_201, aux_sym_126.map, AuxStruct209.map, AuxStruct209.c]

private theorem aux_mem_lem_981 (hrange : Set.range co = aux_sym_8337 g n) (i : Fin n) {j : ℕ} (aux_sym_1391 : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : AuxNs73 n) ∈ Set.range co := by
  rw [hrange, aux_sym_8337, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem aux_eq_lem_5650 (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) {A : Type} [CommRing A]
    (D : aux_sym_126 A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    aux_decl_706 aux_sym_8282 (D.aux_sym_201 ∘ co) i j = D.val i j := by
  unfold aux_decl_706
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [aux_sym_6834, aux_sym_126.aux_sym_201]
  · exact absurd (aux_mem_lem_981 hrange i h₀ hj) h

private theorem sum_eq_lem_643 {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    aux_sym_42 p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold aux_sym_42
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem coeff_eq_zero_of_laurent_ring_hom_lem {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : AuxStruct209 L g)
    (hC : C.AuxNs124) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : auxDef_8378 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [AuxStruct209.c, add_sub_cancel_right] at this
  simp [AuxStruct209.map, this]

private theorem finset_aeval_iff_of_mvpoly_lem (aux_sym_8282 : Function.Injective co) (hrange : Set.range co = aux_sym_8337 g n) (S : Finset ℕ)
    (P₁ : Fin (aux_decl_751 g) → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (AuxNs3968.aux_sym_8337 g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : aux_sym_126 L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u))) (eqns aux_sym_8282 hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.toAuxStruct209.aux_sym_313 (aux_decl_573 g))
        (Sum.elim (z ∘ aux_sym_418 aux_sym_8282 hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.toAuxStruct209.aux_sym_313 (aux_decl_573 g)) b) (T l j) * aux_decl_706 aux_sym_8282 z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → aux_decl_706 aux_sym_8282 z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u)) ∘ aux_sym_5338 aux_sym_8282 hrange =
      Sum.elim (ρ ∘ M.toAuxStruct209.aux_sym_313 (aux_decl_573 g)) (Sum.elim (z ∘ aux_sym_418 aux_sym_8282 hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [aux_sym_5338, aux_sym_418, aux_sym_6834, aux_sym_126.aux_sym_201, AuxStruct209.aux_sym_313]
  have h₂ : Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u)) ∘ aux_sym_8889 aux_sym_8282 hrange =
      Sum.elim (ρ ∘ M.toAuxStruct209.aux_sym_313 (aux_decl_573 g)) b := by
    funext v
    rcases v with k | k <;> simp [aux_sym_8889, aux_sym_418, aux_sym_6834, aux_sym_126.aux_sym_201, AuxStruct209.aux_sym_313]
  have h₃ : Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).aux_sym_201 ∘ co := by
    funext p
    simp [eq_of_ring_hom_lem_424]
  have h₄ : Sum.elim (ρ ∘ M.aux_sym_201 ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, mvpolyFinsetCardDef_7, map_sub, map_mul,
    map_sum, aeval_C, aeval_eq_lem_107, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [aux_eq_lem_5650 aux_sym_8282 hrange (M.map ρ) i (by simp [aux_sym_126.map, hM]) l.2]
  simp [aux_sym_126.map]

theorem aux_lem_20766 : auxDef_9147 := by
  intro aux_sym_5141 aux_sym_2087 linear aux_sym_3477 transfer g n N S₀ co hg h_step_11691 aux_sym_8282 hrange S hS
  obtain ⟨P₁, h_step_55499, hP₁⟩ :=
    aux_sym_5141.form g _ S₀ (aux_decl_573 g) hg h_step_11691 (aux_injective_lem_93 g) (aux_eq_lem_11142 g) S hS
  obtain ⟨e, T, he, h_step_44532, hT⟩ := transfer g _ S₀ (aux_decl_573 g) hg h_step_11691 (aux_injective_lem_93 g) (aux_eq_lem_11142 g)
  obtain ⟨P, hPb, hP⟩ := mvpoly_aeval_iff_of_card_lem (m := auxDef_1597 g n) (B := auxDef_1597 g n)
    (by have := (aux_le_lem_2533 g n).1; simp; omega) (eqns aux_sym_8282 hrange S P₁ e T)
    fun a => aux_sym_6714 (of_card_lem_4 aux_sym_8282 hrange S P₁ h_step_55499 e T he h_step_44532 a) (aux_le_lem_2533 g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have aux_sym_7333 : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, finset_aeval_iff_of_mvpoly_lem aux_sym_8282 hrange S P₁ e T ρ M aux_sym_7333]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.toAuxStruct209 hM.1 (z ∘ aux_sym_418 aux_sym_8282 hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have aux_sym_1515 : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, auxDef_8378 1 Φ →
      Φ ((M.toAuxStruct209.map ρ).aux_sym_262 b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.toAuxStruct209.aux_sym_313 (aux_decl_573 g)) b) (T l j) * p j =
        (small g : R) ^ e * aux_sym_42 p (Φ ((M.toAuxStruct209.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [sum_eq_lem_643 p _ (4 * g + 2) (coeff_eq_zero_of_laurent_ring_hom_lem ρ M.toAuxStruct209 hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.toAuxStruct209 b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, h_step_38058, Φ, ⟨hiso, h_step_41106⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.toAuxStruct209, hcs, by
      funext k
      simp [aux_sym_418, aux_sym_6834, aux_sym_126.aux_sym_201, AuxStruct209.aux_sym_313]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have h_step_19176 : D.val i 0 = 1 := (h_step_38058.2 i).1
      rw [aux_sym_1515 Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := h_step_41106 i l
      simp only [aux_sym_126.map, Function.comp_apply] at h₁
      rw [h₁, sum_eq_lem_643 _ _ (4 * g + 2) (coeff_eq_zero_of_laurent_ring_hom_lem ρ M.toAuxStruct209 hM.1.2.1 Φ hiso.1 l.2),
        sum_eq_lem_643 _ _ (4 * g + 2) (coeff_eq_zero_of_laurent_ring_hom_lem ρ M.toAuxStruct209 hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [aux_eq_lem_5650 aux_sym_8282 hrange D i h_step_19176 (Finset.mem_range.1 hj)]
    · rw [aux_eq_lem_5650 aux_sym_8282 hrange D i (h_step_38058.2 i).1 j.2]
      refine (h_step_38058.2 i).2.1 j ?_
      rw [show D.aux_sym_7455 = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, h_step_50177⟩ := hiff.2 ⟨u, hu⟩
    have h_step_35492 : D'.AuxNs91 := hcs.1.2.1
    have h_step_26686 : D'.aux_sym_7455 = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have aux_sym_5060 := ((aux_sym_3477 L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have h_step_23189 : (M.toAuxStruct209.map ρ).AuxNs91 := aux_sym_5060.1
    have hex := fun i => ((aux_sym_2087 R g _ h_step_23189).2 _ (aux_sym_5060.2 i)).2.2.2.2.2 D' 1 Φ h_step_35492 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨h_step_35492, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ aux_sym_8337 g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show aux_sym_126.aux_sym_201 _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [aux_sym_8337, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← aux_eq_lem_11142] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : aux_sym_418 aux_sym_8282 hrange k = p := aux_sym_8282 ((aux_sym_6834 aux_sym_8282 _ _).trans hq.symm)
      have h₁ := congrFun h_step_50177 k
      simp only [AuxStruct209.aux_sym_313, Function.comp_apply, hk] at h₁
      simpa [aux_sym_126.aux_sym_201] using h₁
    · rw [aux_sym_8337, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : aux_decl_706 aux_sym_8282 z i j = z p := by
        unfold aux_decl_706
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (aux_sym_8282 ((aux_sym_6834 aux_sym_8282 _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg h_step_35492).2 (M.toAuxStruct209.map ρ) 1 Φ (aux_decl_706 aux_sym_8282 z i) h_step_23189 hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [h_step_26686] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← aux_sym_1515 Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
