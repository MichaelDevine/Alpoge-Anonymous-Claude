module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly110
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open MvPolynomial Module aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace IntermediateFieldDerivationNs57

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_sym_5016 hG _)

private theorem aux_sym_3857 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (aux_sym_582 hG k b)

private theorem aux_le_lem_100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {m a : ℕ} (hm : 2 ≤ m)
    (ha : a ≤ 5 * m ^ 3 + (m ^ 3) ^ m) : a ≤ G^[2] m := by
  show a ≤ G (G m)
  have hX : (m + 2) ^ (m + 2) ≤ G m := hG.2 m
  have h3 : m ^ 3 ≤ G m := (Nat.pow_le_pow_left (by omega) 3).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hX)
  have h_step_16289 : m ≤ G m := aux_sym_5016 hG m
  have hX1 : 1 ≤ G m := by omega
  have h_step_26865 : G m ≤ G m ^ G m := Nat.le_self_pow (by omega) _
  have aux_sym_5406 : (m ^ 3) ^ m ≤ G m ^ G m :=
    (Nat.pow_le_pow_left h3 m).trans (Nat.pow_le_pow_right hX1 h_step_16289)
  have aux_sym_10106 : 6 ≤ (G m + 2) ^ 2 := by nlinarith
  calc a ≤ 6 * G m ^ G m := by linarith
    _ ≤ (G m + 2) ^ 2 * (G m + 2) ^ G m := Nat.mul_le_mul aux_sym_10106 (Nat.pow_le_pow_left (by omega) _)
    _ = (G m + 2) ^ (G m + 2) := by rw [← pow_add, Nat.add_comm 2 (G m)]
    _ ≤ G (G m) := hG.2 _

private theorem card_le_of_finset_lem_18 {α : Type} {_ : DecidableEq α} (A B D E F : Finset α) (c : α) :
    (A ∪ B ∪ D ∪ {c} ∪ E ∪ F).card ≤ A.card + B.card + D.card + 1 + E.card + F.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton]
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)) _
  exact Finset.card_union_le _ _

private theorem card_le_of_finset_lem_77 {α β : Type} {_ : DecidableEq β} (s : Finset α) (f : α → β) :
    (s.image f).card ≤ s.card :=
  Finset.card_image_le

private theorem iff_of_finset_lem_67 {α β : Type} {_ : DecidableEq β} {s : Finset α} {f : α → β} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b :=
  Finset.mem_image

private theorem aux_sym_10839 {α : Type} {_ : DecidableEq α} {s t : Finset α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Finset.mem_union

private theorem aux_le_lem_1970 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m : ℕ) : 2 * m + 1 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 m]

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, (aux_lem_31905 (Option τ) (Option τ) g g' H 0).1 hg hb, he⟩

private theorem aux_lem_23838 {G : ℕ → ℕ} {k m : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : aux_sym_9536 (G (G^[k] m)) y x) : aux_sym_9536 (G^[k + 1] m) y x := by
  rwa [Function.iterate_succ_apply']

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : aux_sym_9536 g y 0 :=
  ⟨X none, X_ne_zero _, (aux_lem_31905 (Option τ) (Option τ) 1 g (X none) 0).1 hg
    ((aux_lem_31905 (Option τ) (Option τ) 1 g (X none) 0).2.2.1 none), by simp⟩

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : aux_sym_9536 g y 1 := by
  have hL := aux_lem_31905 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : aux_sym_388 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (aux_lem_31905 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def aux_sym_42 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def finsetCardDef_17 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := aux_sym_42 W (T₀.equivFin.symm s)

private theorem eq_of_finset_card_lem_6 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    aux_sym_313 W (auxDef_812 T₀ s) = finsetCardDef_17 W T₀ s :=
  Subtype.ext (by simp [aux_sym_313, cardDef_55, auxDef_812, finsetCardDef_17, aux_sym_42, auxDef_271, h0 (T₀.equivFin.symm s)])

private theorem aux_eq_lem_2049 (W : ι → C) (i : ι) (h : W i ≠ 0) :
    aux_sym_313 W (Fintype.equivFin ι i).succ = aux_sym_42 W i :=
  Subtype.ext (by simp [aux_sym_313, cardDef_55, auxDef_271, h, aux_sym_42])

private theorem of_finset_lem_252 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (finsetCardDef_17 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem aux_sym_10227 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem of_finset_lem_93 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (aux_sym_6613 : m ≤ g) (i : ι)
    (h : aux_sym_9536 m (fun t : T₀ => W t) (W i)) : aux_sym_9536 g (finsetCardDef_17 W T₀) (aux_sym_42 W i) := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_step_8519 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (aux_lem_31905 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 aux_sym_6613
      ((aux_lem_31905 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 _)
  · apply Subtype.val_injective
    rw [aeval_rename, aux_sym_10227]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [finsetCardDef_17, aux_sym_42]

private def auxDef_4941 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) : AuxNs1828 where
  K := gen W
  τ := Fin T₀.card
  y := finsetCardDef_17 W T₀
  indep := of_finset_lem_252 W T₀ hind

private theorem aux_lem_26014 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (aux_sym_1508 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)))
    (h_step_35907 : aux_sym_8946.auxDef_5423 (aux_decl_605 W aux_sym_1508) (auxDef_812 T₀)) {m : ℕ} (hm : Fintype.card ι + 2 ≤ m)
    (β : Fin T₀.card → gen W) (hβ : ∀ i, aux_sym_9536 (G^[4] m) (finsetCardDef_17 W T₀) (β i)) :
    aux_sym_9536 (G^[7] m) (finsetCardDef_17 W T₀) ((aux_decl_605 W aux_sym_1508).aux_sym_10671 β) := by
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have aux_sym_1068 : ∀ k, T₀.card ≤ G^[k] m := fun k => hT.trans (aux_sym_582 hG k m)
  have h2 : 2 ≤ G^[4] m := (by omega : 2 ≤ m).trans (aux_sym_582 hG 4 m)
  have aux_sym_9871 : ∀ s, (auxDef_4941 W T₀ hind).AuxStruct302 (G^[4] m) fun l => aux_sym_1508 s ((auxDef_4941 W T₀ hind).y l) := by
    intro s
    refine ⟨(Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (aux_sym_1068 4),
      (Eq.le (by convert Fintype.card_fin T₀.card <;> rfl)).trans (aux_sym_1068 4), fun l => ?_⟩
    have h := h_step_35907 l s
    change aux_sym_1508 s (aux_sym_313 W (auxDef_812 T₀ l)) = _ at h
    change aux_sym_9536 _ (finsetCardDef_17 W T₀) (aux_sym_1508 s (finsetCardDef_17 W T₀ l))
    rw [← eq_of_finset_card_lem_6 W T₀ (fun t => hind.ne_zero t) l, h]
    split_ifs
    · exact aux_lem_12297 _ h2
    · exact aux_lem_19447 _ (by omega)
  have hD : ∀ i s, aux_sym_9536 (G^[5] m) (finsetCardDef_17 W T₀) (aux_sym_1508 s (β i)) := fun i s =>
    aux_lem_23838 (hL.2.2.2.2.2.2.2.1 (auxDef_4941 W T₀ hind) (G^[4] m) (aux_sym_1508 s) (β i) (aux_sym_9871 s) (hβ i))
  have hI : ∀ i, aux_sym_9536 (G^[5] m) (finsetCardDef_17 W T₀) (β i)⁻¹ := fun i =>
    aux_lem_23838 (hL.1 (auxDef_4941 W T₀ hind) (G^[4] m) _ _ (hβ i) (hβ i)).2.2.2.1
  have hE : ∀ i s, aux_sym_9536 (G^[6] m) (finsetCardDef_17 W T₀) (aux_sym_1508 s (β i) / β i) := fun i s => by
    rw [div_eq_mul_inv]
    exact aux_lem_23838 (hL.1 (auxDef_4941 W T₀ hind) (G^[5] m) _ _ (hD i s) (hI i)).2.1
  exact aux_lem_23838 ((hL.2.1 (auxDef_4941 W T₀ hind) (G^[6] m) (Fin T₀.card)).2
    (Matrix.of fun i j => aux_sym_1508 j (β i) / β i) (by simpa using aux_sym_1068 6) fun i j => hE i j)

end IntermediateFieldDerivationNs57

namespace IntermediateFieldDerivationNs57

variable (S : AuxNs1802) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

private theorem aeval_of_mvpoly_lem_96 {k K : Type} [Field k] [CommRing K] [Algebra k K] {r : ℕ} (t : k)
    (f : Fin (r + 1) → K) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval f (AuxNs4389.aux_sym_9076 t q) = aeval (fun o => o.elim (algebraMap k K t) f) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [AuxNs4389.aux_sym_9076]
  | add p q hp hq => simp_all [AuxNs4389.aux_sym_9076]
  | mul_X p o hp => cases o <;> simp_all [AuxNs4389.aux_sym_9076]

private theorem aux_lem_8653 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) :
    AuxNs6360 2 (aux_sym_313 (aux_sym_104 θ lam y)) (aux_sym_2394 S θ lam y j b l ε) := by
  classical
  let σ := Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)
  let e : Fin N × Fin (S.r + 1) → σ := fun aux_sym_6436 => (Fintype.equivFin _ (some (Sum.inr aux_sym_6436))).succ
  have hε : ((ε : ℕ) : ℤ).natAbs ≤ 2 ^ 0 := by
    have := ε.isLt
    simp only [Int.natAbs_natCast, pow_zero]
    omega
  have hC : aux_sym_388 0 (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.2.1 _ hε
  have aux_sym_3753 : aux_sym_388 2 (1 : MvPolynomial σ ℤ) := by
    simpa using (aux_lem_31905 σ σ 2 2 0 0).2.2.2.1 1 (by norm_num)
  by_cases h0 : y (j, l) = 0 ∨ y (j, b) = 0
  · have h_step_55390 : aux_sym_2394 S θ lam y j b l ε =
        aeval (aux_sym_313 (aux_sym_104 θ lam y)) (MvPolynomial.C ((ε : ℕ) : ℤ) : MvPolynomial σ ℤ) := by
      apply Subtype.ext
      rcases h0 with h0 | h0 <;> simp [aux_sym_2394, aux_sym_296, h0]
    exact ⟨MvPolynomial.C ((ε : ℕ) : ℤ), 1, (aux_lem_31905 σ σ 0 2 _ 0).1 (by norm_num) hC, aux_sym_3753, by simp,
      by rw [map_one, one_mul, h_step_55390]⟩
  · push_neg at h0
    obtain ⟨hl, hb⟩ := h0
    have hxl : aux_sym_313 (aux_sym_104 θ lam y) (e (j, l)) = aux_sym_296 S θ lam y j l := aux_eq_lem_2049 _ _ hl
    have hxb : aux_sym_313 (aux_sym_104 θ lam y) (e (j, b)) = aux_sym_296 S θ lam y j b := aux_eq_lem_2049 _ _ hb
    have hb' : aux_sym_296 S θ lam y j b ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hX : ∀ v : σ, aux_sym_388 1 (X v : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 1 1 0 0).2.2.1
    have hCX : aux_sym_388 1 (MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)) : MvPolynomial σ ℤ) := by
      simpa using (aux_lem_31905 σ σ 0 1 (MvPolynomial.C ((ε : ℕ) : ℤ)) (X (e (j, b)))).2.2.2.2.2.2.1 hC (hX _)
    refine ⟨X (e (j, l)) + MvPolynomial.C ((ε : ℕ) : ℤ) * X (e (j, b)), X (e (j, b)),
      (aux_lem_31905 σ σ 1 1 (X (e (j, l))) _).2.2.2.2.2.1 (hX _) hCX,
      (aux_lem_31905 σ σ 1 2 (X (e (j, b))) 0).1 (by norm_num) (hX _), ?_, ?_⟩
    · rw [aeval_X, hxb]
      exact hb'
    · rw [map_add, map_mul, aeval_X, aeval_X, aeval_C, hxl, hxb]
      simp only [aux_sym_2394, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      field_simp

private theorem aux_lem_10633 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t) {m : ℕ}
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1)) :
    aux_sym_9536 (G^[2] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (aux_sym_296 S θ lam y j l / aux_sym_296 S θ lam y j b) := by
  have aux_sym_2202 : ∀ l, aux_sym_9536 m (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (aux_sym_296 S θ lam y j l) := fun l =>
    of_finset_lem_93 _ T₀ le_rfl (some (.inr (j, l))) (aux_sym_2965 _)
  have hinv : aux_sym_9536 (G m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (aux_sym_296 S θ lam y j b)⁻¹ :=
    (hL.1 (auxDef_4941 _ T₀ hind) m _ _ (aux_sym_2202 b) (aux_sym_2202 b)).2.2.2.1
  rw [div_eq_mul_inv]
  exact aux_lem_23838 (k := 1) (hL.1 (auxDef_4941 _ T₀ hind) (G m) _ _ (aux_sym_10705 (aux_sym_2202 l) (aux_sym_5016 hG m)) hinv).2.1

private theorem of_finset_option_lem_2 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t) {m : ℕ}
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i)) (j : Fin N) (b l : Fin (S.r + 1))
    (ε : Fin 2) : aux_sym_9536 (G^[4] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (aux_sym_2394 S θ lam y j b l ε) := by
  have hq := aux_lem_10633 S θ lam y hL hG T₀ hind aux_sym_2965 j b l
  have hε : aux_sym_9536 (G^[3] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (((ε : ℕ) : ℤ) : gen (aux_sym_104 θ lam y)) :=
    aux_lem_23838 ((hL.1 (auxDef_4941 _ T₀ hind) (G^[2] m) _ _ hq hq).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact (Nat.le_of_lt_succ ε.isLt).trans Nat.one_le_two_pow))
  have h : aux_sym_9536 (G^[4] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀)
      (aux_sym_296 S θ lam y j l / aux_sym_296 S θ lam y j b + (((ε : ℕ) : ℤ) : gen (aux_sym_104 θ lam y))) :=
    aux_lem_23838 (hL.1 (auxDef_4941 _ T₀ hind) (G^[3] m) _ _ (aux_sym_10705 hq (aux_sym_5016 hG _)) hε).1
  rw [Int.cast_natCast] at h
  exact h

private theorem of_intermediate_field_finset_lem {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {g : ℕ} (hS : S.AuxNs3915 g θ)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t) {m : ℕ} (hgm : g ≤ m)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i)) (j : Fin N) (b : Fin (S.r + 1))
    (i : Fin p) (l : Fin (S.r + 1)) :
    aux_sym_9536 (G^[3] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (intermediateFieldDef_41 S θ lam y hθ j b i l) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  choose q hqb h_step_12378 using fun a => hD.2.2.2.2.2.2.2 a b l
  have h_step_39204 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  let κ := Fin S.ω.g ⊕ Option (Fin (S.r + 1))
  let w : κ → gen (aux_sym_104 θ lam y) := Sum.elim (fun a => aux_sym_1582 S θ lam y (i, a))
    fun o => o.elim (intermediateFieldAlgHomDef_3 S θ lam y hθ) fun l' => aux_sym_296 S θ lam y j l' / aux_sym_296 S θ lam y j b
  let P : MvPolynomial κ ℤ := ∑ a, X (Sum.inl a) * rename Sum.inr (q a)
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin S.ω.g)), aux_sym_388 (1 + g) (X (Sum.inl a) * rename Sum.inr (q a) :
      MvPolynomial κ ℤ) := fun a _ =>
    (aux_lem_31905 κ κ 1 g (X (Sum.inl a)) (rename Sum.inr (q a))).2.2.2.2.2.2.1
      ((aux_lem_31905 κ κ 1 1 0 0).2.2.1 _)
      ((aux_lem_31905 (Option (Fin (S.r + 1))) κ g g (q a) 0).2.2.2.2.2.2.2.2.2.1 (hqb a) _)
  have hP0 : aux_sym_388 (1 + g + S.ω.g) P := by
    simpa using ((aux_lem_31905 κ (Fin S.ω.g) (1 + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_step_12338).1
  have h_step_15217 : 1 + g + S.ω.g ≤ G^[2] m :=
    (by omega : 1 + g + S.ω.g ≤ 2 * m + 1).trans ((aux_le_lem_1970 hG m).trans (aux_sym_5016 hG _))
  have hP : aux_sym_388 (G^[2] m) P := (aux_lem_31905 κ κ _ _ P 0).1 h_step_15217 hP0
  have aux_sym_3753 : aux_sym_388 (G^[2] m) (1 : MvPolynomial κ ℤ) := by
    simpa using (aux_lem_31905 κ κ (G^[2] m) 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have aux_sym_3668 : m ≤ G^[2] m := aux_sym_582 hG 2 m
  have hw : ∀ v, aux_sym_9536 (G^[2] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (w v) := by
    rintro (a | _ | l')
    · exact of_finset_lem_93 _ T₀ aux_sym_3668 (some (.inl (i, a))) (aux_sym_2965 _)
    · exact of_finset_lem_93 _ T₀ aux_sym_3668 none (aux_sym_2965 _)
    · exact aux_lem_10633 S θ lam y hL hG T₀ hind aux_sym_2965 j b l'
  have h_step_5868 : aeval w P = intermediateFieldDef_41 S θ lam y hθ j b i l := by
    apply Subtype.ext
    rw [aux_sym_10227]
    simp only [P, map_sum, map_mul, aeval_X, aeval_rename]
    change _ = ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h_step_12378 a, aeval_of_mvpoly_lem_96]
    refine congrArg₂ (· * ·) rfl (congrArg (fun f => aeval f (q a)) (funext fun o => ?_))
    cases o <;> simp [w, intermediateFieldAlgHomDef_3, aux_sym_296]
  exact aux_lem_23838 ((hL.2.1 (auxDef_4941 _ T₀ hind) (G^[2] m) κ).1 w _ hw ⟨P, 1, hP, aux_sym_3753, by simp, by rw [map_one]; exact (one_mul _).trans h_step_5868.symm⟩)

end IntermediateFieldDerivationNs57

open Classical IntermediateFieldDerivationNs57 in
theorem card_le_of_intermediate_field_derivation_lem {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (S : AuxNs1802) (g : ℕ) (θ : S.k)
    (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (aux_sym_6910 : ∀ i, aux_sym_6190 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i))
    (aux_sym_1508 : Basis (Fin T₀.card) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (h_step_35907 : aux_sym_8946.auxDef_5423 (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508) (auxDef_812 T₀)) :
    (frames S θ lam y aux_sym_1508).card ≤ G^[20] m ∧
      (∀ β ∈ frames S θ lam y aux_sym_1508, ∀ i, AuxNs6360 2 (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x (β i)) ∧
      Field.AuxNs1384 (G^[20] m) ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x ∘ auxDef_812 T₀) (aux_sym_77 S θ lam y hθ n aux_sym_1508) := by
  have hc := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hm : 2 ≤ m := by omega
  have hr : S.r + 1 ≤ m := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans hgm
  have hT : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have aux_sym_3331 : N * (S.r + 1) ≤ m := by omega
  have hpg : p * S.ω.g ≤ m := by omega
  have aux_sym_1236 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h_step_4495 : m * m * 2 ≤ m ^ 3 := by nlinarith
  have h_step_8038 : (aux_sym_2772 S θ lam y).card ≤ m ^ 3 := by
    unfold aux_sym_2772
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc N * ((S.r + 1) * ((S.r + 1) * 2)) = N * (S.r + 1) * (S.r + 1) * 2 := by ring
      _ ≤ m * m * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul aux_sym_3331 hr)
      _ ≤ m ^ 3 := h_step_4495
  have hframes : (frames S θ lam y aux_sym_1508).card ≤ (m ^ 3) ^ m := by
    unfold frames
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.pow_le_pow_left h_step_8038 _).trans (Nat.pow_le_pow_right (by positivity) hT)
  have h_step_41701 : ∀ k ≤ 20, G^[k] m ≤ G^[20] m := fun k hk => aux_sym_3857 hG hk m
  have hx : (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x ∘ auxDef_812 T₀ = finsetCardDef_17 (aux_sym_104 θ lam y) T₀ :=
    funext (eq_of_finset_card_lem_6 _ T₀ fun t => hind.ne_zero t)
  have hmem : ∀ β ∈ frames S θ lam y aux_sym_1508, ∀ i, ∃ j b l ε, aux_sym_2394 S θ lam y j b l ε = β i := by
    intro β hβ i
    unfold frames at hβ
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hβ).1 i
    unfold aux_sym_2772 at h
    obtain ⟨q, -, hq⟩ := iff_of_finset_lem_67.1 h
    exact ⟨_, _, _, _, hq⟩
  refine ⟨(aux_le_lem_100 hG hm (by linarith [hframes])).trans (h_step_41701 2 (by norm_num)), fun β hβ i => ?_, ?_, ?_⟩
  · obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
    rw [← h]
    exact aux_lem_8653 S θ lam y j b l ε
  · refine (aux_le_lem_100 hG hm ?_).trans (h_step_41701 2 (by norm_num))
    unfold aux_sym_77
    refine (card_le_of_finset_lem_18 _ _ _ _ _ _).trans (le_trans (b := m ^ 3 + m ^ 3 + m + 1 + m + (m ^ 3) ^ m) ?_ ?_)
    · refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h_step_8038 ?_)
        ((card_le_of_finset_lem_77 _ _).trans ?_)) 1) ((card_le_of_finset_lem_77 _ _).trans ?_)) ((card_le_of_finset_lem_77 _ _).trans hframes)
      · by_cases hg0 : S.ω.g = 0
        · haveI : IsEmpty (Fin S.ω.g) := ⟨fun a => by have := a.isLt; omega⟩
          refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans (by omega)
          obtain ⟨q, -, rfl⟩ := iff_of_finset_lem_67.1 ha
          obtain ⟨q', -, rfl⟩ := iff_of_finset_lem_67.1 hb
          apply Subtype.ext
          simp [intermediateFieldDef_41]
        · have hp : p ≤ m := (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hg0)).trans hpg
          refine (card_le_of_finset_lem_77 _ _).trans ?_
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          calc N * ((S.r + 1) * (p * (S.r + 1))) = N * (S.r + 1) * (S.r + 1) * p := by ring
            _ ≤ m * m * m := Nat.mul_le_mul (Nat.mul_le_mul aux_sym_3331 hr) hp
            _ = m ^ 3 := by ring
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Nat.le_mul_of_pos_right N (Nat.succ_pos _)).trans aux_sym_3331
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hpg
    · have h1 : 1 ≤ m ^ 3 := by omega
      linarith
  · rw [hx]
    intro v aux_sym_6589
    unfold aux_sym_77 at aux_sym_6589
    rcases aux_sym_10839.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    swap
    · obtain ⟨β, hβ, rfl⟩ := iff_of_finset_lem_67.1 aux_sym_6589
      refine aux_sym_10705 (aux_lem_26014 hL hG _ T₀ hind aux_sym_1508 h_step_35907 hcard β fun i => ?_) (h_step_41701 7 (by norm_num))
      obtain ⟨j, b, l, ε, h⟩ := hmem β hβ i
      rw [← h]
      exact of_finset_option_lem_2 S θ lam y hL hG T₀ hind aux_sym_2965 j b l ε
    rcases aux_sym_10839.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    swap
    · obtain ⟨ia, -, rfl⟩ := iff_of_finset_lem_67.1 aux_sym_6589
      exact of_finset_lem_93 _ T₀ (aux_sym_582 hG 20 m) (some (.inl ia)) (aux_sym_2965 _)
    rcases aux_sym_10839.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    swap
    · obtain rfl := Finset.mem_singleton.1 aux_sym_6589
      exact of_finset_lem_93 _ T₀ (aux_sym_582 hG 20 m) none (aux_sym_2965 none)
    rcases aux_sym_10839.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    swap
    · obtain ⟨j, -, rfl⟩ := iff_of_finset_lem_67.1 aux_sym_6589
      have h1 : aux_sym_9536 m (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) 1 := aux_lem_12297 _ hm
      have hn : aux_sym_9536 (G^[1] m) (finsetCardDef_17 (aux_sym_104 θ lam y) T₀) (((n j : ℕ) : ℤ) : gen (aux_sym_104 θ lam y)) :=
        aux_lem_23838 (k := 0) ((hL.1 (auxDef_4941 _ T₀ hind) m _ _ h1 h1).2.2.2.2.2 _ (by
          rw [Int.natAbs_natCast]
          exact ((hy j).2.1.trans hgm).trans (Nat.lt_two_pow_self (n := m)).le))
      have h := aux_lem_23838 (k := 1) (hL.1 (auxDef_4941 _ T₀ hind) (G^[1] m) _ _ hn hn).2.2.2.1
      rw [Int.cast_natCast] at h
      exact aux_sym_10705 h (h_step_41701 2 (by norm_num))
    rcases aux_sym_10839.1 aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    · unfold aux_sym_2772 at aux_sym_6589
      obtain ⟨q, -, rfl⟩ := iff_of_finset_lem_67.1 aux_sym_6589
      exact aux_sym_10705 (of_finset_option_lem_2 S θ lam y hL hG T₀ hind aux_sym_2965 _ _ _ _) (h_step_41701 4 (by norm_num))
    · obtain ⟨q, -, rfl⟩ := iff_of_finset_lem_67.1 aux_sym_6589
      exact aux_sym_10705 (of_intermediate_field_finset_lem S θ lam y hL hG hS hθ T₀ hind hgm aux_sym_2965 _ _ _ _) (h_step_41701 3 (by norm_num))

end AuxNs3019.AuxNs3294.AuxNs6077
