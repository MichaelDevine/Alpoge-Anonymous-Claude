module
public import Proofs.MvPolynomial.MvpolyMatrixDet138
public import Proofs.MvPolynomial.MvpolyAlgHomFinset14
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816
open Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs5603 AuxNs6077.MvpolyAlgHomNs10

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem aux_lem_6966 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 m P) (h : m ≤ m') :
    aux_sym_388 m' P :=
  (aux_lem_31905 σ σ m m' P 0).1 h hP

private theorem aux_sym_10705 {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : aux_sym_9536 m y x) : aux_sym_9536 m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_lem_6966 hb h, he⟩

private theorem aux_lem_19447 {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : aux_sym_9536 m y 0 :=
  ⟨X none, X_ne_zero _, aux_lem_6966 ((aux_lem_31905 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem card_le_lem_185 (hΦ : Φ.AuxNs3915 g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem aux_sym_9024 (hΦ : Φ.AuxNs3915 g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra aux_sym_8036
    rw [if_neg aux_sym_8036] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem aux_lem_14126 (hΦ : Φ.AuxNs3915 g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    aux_sym_9536 m (finsetDef_443 c U ξ T) (Φ.D i (finsetDef_443 c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (finsetDef_443 c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact aux_lem_19447 _ (by have := hΦ.2.1; omega)
  | inr t => exact aux_sym_10705 hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem aux_lem_8653 {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : AuxNs6360 m ξ (ξ l / ξ b) ∧ AuxNs6360 m ξ (aux_sym_2394 ξ b β l) := by
  have hX : ∀ i, aux_sym_388 m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    aux_lem_6966 ((aux_lem_31905 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have h_step_26865 : aux_sym_388 m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    aux_lem_6966 ((aux_lem_31905 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((aux_lem_31905 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((aux_lem_31905 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : AuxNs6360 m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold aux_sym_2394
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, h_step_26865, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem aux_le_lem_100 (hG : aux_sym_8606 G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with h_step_53407
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have aux_sym_10106 : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact aux_sym_10106.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.aux_sym_3857 (i := 2) (j := 3) (by norm_num) le_rfl

private def mvpolyPolyOptionDef_4 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem option_aeval_eq_of_mvpoly_lem_12 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (mvpolyPolyOptionDef_4 v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold mvpolyPolyOptionDef_4
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem ne_zero_of_mvpoly_option_lem_6 {σ : Type} {v : σ → K} (aux_sym_6589 : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : mvpolyPolyOptionDef_4 v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [aux_sym_6589.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold mvpolyPolyOptionDef_4
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem poly_le_of_mvpoly_option_lem_2 {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : aux_sym_388 e H) : (mvpolyPolyOptionDef_4 v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((aux_lem_31905 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev AuxNs1888 (g : ℕ) (Φ : ω.AuxNs1344 o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // aux_sym_9536 g (finsetDef_443 c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem card_le_lem_300 (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) :
    Finite (AuxNs1888 g Φ c U T) ∧ Nat.card (AuxNs1888 g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (mvpolyFinsetSumDef_17 (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ aux_sym_388 g H
  let F : Finset K := S.biUnion fun H => (mvpolyPolyOptionDef_4 (finsetDef_443 c U ξ T) H).roots.toFinset
  have hmem : ∀ β : AuxNs1888 g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_of_mvpoly_lem_4 h_step_53716, h_step_8519, h_step_53716⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (ne_zero_of_mvpoly_option_lem_6 hΦ.2.2.2.2.1 h_step_8519), Polynomial.IsRoot,
      option_aeval_eq_of_mvpoly_lem_12]
    exact h_step_29811
  let f : AuxNs1888 g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (AuxNs1888 g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (poly_le_of_mvpoly_option_lem_2 _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := card_le_lem_185 hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (card_le_lem_266.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (AuxNs1888 g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (aux_sym_9024 hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := aux_le_lem_100 hG g

theorem alg_hom_lem_79 (hΦ : Φ.AuxNs3915 g c U T) (j : γ) :
    aux_sym_9536 g (finsetDef_443 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => h_step_8519 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (aux_lem_31905 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (finsetDef_443 c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, h_step_29811, map_zero]

theorem aux_lem_24770 (hΦ : Φ.AuxNs3915 g c U T) (l : Fin (r + 1)) :
    aux_sym_9536 g (finsetDef_443 c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem aux_lem_15820 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (ξ l / ξ b) ∧
      aux_sym_9536 (G^[2] g) (finsetDef_443 c U ξ T) (aux_sym_2394 ξ b β l) := by
  obtain ⟨-, h_step_50180, -⟩ := hL
  let E : AuxNs1828 := { K := K, τ := U ⊕ T, y := finsetDef_443 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, aux_sym_9536 (G g) E.y (ξ l) := fun l => aux_sym_10705 (hG.aux_sym_582 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.aux_le_lem_2123 g; omega
  obtain ⟨aux_sym_1386, aux_sym_5010⟩ := aux_lem_8653 hb β l h2
  exact ⟨(h_step_50180 E (G g) (Fin (r + 1))).1 ξ _ hw aux_sym_1386, (h_step_50180 E (G g) (Fin (r + 1))).1 ξ _ hw aux_sym_5010⟩

theorem aux_lem_20536 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : aux_sym_9536 m (finsetDef_443 c U ξ T) u) (i : Fin Φ.n) :
    aux_sym_9536 (G^[3] m) (finsetDef_443 c U ξ T) u⁻¹ ∧ aux_sym_9536 (G^[3] m) (finsetDef_443 c U ξ T) (Φ.D i u / u) := by
  haveI := aux_lem_26268 (k := k) (K := K)
  obtain ⟨h_step_32240, -, -, -, -, -, -, h_step_10585, -⟩ := hL
  let E : AuxNs1828 := { K := K, τ := U ⊕ T, y := finsetDef_443 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (card_le_lem_185 hΦ).trans hm
  have hinv : aux_sym_9536 (G m) E.y u⁻¹ := (h_step_32240 E m u u hu hu).2.2.2.1
  have hD : aux_sym_9536 (G m) E.y (Φ.D i u) :=
    h_step_10585 E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, aux_lem_14126 hΦ i hm⟩ hu
  have hq : aux_sym_9536 (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (h_step_32240 E (G m) _ _ hD hinv).2.1
  exact ⟨aux_sym_10705 (hG.aux_sym_3857 (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    aux_sym_10705 (hG.aux_sym_3857 (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem aux_lem_5687 (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (hΦ : Φ.AuxNs3915 g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, aux_sym_9536 m (finsetDef_443 c U ξ T) (y i)) :
    aux_sym_9536 (G^[5] m) (finsetDef_443 c U ξ T) (matrixDetDef_17 Φ y) := by
  have h_step_1308 : ∀ a t, aux_sym_9536 (G^[3] m) (finsetDef_443 c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (aux_lem_20536 hL hG hΦ hm (hy a) t).2
  obtain ⟨-, h_step_50180, -⟩ := hL
  let E : AuxNs1828 := { K := K, τ := U ⊕ T, y := finsetDef_443 c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((aux_sym_9024 hΦ).trans hm).trans (hG.aux_sym_582 3 m)
  have h := (h_step_50180 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => h_step_1308 a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) h

end AuxNs3019.AuxNs3294.AuxNs3816
