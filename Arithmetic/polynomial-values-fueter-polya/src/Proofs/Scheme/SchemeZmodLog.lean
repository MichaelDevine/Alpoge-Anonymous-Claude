module

public import Proofs.Scheme.SchemeFinsetCard

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace aux_sym_3956

@[reducible] def aux_sym_62 {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, aux_sym_2849 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma aux_le_lem_7128 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) → aux_sym_7418}
    (G : Bool → (Fin 4 × aux_sym_5109 x w → F) → aux_sym_7418) (h : ∀ c v y, aux_sym_2804 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    aux_sym_2804 D (sumProdDef_9 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → aux_sym_7418) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, aux_sym_2804 D (f j) ≤ 2 ^ b) →
      aux_sym_2804 D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (sum_le_of_finset_lem_74 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, sumProdDef_9, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (prod_le_of_finset_lem_17 _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => aux_sym_6881 _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem of_card_lem_21 [V : Val] {E aux_sym_2821 Y aux_sym_9652 AuxStruct245 : Type} [Fintype E] [Fintype aux_sym_9652] [Fintype aux_sym_2821] [Fintype AuxStruct245]
    {S : aux_sym_10109 (AuxStruct245 → F) E aux_sym_2821 Y} {x w N i D a σ Z s s' : ℕ} {p : AuxNs841} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.AuxNs346 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.AuxNs346 i φ → S.AuxNs1374 V i)
    (Q : optionDef_97 → aux_sym_2821 → ℕ → Prop) (e : aux_sym_9652 × Y → aux_sym_5109 x w) (hw : 0 < w) (hq : card aux_sym_9652 * card AuxStruct245 + N ≤ w)
    (hm : ∀ cd : aux_sym_9652 → AuxStruct245 → F, wt (S.aux_sym_1923 cd (some false)) + wt (S.aux_sym_1923 cd (some true)) ≤ x * w)
    (hN : ∀ cd : aux_sym_9652 → AuxStruct245 → F, S.aux_sym_1701 (Q none) cd → wt (S.aux_sym_1923 cd none) ≤ N)
    (h1 : card aux_sym_9652 + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (aux_sym_9652 × E) + (x + 1) * w ≤ Z) (h4 : card (aux_sym_9652 × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card aux_sym_2821 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (aux_sym_9805 : ∀ X : Fin 4 × aux_sym_5109 x w → F, (∀ t, aux_sym_2804 D (S.aux_sym_133 i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      AuxNs2322 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.aux_sym_133 i (Q t) fun b v r => X (v, e (b, r))) : aux_sym_5642 D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (aux_sym_9652 × AuxStruct245 ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (aux_sym_62 i φ).AuxNs149 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (aux_sym_62 i φ).Le V := fun _ => hφ
  have aux_sym_3555 : S.AuxNs1374 (aux_sym_62 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have aux_sym_2443 : ∀ c v, @aux_sym_5976 (aux_sym_62 i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @aux_lem_18852 (aux_sym_62 i φ) _ _ _ _ (aux_sym_10109.card_lem_169 (V := aux_sym_62 i φ) aux_sym_3555 hw h1 h2 h3 h4 hσ c v) hs
  have aux_sym_1208 : ∀ b, @aux_sym_5976 (aux_sym_62 i φ) _ s fun X : Fin 4 × aux_sym_5109 x w → F =>
      S.aux_sym_133 i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := aux_sym_62 i φ
    refine aux_lem_18852 (aux_lem_20625 (aux_sym_10109.card_lem_37 (ι := Unit ⊕ Fin 4 × aux_sym_5109 x w) aux_sym_3555 (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => aux_sym_9419.aux_sym_353 _) 0) (le_trans ?_ hs)
    have a1 : (card aux_sym_2821 + 1) * Z * 1 ≤ (card aux_sym_2821 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card aux_sym_2821 + 2) h1
    rw [Fintype.card_prod aux_sym_9652 AuxStruct245]
    nlinarith [Nat.zero_le (card aux_sym_2821 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have aux_sym_4 := fun c v y => @aux_sym_5976.aux_sym_9458 (aux_sym_62 i φ) _ _ _ _ _ _ (aux_sym_2443 c v) ok y
  have h_step_2443 := fun b y => @aux_sym_5976.aux_sym_9458 (aux_sym_62 i φ) _ _ _ _ _ _ (aux_sym_1208 b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.aux_sym_133 i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => aux_lem_18852 ((aux_sym_2443 c v).lift' le) hs', fun b => aux_lem_18852 ((aux_sym_1208 b).lift' le) hs',
    fun c v y => ⟨@aux_sym_5976.aux_sym_2 (aux_sym_62 i φ) _ _ _ _ _ _ (aux_sym_2443 c v) ok y, (aux_sym_4 c v y).trans up⟩, fun b y => (h_step_2443 b y).trans up,
    fun _ _ _ _ _ _ => aux_sym_10109.aux_eq_lem_14706, fun _ _ _ => aux_sym_10109.aux_eq_zero_lem_1542 hm, fun X => ?_⟩
  have key : sumProdDef_9 (S.ring i (Q none) q e) (fun b X => S.aux_sym_133 i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.aux_sym_133 i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [aux_sym_10109.sum_prod_lem_27 hw hm hN X, rfl]
  rw [key]
  refine aux_sym_9805 X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (aux_le_lem_7128 _ aux_sym_4 X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (h_step_2443 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma aux_decl_373 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * aux_sym_6360 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [aux_sym_6360, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma aux_sym_7415 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have aux_sym_6544 : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have aux_sym_1186 : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have aux_sym_9490 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have aux_sym_4648 := Nat.mul_le_mul_right m aux_sym_1186
  have aux_sym_5336 := Nat.div_mul_le_self w (12 * n)
  have aux_sym_5555 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma aux_le_lem_3427 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have aux_sym_10146 := Nat.mul_le_mul_left C h2
  have aux_sym_10046 := Nat.mul_le_mul_left C' h2
  have aux_sym_4544 := Nat.mul_le_mul_right w hC
  have aux_sym_6327 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma aux_le_lem_7407 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem exists_of_scheme_card_lem {x C C' β n b J K : ℕ} {B : aux_sym_788 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, sumProdDef_5 (aux_sym_7379 := fun _ => Fin (2 ^ n)) aux_sym_389 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (aux_sym_5952 : card (AuxStruct50 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, auxDef_6598 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, aux_sym_10448, aux_sym_7584, aux_sym_10836⟩ := aux_lem_6710 (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (AuxStruct50 J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using aux_sym_5952)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → AuxStruct50 J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.aux_sym_293 enc dec).aux_le_lem_4889 (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [aux_sym_10109.aux_sym_293]
      split_ifs
      exacts [aux_sym_10836 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := aux_decl_373 x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ aux_sym_5109 x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨aux_sym_6643, aux_sym_9490, κ, aux_sym_5336, aux_sym_5555⟩ := aux_sym_7415 hb hn hm hw hx
  have aux_sym_3055 : x' * m * n = x' * w := by rw [hm]; ring
  have aux_sym_2416 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have h_step_39768 : card (Fin (x' * m) × AuxStruct297 n) = 6 * (x' * w) := by simp [← aux_sym_3055]; ring
  have aux_sym_2875 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine of_card_lem_21 (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * aux_sym_6360 w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (aux_sym_1242 κ) e aux_sym_6643 (by simpa using aux_sym_5336) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [h_step_39768, add_mul x']; omega)
    (by rw [h_step_39768]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (aux_le_lem_7407 hx aux_sym_6643 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [aux_sym_10109.sum_eq_lem_792, aux_sym_10109.sum_eq_lem_792, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => aux_sym_10448 _).trans_eq (by simp [aux_sym_3055])
  · have h' : aux_sym_9047 κ none fun c => dec (cd c) := (aux_iff_lem_227 ..).1 (by simpa only [aux_sym_10109.aux_sym_1701, aux_sym_10109.aux_sym_293, sf] using h)
    rw [aux_sym_10109.sum_eq_lem_792]
    refine (sum_le_sum fun c _ => aux_sym_7584 (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (aux_le_lem_1856 h')).trans_eq (by ring)
  have key : ∀ t, (S.aux_sym_293 enc dec).aux_sym_133 i (aux_sym_1242 κ t) (fun c v r => X (v, e (c, r))) = B.aux_sym_133 ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => aux_sym_1319 n fun r => X (v, e (c, r))) t := fun t => by
    rw [aux_sym_10109.aux_eq_lem_12330 _ hd]
    simp only [aux_sym_10109.aux_sym_133, aux_sym_788.aux_sym_133, st, aux_sym_10109.aux_sym_1701, sf, aux_iff_lem_227]
  simp only [key] at h ⊢
  have aux_sym_6317 : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, aux_sym_3055]
    exact Nat.mul_le_mul_left _ aux_sym_2416
  obtain ⟨c1, c2⟩ := aux_le_lem_3427 hC hC' aux_sym_9490 aux_sym_5555 aux_sym_6317
  convert of_scheme_card_lem hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(aux_sym_1319 n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
