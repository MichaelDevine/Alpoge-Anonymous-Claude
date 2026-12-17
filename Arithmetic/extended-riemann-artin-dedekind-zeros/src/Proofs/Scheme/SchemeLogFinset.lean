module
public import Proofs.Scheme.SchemeFinsetCard2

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

private lemma sum_le_of_card_lem_6 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → aux_sym_7418} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, aux_sym_2804 D (f i) ≤ 2 ^ b) : aux_sym_2804 D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc aux_sym_2804 D (∑ i, f i) ≤ ∑ i, aux_sym_2804 D (f i) := sum_le_of_finset_lem_74 _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma card_prod_le_lem_9 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → aux_sym_7418} (hb : ∀ i, aux_sym_2804 D (f i) ≤ 2 ^ b) :
    aux_sym_2804 D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc aux_sym_2804 D (∏ i, f i) ≤ ∏ i, aux_sym_2804 D (f i) := prod_le_of_finset_lem_17 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => aux_sym_6881 _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma aux_le_lem_7128 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ aux_sym_5109 x w ⊕ Bool × aux_sym_5109 (x + 1) w → F) → aux_sym_7418}
    (G : Bool → (Fin 4 × aux_sym_5109 x w → F) → aux_sym_7418) (h : ∀ c v y, aux_sym_2804 D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    aux_sym_2804 D (sumProdDef_9 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : aux_sym_2804 D (sumProdDef_9 A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show aux_sym_2804 D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → aux_sym_5109 (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine sum_le_of_card_lem_6 (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine sum_le_of_card_lem_6 ?_ fun θ => ?_
    · simp
    refine sum_le_of_card_lem_6 ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact card_prod_le_lem_9 (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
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
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := aux_sym_9652 × AuxStruct245 ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (aux_sym_62 i φ).Le V := fun _ => hφ
  have h_step_6258 : (aux_sym_62 i φ).AuxNs149 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.AuxNs1374 (aux_sym_62 i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have aux_sym_2443 : ∀ c v, aux_sym_5976 (V := aux_sym_62 i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    aux_lem_18852 (V₀ := aux_sym_62 i φ) (aux_sym_10109.card_lem_169 (V := aux_sym_62 i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have aux_sym_1208 : ∀ b, aux_sym_5976 (V := aux_sym_62 i φ) s fun X : Fin 4 × aux_sym_5109 x w → F =>
      S.aux_sym_133 i (Q (some b)) fun aux_sym_3452 v r => X (v, e (aux_sym_3452, r)) := by
    intro b
    have h := aux_sym_10109.card_lem_37 (V := aux_sym_62 i φ) (ι := Unit ⊕ (Fin 4 × aux_sym_5109 x w)) hR (Q (some b))
      (y := fun X aux_sym_3452 v r => X (.inr (v, e (aux_sym_3452, r)))) fun aux_sym_3452 v r => Comp.aux_sym_9419.aux_sym_353 _
    refine aux_lem_18852 (V₀ := aux_sym_62 i φ) (@aux_lem_20625 (aux_sym_62 i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card aux_sym_2821 + 1) * Z * 1 ≤ 10 ^ 6 * (card aux_sym_2821 + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card aux_sym_2821 + 2) * (card aux_sym_9652 + 1) ≤ (card aux_sym_2821 + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card aux_sym_9652 * card AuxStruct245 ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.aux_sym_133 i (Q (some b)) fun aux_sym_3452 v r => X (v, e (aux_sym_3452, r)),
    fun c v => aux_lem_18852 (aux_sym_5976.lift' hle (aux_sym_2443 c v)) hs', fun b => aux_lem_18852 (aux_sym_5976.lift' hle (aux_sym_1208 b)) hs',
    fun c v y => ⟨aux_sym_5976.aux_sym_2 (V := aux_sym_62 i φ) (aux_sym_2443 c v) h_step_6258 y,
      (aux_sym_5976.aux_sym_9458 (V := aux_sym_62 i φ) (aux_sym_2443 c v) h_step_6258 y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (aux_sym_5976.aux_sym_9458 (V := aux_sym_62 i φ) (aux_sym_1208 b) h_step_6258 y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => aux_sym_10109.aux_eq_lem_14706 h h' hy, fun c v y h b j hj => aux_sym_10109.aux_eq_zero_lem_1542 hm h b j hj, fun X => ?_⟩
  have hX : sumProdDef_9 (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.aux_sym_133 i (Q (some b)) fun aux_sym_3452 v r => X (v, e (aux_sym_3452, r))) X =
      fun t => S.aux_sym_133 i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact aux_sym_10109.sum_prod_lem_27 hw hm hN X
    | some b => rfl
  rw [hX]
  refine aux_sym_9805 X fun t => ?_
  cases t with
  | none =>
    have h := aux_le_lem_7128 (D := D) (fun b X => S.aux_sym_133 i (Q (some b)) fun aux_sym_3452 v r => X (v, e (aux_sym_3452, r)))
      (fun c v y => aux_sym_5976.aux_sym_9458 (V := aux_sym_62 i φ) (aux_sym_2443 c v) h_step_6258 y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (aux_sym_5976.aux_sym_9458 (V := aux_sym_62 i φ) (aux_sym_1208 b) h_step_6258 X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma aux_decl_373 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * aux_sym_6360 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * aux_sym_6360 w := by rw [mul_pow]; rfl

lemma aux_sym_7415 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have aux_sym_5336 := Nat.div_mul_le_self w (12 * n)
  have aux_sym_5555 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma aux_le_lem_3427 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma aux_le_lem_7407 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem exists_of_scheme_card_lem {x C C' β n b J K : ℕ} {B : aux_sym_788 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, sumProdDef_5 (aux_sym_7379 := fun _ => Fin (2 ^ n)) aux_sym_389 ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (aux_sym_5952 : card (AuxStruct50 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, auxDef_6598 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have h_step_40982 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, h_step_12338, h_step_9646, hnone, hτ⟩ := aux_lem_6710 (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (AuxStruct50 J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := AuxStruct50 J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using aux_sym_5952)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, h_step_4402, h_step_28861⟩ := (S.aux_sym_293 enc (Function.invFun enc)).aux_le_lem_4889 (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [aux_sym_10109.aux_sym_293]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, h_step_4402, fun V D i w x' hφ hD h_step_36821 h_step_17377 hx' => ?_⟩
  obtain ⟨m, rfl⟩ := h_step_36821
  obtain ⟨hw0, h_step_504, κ, h_step_9480, h_step_38926⟩ := aux_sym_7415 hb hn rfl h_step_17377 hx'
  obtain ⟨σ, hσ1, hσ2⟩ := aux_decl_373 x (n * m)
  have e : Fin (x' * m) × Fin n ≃ aux_sym_5109 x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have aux_sym_1930 : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have h_step_18399 : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have h_step_29246 : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) h_step_9480
  refine of_card_lem_21 (aux_sym_9652 := Fin (x' * m)) (AuxStruct245 := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * aux_sym_6360 (n * m)) hφ ?hD h_step_28861 (aux_sym_1242 κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?aux_sym_9805
  case hD => exact fun y => (h_step_4402 y).trans (by exact_mod_cast hD)
  case hq => simpa using h_step_9480
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) aux_sym_1930]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * aux_sym_6360 (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact aux_le_lem_7407 hx' hw0 (by unfold aux_sym_6360; positivity)
  case hm =>
    intro cd
    rw [aux_sym_10109.sum_eq_lem_792, aux_sym_10109.sum_eq_lem_792, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => h_step_9646 _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd aux_sym_8854
    have hA : aux_sym_9047 κ none fun b => Function.invFun enc (cd b) :=
      (aux_iff_lem_227 κ none _).1 fun k => by simpa [aux_sym_10109.aux_sym_1701, aux_sym_10109.aux_sym_293, hfl] using aux_sym_8854 k
    rw [aux_sym_10109.sum_eq_lem_792]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (aux_le_lem_1856 hA)
      _ = 8 * (n * κ) := by ring
  case aux_sym_9805 =>
    intro X hX
    have hW : ∀ t, (S.aux_sym_293 enc (Function.invFun enc)).aux_sym_133 i (aux_sym_1242 κ t) (fun b v r => X (v, e (b, r))) =
        B.aux_sym_133 ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => aux_sym_1319 n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.aux_eq_lem_12330 hde]
      unfold aux_sym_10109.aux_sym_133 aux_sym_788.aux_sym_133
      refine Finset.sum_congr rfl fun st _ => ?_
      have aux_sym_8854 : S.aux_sym_1701 (aux_sym_1242 κ t) st ↔ aux_sym_9047 κ t st := by
        rw [← aux_iff_lem_227]; simp only [aux_sym_10109.aux_sym_1701, hfl]
      simp only [aux_sym_8854]
      congr 1
      exact Finset.prod_congr rfl fun b _ => h_step_12338 _ _ _
    simp only [hW] at hX ⊢
    have h_step_27145 := aux_le_lem_3427 (N := x' * m) (L := n * κ) hC hC' h_step_504 h_step_38926 hxm
    have h := of_scheme_card_lem (D := D) (i := i) (κ := κ) (p := auxDef_6937 (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [auxDef_6937, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact h_step_27145.1)
      (by simpa [auxDef_6937] using hxm)
      (by simp only [auxDef_6937, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact h_step_27145.2)
      (fun b v => aux_sym_1319 n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(aux_sym_1319 n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨h_step_32407, h13⟩ b
      exact ⟨fun r => h_step_32407 _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun aux_sym_1028 => (h aux_sym_1028.1).1 aux_sym_1028.2, e.surjective.forall.2 fun aux_sym_1028 => (h aux_sym_1028.1).2 aux_sym_1028.2⟩

end aux_sym_3956
end
end aux_sym_4249.AuxNs385
