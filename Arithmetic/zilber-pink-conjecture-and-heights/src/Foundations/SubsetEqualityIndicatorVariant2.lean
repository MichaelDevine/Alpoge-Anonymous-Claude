module
public import Foundations.Finset.FinsetEqZero2
public import Mathlib.Data.Nat.Choose.Sum
public import Foundations.Finset.FinsetSumProdLe2
public import Foundations.Finset.FinsetEq2
public import Foundations.ZMod.ZmodFinsetSum2
public import Foundations.TensorRestriction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Foundations.LinearMap.LinearMapFinsetCardLe2
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : aux_decl_822 K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def aux_decl_215 (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  aux_sym_294 (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def aux_sym_7356 (φ : aux_decl_822 K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (aux_sym_5630 (aux_decl_215 K Bool Q))) / Real.log 2

lemma aux_sym_5458.aux_lem_2618 (h : aux_sym_5458 φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (aux_sym_5630 (aux_decl_215 K X Q)) ≤ φ (aux_sym_5630 (aux_decl_215 K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.aux_sym_60 (fun _ => e) fun x => by simp [aux_decl_215, e.injective.eq_iff]

lemma aux_sym_5458.subsetEqualityIndicator_value_fin_fun (h : aux_sym_5458 φ) (n Q) :
    φ (aux_sym_5630 (aux_decl_215 K (Fin n → X) Q)) = φ (aux_sym_5630 (aux_decl_215 K X Q)) ^ n := by
  rw [← h.pow]
  congr 2
  funext z
  simp only [aux_sym_9569, aux_decl_215, prod_eq_lem_128, funext_iff]
  congr 1
  exact propext ⟨fun H i u hu v aux_sym_6589 => H u hu v aux_sym_6589 i, fun H u hu v aux_sym_6589 i => H i u hu v aux_sym_6589⟩

lemma aux_sym_5458.one_le_subsetEqualityIndicator_value (h : aux_sym_5458 φ) [Nonempty X] (Q) : 1 ≤ φ (aux_sym_5630 (aux_decl_215 K X Q)) :=
  h.aux_sym_95 _ (fun _ => Classical.arbitrary X) (by simp [aux_decl_215, aux_sym_294])

lemma aux_sym_5458.subsetLogPrice_nonneg (h : aux_sym_5458 φ) (Q) : 0 ≤ aux_sym_7356 φ Q :=
  div_nonneg (Real.log_nonneg (h.one_le_subsetEqualityIndicator_value (X := Bool) Q)) (Real.log_nonneg one_le_two)

lemma aux_sym_5458.subsetEqualityIndicator_value_bool (h : aux_sym_5458 φ) (Q) : φ (aux_sym_5630 (aux_decl_215 K Bool Q)) = 2 ^ aux_sym_7356 φ Q := by
  rw [aux_sym_7356, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (by linarith [h.one_le_subsetEqualityIndicator_value (X := Bool) Q])]

lemma aux_sym_5458.aux_eq_lem_1567 (h : aux_sym_5458 φ) [Nonempty X] (Q) :
    φ (aux_sym_5630 (aux_decl_215 K X Q)) = (Fintype.card X : ℝ) ^ aux_sym_7356 φ Q := by
  have s0 := h.subsetLogPrice_nonneg Q
  have hp : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → (t ^ aux_sym_7356 φ Q) ^ k = (t ^ k) ^ aux_sym_7356 φ Q := fun t k ht => by
    rw [← Real.rpow_mul_natCast ht, mul_comm, Real.rpow_natCast_mul ht]
  have key : ∀ n : ℕ, ∃ k : ℕ, (2 : ℝ) ^ k ≤ (Fintype.card X : ℝ) ^ n ∧
      (Fintype.card X : ℝ) ^ n ≤ 2 ^ (k + 1) ∧ (2 ^ aux_sym_7356 φ Q) ^ k ≤ φ (aux_sym_5630 (aux_decl_215 K X Q)) ^ n ∧
      φ (aux_sym_5630 (aux_decl_215 K X Q)) ^ n ≤ 2 ^ aux_sym_7356 φ Q * (2 ^ aux_sym_7356 φ Q) ^ k := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_ne_zero n (Fintype.card_ne_zero (α := X)))
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)
    refine ⟨_, by exact_mod_cast h1, by exact_mod_cast h2.le, ?_, ?_⟩
    · rw [← h.subsetEqualityIndicator_value_bool, ← h.subsetEqualityIndicator_value_fin_fun, ← h.subsetEqualityIndicator_value_fin_fun]
      exact h.aux_lem_2618 (by simpa using h1) Q
    · rw [← h.subsetEqualityIndicator_value_bool, ← pow_succ', ← h.subsetEqualityIndicator_value_fin_fun, ← h.subsetEqualityIndicator_value_fin_fun]
      exact h.aux_lem_2618 (by simpa using h2.le) Q
  apply le_antisymm
  · refine aux_le_lem_2390 (C := 2 ^ aux_sym_7356 φ Q) 0 (by positivity) fun n => ?_
    obtain ⟨k, h1, -, -, h4⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hp _ _ zero_le_two]
    exact Real.rpow_le_rpow (by positivity) h1 s0
  · refine aux_le_lem_2390 (C := 2 ^ aux_sym_7356 φ Q) 0 (by linarith [h.one_le_subsetEqualityIndicator_value (X := X) Q]) fun n => ?_
    obtain ⟨k, -, h2, h3, -⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    calc _ ≤ ((2 : ℝ) ^ (k + 1)) ^ aux_sym_7356 φ Q := Real.rpow_le_rpow (by positivity) h2 s0
      _ = 2 ^ aux_sym_7356 φ Q * (2 ^ aux_sym_7356 φ Q) ^ k := by rw [← hp _ _ zero_le_two, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma subsetLogPrice_triple (u v w : V) : aux_sym_7356 φ {u, v, w} = g φ u v w := by
  have : aux_decl_215 K Bool {u, v, w} = aux_sym_3790 K Bool u v w := by
    funext x
    simp only [aux_decl_215, aux_sym_3790]
    congr 1
    apply propext
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    grind
  simp only [aux_sym_7356, g, this]
lemma aux_sym_7856 (u v : V) : aux_sym_7356 φ {u, v} = d φ u v := by
  rw [d, ← subsetLogPrice_triple, insert_eq_of_mem (mem_singleton_self v)]
lemma aux_eq_lem_7566 (ha : a ∈ Q) (x : V → X) :
    aux_decl_215 K X (insert c Q) x = aux_sym_294 (x a = x c) * aux_decl_215 K X Q x := by
  rw [aux_decl_215, aux_decl_215, aux_eq_lem_2442]
  congr 1
  simp only [mem_insert, eq_iff_iff]
  grind
lemma aux_sym_5458.subsetLogPrice_insert_le (h : aux_sym_5458 φ) (ha : a ∈ Q) (c) : aux_sym_7356 φ (insert c Q) ≤ d φ a c + aux_sym_7356 φ Q := by
  apply aux_lem_30150
  rw [← h.subsetEqualityIndicator_value_bool (insert c Q), show aux_decl_215 K Bool (insert c Q) = fun x => aux_sym_294 (x a = x c) *
    aux_decl_215 K Bool Q x from funext (aux_eq_lem_7566 ha)]
  have := h.aux_le_lem_4727 _ _ (h.aux_le_lem_3608 (r := 1) (by simp) a c id id) (h.subsetEqualityIndicator_value_bool Q).le
  rw [one_mul] at this
  exact this

omit [Fintype X] in
lemma AuxNs451.sum_restricts_mul_subsetEqualityIndicator_univ {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, AuxNs451 (S t) T) :
    AuxNs451 (∑ t, S t) (aux_sym_6806 (aux_decl_215 K ι univ) T) :=
  AuxNs451.name (Z := fun _ => Y) (fun _ p => (p.1, p.2))
    (fun t => (h t).trans (AuxNs451.sub' (fun _ y => y) fun y => by simp [aux_sym_6806, aux_decl_215, aux_sym_294]))
    fun z hz v => by
      by_contra aux_sym_6589
      apply hz
      simp only [aux_sym_6806, aux_decl_215, aux_sym_294]
      rw [if_neg (by simp only [mem_univ, true_implies, not_forall]; exact ⟨v, default, aux_sym_6589⟩),
        zero_mul]

lemma aux_sym_5458.pull (h : aux_sym_5458 φ) (σ : W → V) :
    ∃ ψ : aux_decl_822 K W → ℝ, aux_sym_5458 ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : aux_sym_5458 fun S : aux_decl_822 K W => φ (aux_sym_5630 (push σ S.f)) :=
    { mono := fun S T H => h.aux_sym_81 (AuxNs451.push σ H)
      add := fun X _ F G => h.add _ (push σ F) (push σ G)
      zero := fun X _ => h.zero _
      one := by
        show φ (aux_sym_5630 (push σ fun _ : W → Unit => (1 : K))) = 1
        rw [← h.one]
        exact le_antisymm (h.aux_sym_60 (fun _ _ => ()) fun _ => rfl)
          (h.aux_sym_60 (fun _ _ _ => ()) fun _ => rfl)
      mul := fun S T => by
        show φ (aux_sym_5630 (push σ (aux_sym_6806 S.f T.f))) = φ (aux_sym_5630 (push σ S.f)) * φ (aux_sym_5630 (push σ T.f))
        rw [← h.mul']
        exact le_antisymm (h.aux_sym_60 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
          (h.aux_sym_60 (fun _ y w => (y.1 w, y.2 w)) fun _ => rfl) }
  refine ⟨_, hψ, fun a b => le_antisymm (aux_lem_30150 ?_) (aux_lem_30150 ?_)⟩ <;> unfold d
  · rw [← hψ.tripleEqualityIndicator_value_bool]
    show φ (aux_sym_5630 (push σ (aux_sym_3790 K Bool a b b))) ≤ _
    have e : push σ (aux_sym_3790 K Bool a b b) = fun z : V → W → Bool => aux_sym_294 (z (σ a) a = z (σ b) b) := by
      funext z
      simp only [push, aux_sym_3790, and_self]
    rw [e]
    have := h.aux_le_lem_3608 (r := 1) (by simp) (σ a) (σ b) (fun f : W → Bool => f a) fun f => f b
    rw [one_mul] at this
    exact this
  · rw [← h.tripleEqualityIndicator_value_bool, ← hψ.tripleEqualityIndicator_value_bool]
    exact h.aux_sym_60 (fun _ x _ => x) fun _ => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma aux_lem_31511 {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  classical
  have eA : ∀ B : Sub k i, Fin i ≃ {a // a ∈ B.1} := fun B =>
    (Fintype.equivFinOfCardEq (by simp [B.2])).symm
  have eB : ∀ B : Sub k i, Fin j ≃ {a // a ∉ B.1} := fun B => (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, B.2, Fintype.card_fin]; omega)).symm
  refine ⟨fun B => ((eA B).sumCongr (eB B)).trans (Equiv.sumCompl _), fun B t => ?_⟩
  rcases t with t | t
  · simpa using (eA B t).2
  · simpa using (eB B t).2
lemma prod_add_eq_sum_subsets_by_card (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  classical
  rw [Fintype.prod_add, ← Fintype.sum_fiberwise fun B : Finset (Fin k) =>
    (⟨#B, Nat.lt_succ_of_le ((card_le_univ B).trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1))]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun B => by simp [Fin.ext_iff]) _ _ fun B => ?_
  rw [prod_ite]
  congr 2 <;> ext <;> simp
lemma prod_ite_eq_mul_of_sum_equiv {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k}
    (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft) (F G : Fin k → K) :
    (∏ t, if t ∈ B.1 then F t else G t) = (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Fintype.prod_congr _ _ fun t => ?_ <;> simp [hE]
lemma aux_lem_14735 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_pos h)

lemma aux_sym_5458.add_value_le_two_rpow_subsetLogPrice_add (h : aux_sym_5458 φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (aux_sym_5630 F) ≤ 2 ^ A)
    (hG : φ (aux_sym_5630 G) ≤ 2 ^ A) : φ (aux_sym_5630 (F + G)) ≤ 2 ^ (aux_sym_7356 φ univ + A) := by
  refine aux_le_lem_2390 (C := 1) 1 (by positivity) fun n => ?_
  rw [← h.pow, one_mul, pow_one]
  refine (h.aux_lem_504 (b := (2 ^ (aux_sym_7356 φ univ + A)) ^ n) (fun j : Fin (n + 1) =>
      ∑ B : Sub n j, fun z : V → Fin n → X =>
        ∏ i, if i ∈ B.1 then F (fun v => z v i) else G fun v => z v i)
    (fun z => by simp only [Finset.sum_apply]; exact prod_add_eq_sum_subsets_by_card n _ _) fun j => ?_).trans_eq
    (by simp)
  have hj := j.isLt
  obtain ⟨E, hE⟩ := aux_lem_31511 (show n = j + (n - j) by omega)
  have := aux_lem_14735 (show (j : ℕ) ≤ n by omega)
  refine (h.aux_sym_81 (AuxNs451.sum_restricts_mul_subsetEqualityIndicator_univ (T := aux_sym_6806 (aux_sym_9569 j F) (aux_sym_9569 (n - j) G)) fun B =>
    AuxNs451.sub' (fun _ (x : Fin n → X) => (fun t => x (E B (.inl t)), fun t => x (E B (.inr t))))
    fun z : V → Fin n → X =>
      prod_ite_eq_mul_of_sum_equiv (hE B) (fun i => F fun v => z v i) fun i => G fun v => z v i)).trans ?_
  have e : ((2 : ℝ) ^ (aux_sym_7356 φ univ + A)) ^ n =
      (2 ^ aux_sym_7356 φ univ) ^ n * ((2 ^ A) ^ (j : ℕ) * (2 ^ A) ^ (n - j)) := by
    rw [Real.rpow_add two_pos, mul_pow, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [h.mul', h.mul', h.pow, h.pow, h.aux_eq_lem_1567, e]
  refine mul_le_mul ?_ (mul_le_mul (pow_le_pow_left₀ (h.aux_sym_189 _) hF _)
    (pow_le_pow_left₀ (h.aux_sym_189 _) hG _) (pow_nonneg (h.aux_sym_189 _) _) (by positivity))
    (mul_nonneg (pow_nonneg (h.aux_sym_189 _) _) (pow_nonneg (h.aux_sym_189 _) _)) (by positivity)
  rw [← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (h.subsetLogPrice_nonneg _)
  exact_mod_cast (show Fintype.card (Sub n j) ≤ 2 ^ n by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_le_two_pow _ _)

def aux_sym_9620 {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma aux_sym_5458.fourSiteTensor_value_le_of_move_first {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : aux_sym_5458 φ)
    {r : ℝ} (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (aux_sym_5630 (aux_sym_9620 a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (aux_sym_5630 (aux_sym_9620 b c e p fun y z w x => F x y z w)) :=
  (h.move hr a p fun t (y : V → B × C × D) => F t (y b).1 (y c).2.1 (y e).2.2).trans
    (mul_le_mul_of_nonneg_left (h.aux_sym_60 (fun _ z => (z.2.1, z.2.2.1, z.2.2.2, z.1)) fun _ => rfl)
      (by positivity))
lemma aux_sym_5458.sum_le_of_card_lem_8 (h : aux_sym_5458 φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (aux_sym_5630 (aux_sym_9620 a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  refine ((h.fourSiteTensor_value_le_of_move_first hl a b c e b _).trans (mul_le_mul_of_nonneg_left
    ((h.fourSiteTensor_value_le_of_move_first hm b c e b b _).trans
    (mul_le_mul_of_nonneg_left ((h.fourSiteTensor_value_le_of_move_first hl c e b b q _).trans (mul_le_mul_of_nonneg_left
    ((h.fourSiteTensor_value_le_of_move_first hm e b b q q _).trans (mul_le_mul_of_nonneg_left (h.aux_decl_128 hr b q
    (fun (z : X × Y × X × Y) i => α (z.1, z.2.1) i) fun z i => β (z.2.2.1, z.2.2.2) i)
    (by positivity))) (by positivity))) (by positivity))) (by positivity))).trans_eq ?_
  simp only [← Real.rpow_add two_pos, add_assoc]

theorem aux_sym_4088 (m v : ℕ) (aux_sym_6589 : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Inhabited V] (φ : aux_decl_822 K V → ℝ), aux_sym_5458 φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨Y, _, _, _, hY⟩ : ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Inhabited Y),
    Fintype.card Y = n + 1 := ⟨Fin (n + 1), inferInstance, inferInstance, inferInstance, by simp⟩
  have ident : ∀ (x : Sym Y (i + 1)) y z w, (aux_sym_294 (x = z) * aux_sym_294 (y = w) : K) =
      (∑ t, aux_sym_294 (y ::ₛ x = t) * (Multiset.count y t : K) * aux_sym_294 (t = w ::ₛ z)) +
        ∑ t, -aux_sym_294 (x = w ::ₛ t) * (aux_sym_294 (y ::ₛ t = z) * (Multiset.count y z : K)) := by
    intro x y z w
    rw [sum_eq_single (y ::ₛ x) (fun t _ ht => by simp [aux_sym_294, Ne.symm ht]) (by simp)]
    by_cases hx : ∃ t, x = w ::ₛ t
    · obtain ⟨t0, rfl⟩ := hx
      rw [sum_eq_single t0 (fun t _ ht => by simp [aux_sym_294, Sym.cons_inj_right, Ne.symm ht]) (by simp),
        Sym.cons_swap y w t0]
      rcases eq_or_ne y w with rfl | hyw <;> by_cases hz : y ::ₛ t0 = z <;>
        simp [aux_sym_294, Sym.cons_inj_right, Sym.coe_cons, Multiset.count_cons, hz, *] <;> ring
    · rw [sum_eq_zero fun t _ => by rw [aux_sym_294, if_neg fun h => hx ⟨t, h⟩, neg_zero, zero_mul]]
      rcases eq_or_ne y w with rfl | hyw
      · simp [aux_sym_294, Sym.cons_inj_right, Sym.coe_cons,
          show Multiset.count y x = 0 from
            Multiset.count_eq_zero_of_notMem fun hy => hx ⟨_, (Sym.cons_erase hy).symm⟩]
      · simp [aux_sym_294, hyw, show ¬ y ::ₛ x = w ::ₛ z from fun h =>
          (Sym.mem_cons.1 (h ▸ Sym.mem_cons_self w z : w ∈ y ::ₛ x)).elim (fun h' => hyw h'.symm)
            fun h' => hx ⟨_, (Sym.cons_erase h').symm⟩]
  have ratio (j : ℕ) :
      (n + j + 1) * Fintype.card (Sym Y j) = Fintype.card (Sym Y (j + 1)) * (j + 1) := by
    rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose, hY, show n + 1 + j - 1 = n + j by omega,
      show n + 1 + (j + 1) - 1 = n + j + 1 by omega]
    exact Nat.add_one_mul_choose_eq _ _
  have e0 : 2 ^ v * (i + 1) = n + 1 := by rw [← hi, ← pow_add, ← hn]; congr 1; omega
  have up : Fintype.card (Sym Y (i + 1 + 1)) ≤ Fintype.card (Sym Y (i + 1)) * 2 ^ (v + 1) := by
    have : i + 1 ≤ n + 1 := by nlinarith [Nat.one_le_two_pow (n := v)]
    refine Nat.le_of_mul_le_mul_right (c := i + 1 + 1) ?_ (by omega)
    nlinarith [ratio (i + 1), Nat.mul_le_mul_left (Fintype.card (Sym Y (i + 1)))
      (show n + (i + 1) + 1 ≤ 2 ^ (v + 1) * (i + 1 + 1) by rw [pow_succ]; nlinarith)]
  have down : Fintype.card (Sym Y i) * 2 ^ v ≤ Fintype.card (Sym Y (i + 1)) := by
    refine Nat.le_of_mul_le_mul_right (c := i + 1) ?_ (by omega)
    nlinarith [ratio i, congrArg (Fintype.card (Sym Y i) * ·) e0,
      Nat.zero_le (Fintype.card (Sym Y i) * i)]
  obtain ⟨l, hX⟩ : ∃ l : ℝ, (Fintype.card (Sym Y (i + 1)) : ℝ) = 2 ^ l :=
    ⟨Real.log (Fintype.card (Sym Y (i + 1))) / Real.log 2, by rw [Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by simp [Fintype.card_pos])]⟩
  have h_step_31370 : (Fintype.card Y : ℝ) = 2 ^ (m : ℝ) := by
    rw [hY, Real.rpow_natCast]; exact_mod_cast hn.symm
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, hψ, hd⟩ := h.pull ![a, b, c, e, b', e']
  have fin := aux_lem_30150 (((Real.rpow_add two_pos _ _).trans_le ((mul_le_mul
    (hψ.le_tripleEqualityIndicator_value_of_two_rpow_le_card hX.ge 0 2 2) (hψ.le_tripleEqualityIndicator_value_of_two_rpow_le_card h_step_31370.ge 1 3 3) (by positivity) (hψ.aux_sym_189 _)).trans_eq
    (hψ.mul' _ _).symm)).trans ((hψ.aux_sym_60
      (T := aux_sym_9620 (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) (y : Y) z w =>
      (aux_sym_294 (x = z) * aux_sym_294 (y = w) : K)) (fun _ p => (p.1, p.2, p.1, p.2))
      fun _ => by simp [aux_sym_6806, aux_sym_3790, aux_sym_9620]).trans (le_of_eq_of_le (congrArg (fun T => ψ (aux_sym_5630 T))
      (funext fun _ => ident _ _ _ _)) (hψ.add_value_le_two_rpow_subsetLogPrice_add _ _ ((hψ.sum_le_of_card_lem_8 (r := l + (v + 1)) hX.le h_step_31370.le (by
        rw [Real.rpow_add two_pos, ← hX, show (2 : ℝ) ^ ((v : ℝ) + 1) = 2 ^ (v + 1) by norm_cast]
        exact_mod_cast up) 0 1 2 3 4 (fun p t => aux_sym_294 (p.2 ::ₛ p.1 = t) * (Multiset.count p.2 t : K))
        fun p t => aux_sym_294 (t = p.2 ::ₛ p.1)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)))
      (((hψ.aux_sym_60 (S := aux_sym_9620 (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) y z w =>
          ∑ t, -aux_sym_294 (x = w ::ₛ t) * (aux_sym_294 (y ::ₛ t = z) * (Multiset.count y z : K)))
        (fun _ p => (p.1, p.2.2.2, p.2.2.1, p.2.1)) fun _ => rfl).trans
        (hψ.sum_le_of_card_lem_8 (r := l - v) hX.le h_step_31370.le (by
          rw [Real.rpow_sub two_pos, ← hX, Real.rpow_natCast, le_div_iff₀ (by positivity)]
          exact_mod_cast down) 0 3 2 1 5 (fun p t => -aux_sym_294 (p.1 = p.2 ::ₛ t))
          fun p t => aux_sym_294 (p.2 ::ₛ t = p.1) * (Multiset.count p.2 p.1 : K))).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)))))))
  rw [show (univ : Finset (Fin 6)) = {5, 4, 3, 2, 0, 1} by decide, hψ.aux_sym_5506, hψ.aux_sym_5506,
    aux_sym_336 (φ := ψ) 2 4, aux_sym_336 (φ := ψ) 3 4, aux_sym_336 (φ := ψ) 2 5] at fin
  have key : l * d ψ 0 2 + m * d ψ 1 3 ≤ (d ψ 0 1 + d ψ 0 2 + d ψ 0 3 + d ψ 0 4 + d ψ 0 5) +
      max (l * (d ψ 0 1 + d ψ 1 4 + d ψ 4 2) + m * d ψ 4 3 + (v + 1) * d ψ 1 4)
        (l * (d ψ 0 3 + d ψ 3 5 + d ψ 5 2) + m * d ψ 1 5 - v * d ψ 3 5) := by
    refine fin.trans (add_le_add ?_ (le_of_eq (by congr 1 <;> ring)))
    linarith [hψ.subsetLogPrice_insert_le (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5,
      hψ.subsetLogPrice_insert_le (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4,
      hψ.subsetLogPrice_insert_le (Q := {2, 0, 1}) (a := 0) (by simp) 3,
      hψ.subsetLogPrice_insert_le (Q := {0, 1}) (a := 0) (by simp) 2, aux_sym_7856 (φ := ψ) 0 1]
  simpa [hd] using key

end aux_sym_6343
