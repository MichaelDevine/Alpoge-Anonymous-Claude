module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart4
public import Mathlib.Data.Nat.Choose.Sum
public import Foundations.TensorSpectrum.ExtPart2
public import Foundations.TensorSpectrum.CoreArithmeticEqPart3
public import Foundations.TensorSpectrum.Sum8Part2
public import Foundations.TensorSpectrum.TensorRestricts
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Foundations.TensorSpectrum.CoreArithmeticLePart2
public import Mathlib.Data.Sym.Card

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ : PlacedSiteTensor K V → ℝ}
  {Q : Finset V} {a b c : V}

noncomputable def subsetEqualIndicator (K X : Type) [Field K] (Q : Finset V) (x : V → X) : K :=
  propIndicator (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
noncomputable def subsetLogPrice (φ : PlacedSiteTensor K V → ℝ) (Q : Finset V) : ℝ :=
  Real.log (φ (mkPlacedTensor (subsetEqualIndicator K Bool Q))) / Real.log 2

lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_le_of_card_lem (h : IsMultiplicativeSpectrumPoint φ) (hc : Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (mkPlacedTensor (subsetEqualIndicator K X Q)) ≤ φ (mkPlacedTensor (subsetEqualIndicator K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.core_arithmetic_prop_lem_12 (fun _ => e) fun x => by simp [subsetEqualIndicator, e.injective.eq_iff]

lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_eq_lem_3388 (h : IsMultiplicativeSpectrumPoint φ) (n Q) :
    φ (mkPlacedTensor (subsetEqualIndicator K (Fin n → X) Q)) = φ (mkPlacedTensor (subsetEqualIndicator K X Q)) ^ n := by
  rw [← h.pow]
  congr 2
  funext z
  simp only [tensorPower, subsetEqualIndicator, prod_eq_lem_438, funext_iff]
  congr 1
  exact propext ⟨fun H i u hu v core_arithmetic_eq_lem_15176 => H u hu v core_arithmetic_eq_lem_15176 i, fun H u hu v core_arithmetic_eq_lem_15176 i => H i u hu v core_arithmetic_eq_lem_15176⟩

lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_le_lem_416 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (Q) : 1 ≤ φ (mkPlacedTensor (subsetEqualIndicator K X Q)) :=
  h.matrix_linear_le_lem_14 _ (fun _ => Classical.arbitrary X) (by simp [subsetEqualIndicator, propIndicator])

lemma IsMultiplicativeSpectrumPoint.log_le_lem_272 (h : IsMultiplicativeSpectrumPoint φ) (Q) : 0 ≤ subsetLogPrice φ Q :=
  div_nonneg (Real.log_nonneg (h.combinatorics_graph_le_lem_416 (X := Bool) Q)) (Real.log_nonneg one_le_two)

lemma IsMultiplicativeSpectrumPoint.log_exp_card_eq_lem_6 (h : IsMultiplicativeSpectrumPoint φ) (Q) : φ (mkPlacedTensor (subsetEqualIndicator K Bool Q)) = 2 ^ subsetLogPrice φ Q := by
  rw [subsetLogPrice, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (by linarith [h.combinatorics_graph_le_lem_416 (X := Bool) Q])]

lemma IsMultiplicativeSpectrumPoint.card_eq_lem_60 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (Q) :
    φ (mkPlacedTensor (subsetEqualIndicator K X Q)) = (Fintype.card X : ℝ) ^ subsetLogPrice φ Q := by
  have s0 := h.log_le_lem_272 Q
  have hp : ∀ (t : ℝ) (k : ℕ), 0 ≤ t → (t ^ subsetLogPrice φ Q) ^ k = (t ^ k) ^ subsetLogPrice φ Q := fun t k ht => by
    rw [← Real.rpow_mul_natCast ht, mul_comm, Real.rpow_natCast_mul ht]
  have key : ∀ n : ℕ, ∃ k : ℕ, (2 : ℝ) ^ k ≤ (Fintype.card X : ℝ) ^ n ∧
      (Fintype.card X : ℝ) ^ n ≤ 2 ^ (k + 1) ∧ (2 ^ subsetLogPrice φ Q) ^ k ≤ φ (mkPlacedTensor (subsetEqualIndicator K X Q)) ^ n ∧
      φ (mkPlacedTensor (subsetEqualIndicator K X Q)) ^ n ≤ 2 ^ subsetLogPrice φ Q * (2 ^ subsetLogPrice φ Q) ^ k := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_ne_zero n (Fintype.card_ne_zero (α := X)))
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)
    refine ⟨_, by exact_mod_cast h1, by exact_mod_cast h2.le, ?_, ?_⟩
    · rw [← h.log_exp_card_eq_lem_6, ← h.combinatorics_graph_eq_lem_3388, ← h.combinatorics_graph_eq_lem_3388]
      exact h.combinatorics_graph_le_of_card_lem (by simpa using h1) Q
    · rw [← h.log_exp_card_eq_lem_6, ← pow_succ', ← h.combinatorics_graph_eq_lem_3388, ← h.combinatorics_graph_eq_lem_3388]
      exact h.combinatorics_graph_le_of_card_lem (by simpa using h2.le) Q
  apply le_antisymm
  · refine abelian_heights_le_lem_300 (C := 2 ^ subsetLogPrice φ Q) 0 (by positivity) fun n => ?_
    obtain ⟨k, h1, -, -, h4⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hp _ _ zero_le_two]
    exact Real.rpow_le_rpow (by positivity) h1 s0
  · refine abelian_heights_le_lem_300 (C := 2 ^ subsetLogPrice φ Q) 0 (by linarith [h.combinatorics_graph_le_lem_416 (X := X) Q]) fun n => ?_
    obtain ⟨k, -, h2, h3, -⟩ := key n
    rw [pow_zero, mul_one, hp _ _ (by positivity)]
    calc _ ≤ ((2 : ℝ) ^ (k + 1)) ^ subsetLogPrice φ Q := Real.rpow_le_rpow (by positivity) h2 s0
      _ = 2 ^ subsetLogPrice φ Q * (2 ^ subsetLogPrice φ Q) ^ k := by rw [← hp _ _ zero_le_two, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma combinatorics_graph_eq_lem_2648 (u v w : V) : subsetLogPrice φ {u, v, w} = g φ u v w := by
  have : subsetEqualIndicator K Bool {u, v, w} = threeSiteGhzOrWittVar K Bool u v w := by
    funext x
    simp only [subsetEqualIndicator, threeSiteGhzOrWittVar]
    congr 1
    apply propext
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    grind
  simp only [subsetLogPrice, g, this]
lemma combinatorics_graph_mem_lem_286 (u v : V) : subsetLogPrice φ {u, v} = d φ u v := by
  rw [d, ← combinatorics_graph_eq_lem_2648, insert_eq_of_mem (mem_singleton_self v)]
lemma combinatorics_graph_eq_lem_2800 (ha : a ∈ Q) (x : V → X) :
    subsetEqualIndicator K X (insert c Q) x = propIndicator (x a = x c) * subsetEqualIndicator K X Q x := by
  rw [subsetEqualIndicator, subsetEqualIndicator, tensor_liouville_eq_zero_lem_10]
  congr 1
  simp only [mem_insert, eq_iff_iff]
  grind
lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_le_lem_2434 (h : IsMultiplicativeSpectrumPoint φ) (ha : a ∈ Q) (c) : subsetLogPrice φ (insert c Q) ≤ d φ a c + subsetLogPrice φ Q := by
  apply core_arithmetic_prop_lem_3542
  rw [← h.log_exp_card_eq_lem_6 (insert c Q), show subsetEqualIndicator K Bool (insert c Q) = fun x => propIndicator (x a = x c) *
    subsetEqualIndicator K Bool Q x from funext (combinatorics_graph_eq_lem_2800 ha)]
  have := h.core_arithmetic_le_lem_3102 _ _ (h.core_arithmetic_le_of_card_lem_6 (r := 1) (by simp) a c id id) (h.log_exp_card_eq_lem_6 Q).le
  rw [one_mul] at this
  exact this

omit [Fintype X] in
lemma TensorRestricts.sum_prop_lem_42 {S : ι → (V → X) → K} {T : (V → Y) → K} (h : ∀ t, TensorRestricts (S t) T) :
    TensorRestricts (∑ t, S t) (tensorKronecker (subsetEqualIndicator K ι univ) T) :=
  TensorRestricts.name (Z := fun _ => Y) (fun _ p => (p.1, p.2))
    (fun t => (h t).trans (TensorRestricts.sub' (fun _ y => y) fun y => by simp [tensorKronecker, subsetEqualIndicator, propIndicator]))
    fun z hz v => by
      by_contra core_arithmetic_eq_lem_15176
      apply hz
      simp only [tensorKronecker, subsetEqualIndicator, propIndicator]
      rw [if_neg (by simp only [mem_univ, true_implies, not_forall]; exact ⟨v, default, core_arithmetic_eq_lem_15176⟩),
        zero_mul]

lemma IsMultiplicativeSpectrumPoint.pull (h : IsMultiplicativeSpectrumPoint φ) (σ : W → V) :
    ∃ ψ : PlacedSiteTensor K W → ℝ, IsMultiplicativeSpectrumPoint ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ : IsMultiplicativeSpectrumPoint fun S : PlacedSiteTensor K W => φ (mkPlacedTensor (push σ S.f)) :=
    { mono := fun S T H => h.tensor_liouville_le_lem_2 (TensorRestricts.push σ H)
      add := fun X _ F G => h.add _ (push σ F) (push σ G)
      zero := fun X _ => h.zero _
      one := by
        show φ (mkPlacedTensor (push σ fun _ : W → Unit => (1 : K))) = 1
        rw [← h.one]
        exact le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ _ => ()) fun _ => rfl)
          (h.core_arithmetic_prop_lem_12 (fun _ _ _ => ()) fun _ => rfl)
      mul := fun S T => by
        show φ (mkPlacedTensor (push σ (tensorKronecker S.f T.f))) = φ (mkPlacedTensor (push σ S.f)) * φ (mkPlacedTensor (push σ T.f))
        rw [← h.mul']
        exact le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
          (h.core_arithmetic_prop_lem_12 (fun _ y w => (y.1 w, y.2 w)) fun _ => rfl) }
  refine ⟨_, hψ, fun a b => le_antisymm (core_arithmetic_prop_lem_3542 ?_) (core_arithmetic_prop_lem_3542 ?_)⟩ <;> unfold d
  · rw [← hψ.log_exp_card_eq_lem_12]
    show φ (mkPlacedTensor (push σ (threeSiteGhzOrWittVar K Bool a b b))) ≤ _
    have e : push σ (threeSiteGhzOrWittVar K Bool a b b) = fun z : V → W → Bool => propIndicator (z (σ a) a = z (σ b) b) := by
      funext z
      simp only [push, threeSiteGhzOrWittVar, and_self]
    rw [e]
    have := h.core_arithmetic_le_of_card_lem_6 (r := 1) (by simp) (σ a) (σ b) (fun f : W → Bool => f a) fun f => f b
    rw [one_mul] at this
    exact this
  · rw [← h.log_exp_card_eq_lem_12, ← hψ.log_exp_card_eq_lem_12]
    exact h.core_arithmetic_prop_lem_12 (fun _ x _ => x) fun _ => rfl

abbrev Sub (k j : ℕ) := {B : Finset (Fin k) // #B = j}
lemma bij_eq_lem_52 {k i j : ℕ} (e : k = i + j) : ∃ E : Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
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
lemma prod_mem_of_sum_lem (k : ℕ) (F G : Fin k → K) : ∏ i, (F i + G i) =
    ∑ j : Fin (k + 1), ∑ B : Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  classical
  rw [Fintype.prod_add, ← Fintype.sum_fiberwise fun B : Finset (Fin k) =>
    (⟨#B, Nat.lt_succ_of_le ((card_le_univ B).trans_eq (Fintype.card_fin k))⟩ : Fin (k + 1))]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun B => by simp [Fin.ext_iff]) _ _ fun B => ?_
  rw [prod_ite]
  congr 2 <;> ext <;> simp
lemma prod_mem_lem_242 {k i j : ℕ} {B : Sub k i} {E : Fin i ⊕ Fin j ≃ Fin k}
    (hE : ∀ t, E t ∈ B.1 ↔ t.isLeft) (F G : Fin k → K) :
    (∏ t, if t ∈ B.1 then F t else G t) = (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp, Fintype.prod_sum_type]
  congr 1 <;> refine Fintype.prod_congr _ _ fun t => ?_ <;> simp [hE]
lemma card_le_lem_538 {k j : ℕ} (h : j ≤ k) : Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_pos h)

lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_le_lem_1956 (h : IsMultiplicativeSpectrumPoint φ) (F G : (V → X) → K) {A : ℝ} (hF : φ (mkPlacedTensor F) ≤ 2 ^ A)
    (hG : φ (mkPlacedTensor G) ≤ 2 ^ A) : φ (mkPlacedTensor (F + G)) ≤ 2 ^ (subsetLogPrice φ univ + A) := by
  refine abelian_heights_le_lem_300 (C := 1) 1 (by positivity) fun n => ?_
  rw [← h.pow, one_mul, pow_one]
  refine (h.log_card_sum_le_lem_2 (b := (2 ^ (subsetLogPrice φ univ + A)) ^ n) (fun j : Fin (n + 1) =>
      ∑ B : Sub n j, fun z : V → Fin n → X =>
        ∏ i, if i ∈ B.1 then F (fun v => z v i) else G fun v => z v i)
    (fun z => by simp only [Finset.sum_apply]; exact prod_mem_of_sum_lem n _ _) fun j => ?_).trans_eq
    (by simp)
  have hj := j.isLt
  obtain ⟨E, hE⟩ := bij_eq_lem_52 (show n = j + (n - j) by omega)
  have := card_le_lem_538 (show (j : ℕ) ≤ n by omega)
  refine (h.tensor_liouville_le_lem_2 (TensorRestricts.sum_prop_lem_42 (T := tensorKronecker (tensorPower j F) (tensorPower (n - j) G)) fun B =>
    TensorRestricts.sub' (fun _ (x : Fin n → X) => (fun t => x (E B (.inl t)), fun t => x (E B (.inr t))))
    fun z : V → Fin n → X =>
      prod_mem_lem_242 (hE B) (fun i => F fun v => z v i) fun i => G fun v => z v i)).trans ?_
  have e : ((2 : ℝ) ^ (subsetLogPrice φ univ + A)) ^ n =
      (2 ^ subsetLogPrice φ univ) ^ n * ((2 ^ A) ^ (j : ℕ) * (2 ^ A) ^ (n - j)) := by
    rw [Real.rpow_add two_pos, mul_pow, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [h.mul', h.mul', h.pow, h.pow, h.card_eq_lem_60, e]
  refine mul_le_mul ?_ (mul_le_mul (pow_le_pow_left₀ (h.tensor_liouville_le_lem_6 _) hF _)
    (pow_le_pow_left₀ (h.tensor_liouville_le_lem_6 _) hG _) (pow_nonneg (h.tensor_liouville_le_lem_6 _) _) (by positivity))
    (mul_nonneg (pow_nonneg (h.tensor_liouville_le_lem_6 _) _) (pow_nonneg (h.tensor_liouville_le_lem_6 _) _)) (by positivity)
  rw [← Real.rpow_mul_natCast two_pos.le, mul_comm, Real.rpow_natCast_mul two_pos.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (h.log_le_lem_272 _)
  exact_mod_cast (show Fintype.card (Sub n j) ≤ 2 ^ n by
    rw [Fintype.card_finset_len, Fintype.card_fin]; exact Nat.choose_le_two_pow _ _)

def core_arithmetic_exists_lem_1208 {A B C D : Type} (a b c e : V) (F : A → B → C → D → K) (z : V → A × B × C × D) : K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
lemma IsMultiplicativeSpectrumPoint.combinatorics_graph_le_of_card_lem_14 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h : IsMultiplicativeSpectrumPoint φ)
    {r : ℝ} (hr : (Fintype.card A : ℝ) ≤ 2 ^ r) (a b c e p : V) (F : A → B → C → D → K) :
    φ (mkPlacedTensor (core_arithmetic_exists_lem_1208 a b c e F)) ≤ 2 ^ (r * d φ a p) * φ (mkPlacedTensor (core_arithmetic_exists_lem_1208 b c e p fun y z w x => F x y z w)) :=
  (h.move hr a p fun t (y : V → B × C × D) => F t (y b).1 (y c).2.1 (y e).2.2).trans
    (mul_le_mul_of_nonneg_left (h.core_arithmetic_prop_lem_12 (fun _ z => (z.2.1, z.2.2.1, z.2.2.2, z.1)) fun _ => rfl)
      (by positivity))
lemma IsMultiplicativeSpectrumPoint.sum_le_of_card_lem_14 (h : IsMultiplicativeSpectrumPoint φ) {l m r : ℝ} (hl : (Fintype.card X : ℝ) ≤ 2 ^ l)
    (hm : (Fintype.card Y : ℝ) ≤ 2 ^ m) (hr : (Fintype.card ι : ℝ) ≤ 2 ^ r) (a b c e q : V)
    (α β : X × Y → ι → K) : φ (mkPlacedTensor (core_arithmetic_exists_lem_1208 a b c e fun x y z w => ∑ i, α (x, y) i * β (z, w) i)) ≤
      2 ^ (l * d φ a b + m * d φ b b + l * d φ c q + m * d φ e q + r * d φ b q) := by
  refine ((h.combinatorics_graph_le_of_card_lem_14 hl a b c e b _).trans (mul_le_mul_of_nonneg_left
    ((h.combinatorics_graph_le_of_card_lem_14 hm b c e b b _).trans
    (mul_le_mul_of_nonneg_left ((h.combinatorics_graph_le_of_card_lem_14 hl c e b b q _).trans (mul_le_mul_of_nonneg_left
    ((h.combinatorics_graph_le_of_card_lem_14 hm e b b q q _).trans (mul_le_mul_of_nonneg_left (h.inj_exists_of_matrix_lem hr b q
    (fun (z : X × Y × X × Y) i => α (z.1, z.2.1) i) fun z i => β (z.2.2.1, z.2.2.2) i)
    (by positivity))) (by positivity))) (by positivity))) (by positivity))).trans_eq ?_
  simp only [← Real.rpow_add two_pos, add_assoc]

theorem convexMeasureDef_324 (m v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ m) : ∃ l : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    [Inhabited V] (φ : PlacedSiteTensor K V → ℝ), IsMultiplicativeSpectrumPoint φ → ∀ a b c e b' e',
    l * d φ a c + m * d φ b e ≤ (d φ a b + d φ a c + d φ a e + d φ a b' + d φ a e') +
      max (l * (d φ a b + d φ b b' + d φ b' c) + m * d φ b' e + (v + 1) * d φ b b')
        (l * (d φ a e + d φ e e' + d φ e' c) + m * d φ b e' - v * d φ e e') := by
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ (m - v) = i + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ m = n + 1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨Y, _, _, _, hY⟩ : ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Inhabited Y),
    Fintype.card Y = n + 1 := ⟨Fin (n + 1), inferInstance, inferInstance, inferInstance, by simp⟩
  have ident : ∀ (x : Sym Y (i + 1)) y z w, (propIndicator (x = z) * propIndicator (y = w) : K) =
      (∑ t, propIndicator (y ::ₛ x = t) * (Multiset.count y t : K) * propIndicator (t = w ::ₛ z)) +
        ∑ t, -propIndicator (x = w ::ₛ t) * (propIndicator (y ::ₛ t = z) * (Multiset.count y z : K)) := by
    intro x y z w
    rw [sum_eq_single (y ::ₛ x) (fun t _ ht => by simp [propIndicator, Ne.symm ht]) (by simp)]
    by_cases hx : ∃ t, x = w ::ₛ t
    · obtain ⟨t0, rfl⟩ := hx
      rw [sum_eq_single t0 (fun t _ ht => by simp [propIndicator, Sym.cons_inj_right, Ne.symm ht]) (by simp),
        Sym.cons_swap y w t0]
      rcases eq_or_ne y w with rfl | hyw <;> by_cases hz : y ::ₛ t0 = z <;>
        simp [propIndicator, Sym.cons_inj_right, Sym.coe_cons, Multiset.count_cons, hz, *] <;> ring
    · rw [sum_eq_zero fun t _ => by rw [propIndicator, if_neg fun h => hx ⟨t, h⟩, neg_zero, zero_mul]]
      rcases eq_or_ne y w with rfl | hyw
      · simp [propIndicator, Sym.cons_inj_right, Sym.coe_cons,
          show Multiset.count y x = 0 from
            Multiset.count_eq_zero_of_notMem fun hy => hx ⟨_, (Sym.cons_erase hy).symm⟩]
      · simp [propIndicator, hyw, show ¬ y ::ₛ x = w ::ₛ z from fun h =>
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
  have h_log_le_hyp_598 : (Fintype.card Y : ℝ) = 2 ^ (m : ℝ) := by
    rw [hY, Real.rpow_natCast]; exact_mod_cast hn.symm
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, hψ, hd⟩ := h.pull ![a, b, c, e, b', e']
  have fin := core_arithmetic_prop_lem_3542 (((Real.rpow_add two_pos _ _).trans_le ((mul_le_mul
    (hψ.core_arithmetic_le_of_card_lem_8 hX.ge 0 2 2) (hψ.core_arithmetic_le_of_card_lem_8 h_log_le_hyp_598.ge 1 3 3) (by positivity) (hψ.tensor_liouville_le_lem_6 _)).trans_eq
    (hψ.mul' _ _).symm)).trans ((hψ.core_arithmetic_prop_lem_12
      (T := core_arithmetic_exists_lem_1208 (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) (y : Y) z w =>
      (propIndicator (x = z) * propIndicator (y = w) : K)) (fun _ p => (p.1, p.2, p.1, p.2))
      fun _ => by simp [tensorKronecker, threeSiteGhzOrWittVar, core_arithmetic_exists_lem_1208]).trans (le_of_eq_of_le (congrArg (fun T => ψ (mkPlacedTensor T))
      (funext fun _ => ident _ _ _ _)) (hψ.combinatorics_graph_le_lem_1956 _ _ ((hψ.sum_le_of_card_lem_14 (r := l + (v + 1)) hX.le h_log_le_hyp_598.le (by
        rw [Real.rpow_add two_pos, ← hX, show (2 : ℝ) ^ ((v : ℝ) + 1) = 2 ^ (v + 1) by norm_cast]
        exact_mod_cast up) 0 1 2 3 4 (fun p t => propIndicator (p.2 ::ₛ p.1 = t) * (Multiset.count p.2 t : K))
        fun p t => propIndicator (t = p.2 ::ₛ p.1)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)))
      (((hψ.core_arithmetic_prop_lem_12 (S := core_arithmetic_exists_lem_1208 (0 : Fin 6) 1 2 3 fun (x : Sym Y (i + 1)) y z w =>
          ∑ t, -propIndicator (x = w ::ₛ t) * (propIndicator (y ::ₛ t = z) * (Multiset.count y z : K)))
        (fun _ p => (p.1, p.2.2.2, p.2.2.1, p.2.1)) fun _ => rfl).trans
        (hψ.sum_le_of_card_lem_14 (r := l - v) hX.le h_log_le_hyp_598.le (by
          rw [Real.rpow_sub two_pos, ← hX, Real.rpow_natCast, le_div_iff₀ (by positivity)]
          exact_mod_cast down) 0 3 2 1 5 (fun p t => -propIndicator (p.1 = p.2 ::ₛ t))
          fun p t => propIndicator (p.2 ::ₛ t = p.1) * (Multiset.count p.2 p.1 : K))).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right _ _)))))))
  rw [show (univ : Finset (Fin 6)) = {5, 4, 3, 2, 0, 1} by decide, hψ.tensor_liouville_eq_zero_lem_36, hψ.tensor_liouville_eq_zero_lem_36,
    log_card_ne_zero_lem (φ := ψ) 2 4, log_card_ne_zero_lem (φ := ψ) 3 4, log_card_ne_zero_lem (φ := ψ) 2 5] at fin
  have key : l * d ψ 0 2 + m * d ψ 1 3 ≤ (d ψ 0 1 + d ψ 0 2 + d ψ 0 3 + d ψ 0 4 + d ψ 0 5) +
      max (l * (d ψ 0 1 + d ψ 1 4 + d ψ 4 2) + m * d ψ 4 3 + (v + 1) * d ψ 1 4)
        (l * (d ψ 0 3 + d ψ 3 5 + d ψ 5 2) + m * d ψ 1 5 - v * d ψ 3 5) := by
    refine fin.trans (add_le_add ?_ (le_of_eq (by congr 1 <;> ring)))
    linarith [hψ.combinatorics_graph_le_lem_2434 (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5,
      hψ.combinatorics_graph_le_lem_2434 (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4,
      hψ.combinatorics_graph_le_lem_2434 (Q := {2, 0, 1}) (a := 0) (by simp) 3,
      hψ.combinatorics_graph_le_lem_2434 (Q := {0, 1}) (a := 0) (by simp) 2, combinatorics_graph_mem_lem_286 (φ := ψ) 0 1]
  simpa [hd] using key

end TensorSpectrum
