module
public import Proofs.CoreArithmetic.CoreArithmeticNs70CoreArithmeticNs170Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι X J : Type} [Fintype X] [Fintype J]

def nat_deg_exists_lem_2 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma core_arithmetic_le_lem_4280 (f : X → ℕ) (x : X) : nat_deg_exists_lem_2 f x ≤ card X := by
  exact Finset.card_le_univ _

lemma inj_card_exists_lem_2 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : nat_deg_exists_lem_2 f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold nat_deg_exists_lem_2
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma core_arithmetic_eq_of_inj_lem_94 {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma abs_iff_lem_22 {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma inj_eq_lem_364 {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma combinatorics_graph_eq_lem_4444 {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : LinearRecurrenceNs152 f) :
    LinearRecurrenceNs152 fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma combinatorics_graph_eq_lem_3858 {κ : Type} (j : κ) : LinearRecurrenceNs152 fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma inj_lt_lem_4 {κ : Type} [Nonempty κ] (c : F) : LinearRecurrenceNs152 fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma combinatorics_graph_lt_of_inj_lem {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (IsCoreArithmeticLePred110 : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => matrixDef_726 (IsCoreArithmeticLePred110 (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, matrixDef_726 (pp z) < n + 1) ∧
      (∀ i : Fin n, matrixDef_726 (fun a => L i.castSucc (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L i.castSucc (.inr a)) <
        matrixDef_726 (fun a => L i.succ (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => normDef_18 w i) j = Sum.elim pp (fun i : Fin (n + 1) => normDef_18 w i) j' →
        Sum.elim (fun z => Sum.elim (IsCoreArithmeticLePred110 z) (normDef_18 w (e z))) L j =
          Sum.elim (fun z => Sum.elim (IsCoreArithmeticLePred110 z) (normDef_18 w (e z))) L j') ↔
    (L = fun i => Sum.elim (IsCoreArithmeticLePred110 (q.symm i)) (normDef_18 w (e (q.symm i)))) ∧
      ∀ z, matrixDef_726 (pp z) = nat_deg_exists_lem_2 (fun z => matrixDef_726 (IsCoreArithmeticLePred110 z) * 2 ^ w + e z) z := by
  have h_eq_hyp_7176 : ∀ i : Fin (n + 1), matrixDef_726 (normDef_18 w i) = i := fun i => abs_le_lem_134 (by omega)
  have h_eq_hyp_7886 : ∀ z, matrixDef_726 (normDef_18 w (e z)) = e z := fun z => abs_le_lem_134 (hw z)
  have hpq : ∀ z, nat_deg_exists_lem_2 (fun z => matrixDef_726 (IsCoreArithmeticLePred110 z) * 2 ^ w + e z) z = q z := inj_card_exists_lem_2 q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨matrixDef_726 (pp z), h1 z⟩
    have h_step_hyp_45388 : ∀ z, pp z = normDef_18 w (π z) := fun z => inj_eq_lem_192 (by rw [h_eq_hyp_7176])
    have hL : ∀ z, L (π z) = Sum.elim (IsCoreArithmeticLePred110 z) (normDef_18 w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using h_step_hyp_45388 z)).symm
    have hπ : π.Injective := fun z z' h_eq_hyp_7932 => by
      have := congrArg (fun v => matrixDef_726 fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L h_eq_hyp_7932).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [h_eq_hyp_7886, h_eq_hyp_7886] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have h_lt_hyp_880 : ∀ z, matrixDef_726 (fun a => L (π z) (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L (π z) (.inr a)) =
        matrixDef_726 (IsCoreArithmeticLePred110 z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [h_eq_hyp_7886]
    have hQ : StrictMono fun i => matrixDef_726 (IsCoreArithmeticLePred110 (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => matrixDef_726 (fun a => L i (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, matrixDef_726 (IsCoreArithmeticLePred110 (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          matrixDef_726 (fun a => L i (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L i (.inr a)) := fun i => by
        rw [← h_lt_hyp_880]; exact congrArg (fun i => matrixDef_726 (fun a => L i (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have h_step_hyp_15920 : ∀ z, π z = q z := fun z => Fin.ext ((inj_card_exists_lem_2 Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (h_step_hyp_15920 z)⟩
    have := hL (q.symm i)
    rwa [h_step_hyp_15920, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, matrixDef_726 (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [h_eq_hyp_7886] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg matrixDef_726 hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg matrixDef_726 hj).trans (h_eq_hyp_7176 i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg matrixDef_726 hj).symm.trans (h_eq_hyp_7176 i))), q.symm_apply_apply]
      · rw [Fin.ext ((h_eq_hyp_7176 i).symm.trans ((congrArg matrixDef_726 hj).trans (h_eq_hyp_7176 i')))]

lemma core_arithmetic_eq_of_inj_lem_80 {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, LinearRecurrenceNs152 (k · z i))
    (hp : ∀ z i, LinearRecurrenceNs152 (p · z i)) : IsTensorLiouvilleEqPred58 (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      propIndicator (∀ z, matrixDef_726 (p x z) = nat_deg_exists_lem_2 (fun z => matrixDef_726 (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine prod_eq_of_sum_lem_30.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let IsMvpolyPolyMvpolyLePred2 : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, LinearRecurrenceNs152 fun y : ι ⊕ B → F => p (IsMvpolyPolyMvpolyLePred2 y) z j := fun z j => combinatorics_graph_eq_lem_4444 (hp z j)
  have abs_exists_lem_148 : ∀ z j, LinearRecurrenceNs152 fun y : ι ⊕ B → F => k (IsMvpolyPolyMvpolyLePred2 y) z j := fun z j => combinatorics_graph_eq_lem_4444 (hk z j)
  have lL : ∀ i c, LinearRecurrenceNs152 fun y : ι ⊕ B → F => L y i c := fun i c => combinatorics_graph_eq_lem_3858 _
  have lc : ∀ c : F, LinearRecurrenceNs152 fun _ : ι ⊕ B → F => c := inj_lt_lem_4
  have t1 : IsTensorLiouvilleEqPred58 (card X * (5 * w + 1)) fun y => propIndicator (∀ z, matrixDef_726 (p (IsMvpolyPolyMvpolyLePred2 y) z) < n + 1) := by
    refine card_eq_lem_458 fun z => tensor_liouville_eq_lem_960 (TensorLiouvilleNs80.TensorLiouvilleStruct24 w (a := fun y => p (IsMvpolyPolyMvpolyLePred2 y) z) (b := fun _ => normDef_18 w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => core_arithmetic_eq_lem_7614 ?_
    rw [abs_le_lem_134 hX']
    simp
  have t2 : IsTensorLiouvilleEqPred58 (n * (5 * (h + w) + 3)) fun y => propIndicator (∀ i : Fin n,
      matrixDef_726 (fun a => L y i.castSucc (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L y i.castSucc (.inr a)) <
        matrixDef_726 (fun a => L y i.succ (.inl a)) * 2 ^ w + matrixDef_726 (fun a => L y i.succ (.inr a))) := by
    have := card_eq_lem_458 (J := Fin n) fun i => TensorLiouvilleNs122.tensor_liouville_lt_lem (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have matrix_linear_le_lem_2088 := tensor_liouville_eq_lem_876 (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (IsMvpolyPolyMvpolyLePred2 y)) fun i : Fin (n + 1) => normDef_18 w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (IsMvpolyPolyMvpolyLePred2 y) z) (normDef_18 w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [abs_exists_lem_148 z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => matrixDef_726 (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => core_arithmetic_eq_of_inj_lem_94 (inj_eq_lem_364 (k := fun z => matrixDef_726 (k x z)) he hw) hn
  have core_arithmetic_eq_lem_17194 := card_eq_lem_180 (tensor_liouville_eq_lem_780 t1 (tensor_liouville_eq_lem_780 t2 matrix_linear_le_lem_2088))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (normDef_18 w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, matrixDef_726 (p x z) = nat_deg_exists_lem_2 (fun z => matrixDef_726 (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (combinatorics_graph_lt_of_inj_lem hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine tensor_liouville_eq_lem_548 core_arithmetic_eq_lem_17194 ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma core_arithmetic_iff_of_inj_lem_6 (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) x / 2 = nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) y / 2 ∧
      nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) x % 2 ≠ nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with h_eq_hyp_322
  obtain ⟨q, hq⟩ := core_arithmetic_eq_of_inj_lem_94 (inj_eq_lem_364 (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, nat_deg_exists_lem_2 key x = q x := inj_card_exists_lem_2 q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have h_eq_hyp_3692 : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => abs_iff_lem_22 (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv matrix_linear_eq_of_mvpoly_poly_lem_12
    by_contra coeff_ne_zero_of_val_lem
    have h_lt_hyp_414 : k u.1 < k v.1 := by
      have := (h_eq_hyp_3692 u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have h_closed_hyp_32 : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (h_eq_hyp_3692 z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact h_lt_hyp_414
      · intro hz; exact (h_eq_hyp_3692 z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold nat_deg_exists_lem_2; rw [h_closed_hyp_32, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have h_le_hyp_4526 : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← core_arithmetic_eq_lem_15176] at hi
    have hkv : k v.1 = k i := by rw [core_arithmetic_eq_lem_15176]; exact h_le_hyp_4526 _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have mvpoly_poly_ideal_exists_lem_42 : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← core_arithmetic_eq_lem_15176] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (h_eq_hyp_3692 v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (h_eq_hyp_3692 v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, h_le_hyp_4526, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
