module

public import Proofs.Matrix.MatrixNormLog

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def AuxNs578 (c : S → C) (v : S → aux_sym_7418) (n : A → C) (v' : A → aux_sym_7418) : Prop :=
  ∀ k, ∑ s, aux_sym_294 (c s = k) * v s = ∑ a, aux_sym_294 (n a = k) * v' a

namespace AuxNs578
variable {c : S → C} {v : S → aux_sym_7418} {n : A → C} {v' : A → aux_sym_7418}

private lemma sum_eq_lem_738 (G : C → aux_sym_7418) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, aux_sym_294 (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [aux_sym_7818 hk.symm, zero_mul, mul_zero], aux_eq_lem_2840 rfl,
    one_mul]

lemma aux_sym_257 (h : AuxNs578 c v n v') (G : C → aux_sym_7418) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_eq_lem_738 G (T := univ.image c ∪ univ.image n) (by simp),
    sum_eq_lem_738 G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma aux_decl_151 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → aux_sym_7418} {n : J → A → C}
    {v' : J → A → aux_sym_7418} (h : ∀ j, AuxNs578 (c j) (v j) (n j) (v' j)) :
    AuxNs578 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_eq_lem_128, ← prod_mul_distrib]
  rw [sum_prod_eq_lem_34 fun j s => aux_sym_294 (c j s = k j) * v j s, sum_prod_eq_lem_34 fun j a => aux_sym_294 (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end AuxNs578
end

def auxDef_12487 {U : Type} [Fintype U] (st : U → optionDef_97) (c : Bool) : ℕ := #{v | st v = some c}

def AuxNs4638 (D i : ℕ) (p : AuxNs841) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : aux_sym_7418) (w' : A → aux_sym_7418)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → aux_sym_7418) (I : Y → U → Prop) (g : Y → U → optionDef_97 → aux_sym_7418),
    (∀ y, AuxNs6840 0 i (L y)) ∧ ∑ y, aux_sym_2804 D (L y) ≤ 2 ^ m ∧ (∀ y v, AuxNs2322 D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, aux_sym_294 (I y v) ∧
    ∀ G : (Bool → ℕ) → aux_sym_7418, ∑ y, L y * ∑ st : U → optionDef_97, G (auxDef_12487 st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma aux_eq_lem_4289 (e : U' ≃ U) (st : U → optionDef_97) : auxDef_12487 (fun v => st (e v)) = auxDef_12487 st := by
  funext c
  simp only [auxDef_12487, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma aux_eq_lem_2821 (st : U → optionDef_97) : auxDef_12487 (Sum.elim st fun _ : U' => none) = auxDef_12487 st := by
  funext c
  simp only [auxDef_12487, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma sum_eq_lem_917 (st : J × U → optionDef_97) : auxDef_12487 st = ∑ j, auxDef_12487 fun v => st (j, v) := by
  funext c
  simp only [auxDef_12487, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma sum_prod_lem_26 (L : Y → aux_sym_7418) (g : Y → U → optionDef_97 → aux_sym_7418) (G : (Bool → ℕ) → aux_sym_7418) :
    ∑ y, L y * ∑ st : U → optionDef_97, G (auxDef_12487 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → optionDef_97), G (auxDef_12487 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace AuxNs4638
variable {D i u m m' : ℕ} {p : AuxNs841} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : aux_sym_7418} {w' : A → aux_sym_7418} {n : A → Bool → ℕ}

lemma rename (h : AuxNs4638 D i p U m w w' n) (e : U' ≃ U) : AuxNs4638 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => aux_sym_294 (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← aux_eq_lem_4289 e, ← e.prod_comp]
    simp

lemma aux_sym_287 (h : AuxNs4638 D i p U m w w' n) (U' : Type) [Fintype U'] : AuxNs4638 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => aux_sym_294 (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, AuxNs2322.aux_decl_60 p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_eq_lem_922]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_eq_lem_128, ← funext_iff, ← mul_assoc,
      mul_comm _ (aux_sym_294 _)]
    simp only [mul_assoc]
    rw [sum_eq_lem_921 (fun _ => none) fun st' : U' → optionDef_97 => G (auxDef_12487 (Sum.elim st st')) * ∏ v, g y v (st v),
      aux_eq_lem_2821]

lemma fin (h : AuxNs4638 D i p U m w w' n) (hu : card U ≤ u) : AuxNs4638 D i p (Fin u) m w w' n :=
  (h.aux_sym_287 (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma aux_decl_100 {w : J → aux_sym_7418} {w' : J → A → aux_sym_7418} {n : J → A → Bool → ℕ} (h : ∀ j, AuxNs4638 D i p U m (w j) (w' j) (n j)) :
    AuxNs4638 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => AuxNs6840.aux_decl_100 fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, aux_sym_2804 D (L j (y j)) := sum_le_sum fun y _ => prod_le_of_finset_lem_17 _ _
      _ = ∏ j, ∑ y, aux_sym_2804 D (L j y) := sum_prod_eq_lem_34 fun j y => aux_sym_2804 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => aux_sym_6881 _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_prod_eq_lem_34, prod_mul_distrib, Fintype.prod_prod_type]
  · have h_step_7551 j : AuxNs578 (fun t : Y j × (U → optionDef_97) => auxDef_12487 t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sum_prod_lem_26 (L j) (g j) fun c => aux_sym_294 (c = k)).symm.trans (hG j fun c => aux_sym_294 (c = k))
    rw [← (AuxNs578.aux_decl_151 h_step_7551).aux_sym_257 fun k => G (∑ j, k j), sum_prod_lem_26]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, sum_eq_lem_917 t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma aux_sym_234 {w : B → aux_sym_7418} {w' : B → A → aux_sym_7418} {n : B → A → Bool → ℕ} (h : ∀ b, AuxNs4638 D i p U m (w b) (w' b) (n b))
    (M : B → aux_sym_7418) (he : ∀ b, AuxNs6840 0 i (M b)) (hM : ∑ b, aux_sym_2804 D (M b) ≤ 2 ^ m') :
    AuxNs4638 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, aux_sym_2804 D (M y.1) * aux_sym_2804 D (L y.1 y.2) := sum_le_sum fun y _ => aux_le_lem_1846
      _ = ∑ b, aux_sym_2804 D (M b) * ∑ y, aux_sym_2804 D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, aux_sym_2804 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (aux_sym_6881 _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end AuxNs4638

end
end aux_sym_4249.AuxNs385
