module
public import Proofs.Matrix.MatrixNormLog4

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
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [aux_eq_lem_2840 rfl, one_mul]
  · intro k _ hk
    rw [aux_sym_7818 (Ne.symm hk), zero_mul, mul_zero]

lemma aux_sym_257 (h : AuxNs578 c v n v') (G : C → aux_sym_7418) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_eq_lem_738 G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_eq_lem_738 (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma aux_decl_151 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → aux_sym_7418} {n : J → A → C}
    {v' : J → A → aux_sym_7418} (h : ∀ j, AuxNs578 (c j) (v j) (n j) (v' j)) :
    AuxNs578 (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (aux_sym_294 ((fun j => c j (s j)) = k) : aux_sym_7418) * ∏ j, v j (s j) =
      ∏ j, aux_sym_294 (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, prod_eq_lem_128, aux_eq_lem_4920 funext_iff]
  have e2 : ∀ a : J → A, (aux_sym_294 ((fun j => n j (a j)) = k) : aux_sym_7418) * ∏ j, v' j (a j) =
      ∏ j, aux_sym_294 (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, prod_eq_lem_128, aux_eq_lem_4920 funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sum_prod_eq_lem_34 (fun j x => (aux_sym_294 (c j x = k j) : aux_sym_7418) * v j x),
    sum_prod_eq_lem_34 (X := fun _ => A) (fun j x => (aux_sym_294 (n j x = k j) : aux_sym_7418) * v' j x)]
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
  funext b
  simp only [auxDef_12487, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma aux_eq_lem_2821 (st : U → optionDef_97) : auxDef_12487 (Sum.elim st fun _ : U' => none) = auxDef_12487 st := by
  funext b
  simp only [auxDef_12487, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma sum_eq_lem_917 (st : J × U → optionDef_97) : auxDef_12487 st = ∑ j, auxDef_12487 fun v => st (j, v) := by
  funext b
  simp only [auxDef_12487, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma sum_prod_lem_26 (L : Y → aux_sym_7418) (g : Y → U → optionDef_97 → aux_sym_7418) (G : (Bool → ℕ) → aux_sym_7418) :
    ∑ y, L y * ∑ st : U → optionDef_97, G (auxDef_12487 st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → optionDef_97), G (auxDef_12487 t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace AuxNs4638
variable {D i u m m' : ℕ} {p : AuxNs841} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : aux_sym_7418} {w' : A → aux_sym_7418} {n : A → Bool → ℕ}

lemma rename (h : AuxNs4638 D i p U m w w' n) (e : U' ≃ U) : AuxNs4638 D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (aux_sym_294 (I y v) : aux_sym_7418)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl optionDef_97)) _ _ fun st => ?_
    show _ = G (auxDef_12487 fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [aux_eq_lem_4289 e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma aux_sym_287 (h : AuxNs4638 D i p U m w w' n) (U' : Type) [Fintype U'] : AuxNs4638 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => aux_sym_294 (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact AuxNs2322.aux_decl_60 p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [sum_eq_lem_922]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → optionDef_97,
        G (auxDef_12487 (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : optionDef_97) => (aux_sym_294 (x = none) : aux_sym_7418)) v (Sum.elim s t v)
          = aux_sym_294 (t = fun _ => none) * (G (auxDef_12487 (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prod_eq_lem_128, aux_eq_lem_4920 (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [sum_eq_lem_921, aux_eq_lem_2821]

lemma fin (h : AuxNs4638 D i p U m w w' n) (hu : card U ≤ u) : AuxNs4638 D i p (Fin u) m w w' n := by
  exact (h.aux_sym_287 (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma aux_decl_100 {w : J → aux_sym_7418} {w' : J → A → aux_sym_7418} {n : J → A → Bool → ℕ} (h : ∀ j, AuxNs4638 D i p U m (w j) (w' j) (n j)) :
    AuxNs4638 D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => AuxNs6840.aux_decl_100 fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), aux_sym_2804 D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, aux_sym_2804 D (L j (y j)) :=
          sum_le_sum fun y _ => prod_le_of_finset_lem_17 _ _
      _ = ∏ j, ∑ y, aux_sym_2804 D (L j y) := sum_prod_eq_lem_34 fun j y => aux_sym_2804 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => aux_sym_6881 _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sum_prod_eq_lem_34 fun j y => L j y * ∏ v, (aux_sym_294 (I j y v) : aux_sym_7418)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, AuxNs578 (fun t : Y j × (U → optionDef_97) => auxDef_12487 t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => aux_sym_294 (x = k)
      rw [sum_prod_lem_26 (L j) (g j) fun x => aux_sym_294 (x = k)] at hk
      exact hk
    have aux_sym_5848 := (AuxNs578.aux_decl_151 ht).aux_sym_257 fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → optionDef_97)) ≃ (∀ j, Y j) × (J × U → optionDef_97) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [sum_prod_lem_26]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans aux_sym_5848
    show _ = G (auxDef_12487 fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [sum_eq_lem_917, prod_mul_distrib, Fintype.prod_prod_type]

lemma aux_sym_234 {w : B → aux_sym_7418} {w' : B → A → aux_sym_7418} {n : B → A → Bool → ℕ} (h : ∀ b, AuxNs4638 D i p U m (w b) (w' b) (n b))
    (M : B → aux_sym_7418) (he : ∀ b, AuxNs6840 0 i (M b)) (hM : ∑ b, aux_sym_2804 D (M b) ≤ 2 ^ m') :
    AuxNs4638 D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), aux_sym_2804 D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), aux_sym_2804 D (M x.1) * aux_sym_2804 D (L x.1 x.2) :=
          sum_le_sum fun x _ => aux_le_lem_1846
      _ = ∑ b, aux_sym_2804 D (M b) * ∑ y, aux_sym_2804 D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, aux_sym_2804 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (aux_sym_6881 _ _)
      _ = (∑ b, aux_sym_2804 D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → optionDef_97, G (auxDef_12487 st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → optionDef_97, G (auxDef_12487 st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end AuxNs4638

end
end aux_sym_4249.AuxNs385
