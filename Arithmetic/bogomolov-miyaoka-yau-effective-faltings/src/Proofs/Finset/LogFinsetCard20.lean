module

public import Proofs.Finset.FinsetSumEq
public import Proofs.Finset.LogFinsetCard6

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : AuxNs6751 B} (t : AuxNs5457 D Z W) (T : AuxStruct302 B Z W V X) (T₀ : AuxStruct302 B Z₀ W₀ V X₀)

def aux_sym_21 : (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (wt t T T₀ fun _ => univ) (auxDef_11549 t (fun _ => True) (finsetDef_273 univ) fun q z => z (aux_sym_115 D q))

def aux_sym_2044 : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × aux_sym_10343 t) × (Z₀ → aux_sym_10343 t) ≃
    AuxNs3734 Z₀ W₀ X X₀ t × aux_sym_10343 t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_lem_21557 :
    AuxNs451 (aux_sym_6806 (aux_sym_6806 (aux_decl_2 T₀ fun _ => True) (aux_sym_47 t T)) (aux_decl_529 (X := fun (_ : Z₀) _ => aux_sym_7172 t × AuxStruct21 t) fun _ => aux_sym_201 t V ∅))
      (aux_sym_6806 (aux_sym_201 t V ∅) (aux_sym_21 t T T₀)) := by
  simp only [aux_decl_2, aux_sym_47, aux_sym_201, aux_sym_21, prod_lem_44, aux_lem_7245]
  refine aux_lem_17056 ((aux_sym_2044 t).trans (optionDef_66 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, optionDef_66, aux_sym_6844, aux_sym_2044]
  rintro (v | q)
  · refine Loc.aux_lem_26584 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [auxDef_11377, aux_sym_5466, finsetDef_135, auxDef_11549, optionDef_66, aux_sym_2044, aux_eq_lem_15625, mul_comm]
  refine Loc.aux_lem_26584 (fun x : ((Z₀ × W₀) × aux_sym_7172 t × AuxStruct21 t) × (Z₀ → aux_sym_7172 t × AuxStruct21 t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [auxDef_11377, aux_sym_5466, finsetDef_135, auxDef_11549, gen, aux_sym_69, Sum.elim_inr, Equiv.trans_apply, optionDef_66, aux_sym_2044,
    Equiv.coe_fn_mk, aux_eq_lem_993, Option.elim_some, aux_eq_lem_16528 t (aux_lem_26954 q), prod_eq_lem_128, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (aux_sym_115 D q)
  · have hk := aux_lem_29492 t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have aux_sym_3246 : aux_sym_294 (∀ ι, (x.2 ι).1 = aux_sym_6007 t q (h.2 ι)) =
        aux_sym_294 ((x.2 x.1.1.1).1 = aux_sym_6007 t q (h.2 x.1.1.1)) *
          aux_sym_294 (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = aux_sym_6007 t q (h.2 ι)) := by
      rw [← aux_eq_lem_15625]
      refine aux_eq_lem_4920 ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, aux_sym_3246]
    rw [aux_ne_lem_125 t (fun ι => (x.2 ι).1) fun ι => aux_sym_6007 t q (h.2 ι)]
    ring
  · simp [aux_sym_7818 e]

def auxDef_10802 {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, aux_sym_10363 Y (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem aux_eq_lem_588 (z₀ : B → Z₀) : aux_sym_21 t T T₀ = aux_decl_381 (wt t T T₀ fun _ => univ) fun p h x =>
    auxDef_11549 t (AuxNs1608 univ) (finsetDef_273 univ) (fun q z => z (aux_sym_115 D q)) p h x *
      aux_sym_294 (∀ b, p ∈ finsetDef_348 V (fun q => aux_sym_115 D q = b) → auxDef_10802 t (z₀ b) p x = h.1.2.1 b) := by
  rw [aux_sym_21]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [auxDef_11549]
  · by_cases e : x.1.1 = h.1.2.1 (aux_sym_115 D q) <;> simp [auxDef_11549, gen, auxDef_10802, e]

omit [Fintype B] [DecidableEq B] in
theorem aux_sym_2093 {a : D.A} (ha : D.aux_decl_922 a) : AuxNs1608 univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (F : Flat) (y : V → AuxNs119)
include hD

omit [Fintype B] [DecidableEq V] in
theorem aux_eq_lem_14320 (b : B) : (finsetDef_348 V fun q : Q D => AuxNs1608 univ q ∧ aux_sym_115 D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.aux_sym_8788 b).1
  ⟨.inr (.inl a), aux_iff_lem_160.2 ⟨aux_sym_2093 h, ha⟩⟩

theorem aux_le_lem_2233 (b : B) : aux_sym_8658 (aux_decl_1016 D '' {q | aux_sym_115 D q = b}) - aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs1608 univ q ∧ aux_sym_115 D q = b}) ≤ ε := by
  have h : aux_sym_8658 (D.pos '' {a | D.node a = b ∧ D.aux_decl_922 a}) ≤ aux_sym_8658 (aux_decl_1016 D '' {q | AuxNs1608 univ q ∧ aux_sym_115 D q = b}) := by
    refine aux_le_lem_2406 ?_ (aux_lem_19146 _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨aux_sym_2093 ha.2, ha.1⟩, rfl⟩
  linarith [(hD.aux_sym_8788 b).2, aux_le_lem_4098 (r := fun q => aux_sym_115 D q = b) hD fun _ h => h]

theorem log_card_ne_zero_lem_2 (z₀ : B → Z₀) (h0 : aux_sym_21 t T T₀ ≠ 0) : finsetDef_249 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (aux_sym_2072 (aux_sym_21 t T T₀) (D.auxDef_5393 y)) ≤ F.val (aux_sym_2072 (finsetDef_249 t T T₀ (fun _ => univ) univ) (D.auxDef_5393 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (finsetDef_348 V fun q : Q D => AuxNs1608 univ q ∧ aux_sym_115 D q = b) ⊆ finsetDef_348 V fun q => aux_sym_115 D q = b :=
    fun b => aux_subset_lem_137 fun _ h => h.2
  have h_step_31698 : ∀ b, ∀ u ∈ finsetDef_348 V fun q : Q D => AuxNs1608 univ q ∧ aux_sym_115 D q = b, ∀ (h : AuxNs3734 Z₀ W₀ X X₀ t) x,
      auxDef_11549 t (AuxNs1608 univ) (finsetDef_273 univ) (fun q z => z (aux_sym_115 D q)) u h x ≠ 0 → auxDef_10802 t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (aux_lem_25692 v)
    · obtain ⟨hq, rfl⟩ := aux_iff_lem_160.1 hu
      exact aux_lem_6364 (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := log_card_le_of_finset_lem_30 F (D.auxDef_5393 y) (wt t T T₀ fun _ => univ) (fun b => auxDef_10802 t (z₀ b)) (fun b h => h.1.2.1 b)
    (aux_eq_lem_14320 hD) hsub h_step_31698
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => aux_le_lem_2233 hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← aux_eq_lem_588 t T T₀ z₀, ← finsetDef_249] at v1
  simp only [finset_eq_lem_145] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨ne_zero_of_finset_lem_35 (aux_eq_lem_14320 hD) hsub h_step_31698 (aux_eq_lem_588 t T T₀ z₀ ▸ h0), by linarith⟩

theorem log_card_ne_zero_lem_4 (h0 : T₀ ≠ 0) (hact : t.aux_sym_1333 T ≠ 0) : finsetDef_249 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (aux_sym_2072 (T₀.sumDef_5 D.node) (Sum.elim y D.pos)) + F.val (aux_sym_2072 (t.aux_sym_1333 T) (D.auxDef_5393 y)) ≤
      F.val (aux_sym_2072 (finsetDef_249 t T T₀ (fun _ => univ) univ) (D.auxDef_5393 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.aux_decl_60 b := by
  have hc := (aux_lem_1304 T₀).aux_sym_356 (aux_ne_zero_lem_129 (aux_ne_zero_lem_1162 T₀ hD.aux_sym_1139 h0) _)
  have ha := (aux_lem_26625 t T).aux_sym_356 hact
  have he := aux_ne_zero_lem_1051 (V := V) t
  have hp : aux_decl_529 (X := fun (_ : Z₀) _ => aux_sym_7172 t × AuxStruct21 t) (fun _ => aux_sym_201 t V ∅) ≠ 0 := aux_ne_zero_lem_475 fun _ => he
  have hres := aux_lem_21557 t T T₀
  have h_step_27684 : aux_sym_21 t T T₀ ≠ 0 := fun h => hres.aux_sym_356 (aux_ne_zero_lem_132 (aux_ne_zero_lem_132 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := log_card_ne_zero_lem_2 t T T₀ hD F y (Function.ne_iff.1 h0).choose h_step_27684
  refine ⟨hN, ?_⟩
  have v2 := F.aux_sym_81 hres (D.auxDef_5393 y)
  rw [F.mul _ _ _ (aux_ne_zero_lem_132 hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he h_step_27684, F.aux_decl_529 _ fun _ => he,
    le_antisymm (sum_le_lem_384 t hD F y) (sum_le_lem_350 t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.aux_sym_81 (aux_lem_1304 T₀) (D.auxDef_5393 y)
  rw [F.push', show D.auxDef_5393 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.aux_sym_81 (aux_lem_26625 t T) (D.auxDef_5393 y)]

end aux_sym_4249.AuxNs65.aux_sym_9906
