import Proofs.IntermediateField.IntermediateFieldMvpolyComplex5

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs3502

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open scoped Classical

variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem aux_lem_19719 {P : Type} [AuxNs32 P] (n₀ n₁ : P → ℕ) : AuxNs1384 fun π => aux_decl_303 (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (AuxNs5212.const 5).aux_sym_224 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : aux_decl_471)
include H

theorem aux_decl_343 {r N : Γ.P → ℕ} {f} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hr : AuxNs5212 r) (hN : AuxNs5212 N)
    (hf : AuxNs5427 Γ C (fun π => Fin (r π)) f) : AuxNs111 Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, aux_sym_7527 (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine AuxNs111.congr ?_ fun π x => aux_iff_lem_808 _ _ _ _ _
  refine H.defs.fld_1068 (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.aux_sym_939
  refine H.defs.fld_1718 (.aux_decl_100 (aux_lem_7247 N₁) (.aux_decl_100 (aux_lem_7247 N₁) (aux_lem_7247 N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.aux_sym_939
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := aux_lem_22325 N₂ fun π => (t π).1
  have t₂ := aux_lem_22325 N₂ fun π => (t π).2.1
  have t₃ := aux_lem_22325 N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (aux_mem_lem_1693 H P₂ (H.aux_sym_8752.nat t₁)))
    (H.defs.fld_1068 (.fin ((hr.comp ρ₁.aux_sym_939).comp ρ₂.aux_sym_939)) fun h_step_42516 h_step_45275 i => ?_)
  exact H.aux_sym_8752.eq (aux_lem_21573 H (pull P₂ h_step_45275) (t₁.comp h_step_45275.aux_sym_939) (t₂.comp h_step_45275.aux_sym_939) (t₃.comp h_step_45275.aux_sym_939)
    (((hf.pull ρ₁).pull ρ₂).aux_lem_373 h_step_45275 i)) (H.aux_sym_8752.nat ((AuxNs5212.const 1).aux_sym_224 fun π => by split_ifs <;> simp))

theorem aux_sym_16 {N : Γ.P → ℕ} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hN : AuxNs5212 N) : AuxNs111 Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine AuxNs111.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.fld_1718 (.aux_decl_100 (.const _) (.aux_decl_100 (aux_lem_7247 hN) (aux_lem_7247 hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.aux_sym_939
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (aux_lem_22325 N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (aux_lem_22325 N' fun π => (t π).2.1)))))

theorem aux_decl_66 {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : aux_sym_7037.aux_decl_755 Γ C X s b)
    (hg : AuxNs5212 g) (h₀ : AuxNs5212 n₀) (h₁ : AuxNs5212 n₁) (hN : AuxNs5212 N)
    (he : AuxNs5427 Γ C (fun π => AuxNs5070 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    AuxNs111 Γ fun π x => AuxNs177 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : AuxNs111 Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.fld_1068 (.fin P.card) fun _ ρ i => H.aux_sym_8752.ne (P.aux_sym_8060.aux_lem_373 ρ i) H.aux_sym_8752.zero
  have bs : AuxNs111 Γ fun π x => ∀ w : aux_decl_303 (n₀ π) (n₁ π), AuxNs146 (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, aux_sym_7527 (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.fld_1068 (aux_lem_19719 n₀ n₁) fun Γ' ρ w => ?_
    have hw : AuxNs5212 fun π => ((w π).1 : ℕ) := (((((AuxNs5212.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.aux_sym_939).aux_sym_224
      fun π => aux_le_lem_1310 (w π).2
    have hr : AuxNs5212 fun π => dim (g (ρ.par π)) (w π) := ((AuxNs5212.const 2).mul hw).aux_sym_60.mul (hg.comp ρ.aux_sym_939).aux_sym_60
    have hf : AuxNs5427 Γ' (ρ.aux_decl_235 C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      AuxNs5427.intro fun Γ'' ρ' i => (he.pull ρ).aux_lem_373 ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (aux_decl_210 H (pull P ρ) hw hr hf) (aux_decl_343 H (pull P ρ) hr (hN.comp ρ.aux_sym_939) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.aux_sym_2928 P.cur hg)
    (H.defs.and (aux_sym_16 H P hN) (H.defs.and (aux_decl_107 H P) (H.defs.and ne (H.defs.and
      (aux_sym_3124 H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.aux_sym_2928, h.x, h.branch, h.ne, h.aux_sym_3124.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem aux_sym_9617 {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (AuxNs5070 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : AuxNs4528 Γ C) (hs : AuxNs5212 s)
    (hb : AuxNs3301 Γ (fun π => Fin (s π)) b) (hg : AuxNs5212 g) (h₀ : AuxNs5212 n₀) (h₁ : AuxNs5212 n₁) (hN : AuxNs5212 N)
    (hR : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.aux_decl_235 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.aux_decl_235 C π x).K),
      (AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => (X π x).x) → (AuxNs5427 Γ' (ρ.aux_decl_235 C)
        (fun π => AuxNs5070 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, AuxNs177 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.aux_decl_235 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → AuxNs111 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    AuxNs111 Γ fun π x => ∃ X e, AuxNs177 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine AuxNs111.congr (R := fun π x => ∃ X, ∃ f : AuxNs5070 (g π) (n₀ π) (n₁ π) → (C π x).K,
    AuxNs177 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (aux_sym_84 f) ∧ R π x X fun j => aux_sym_84 f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, aux_lem_20831 h, by simpa only [aux_eq_lem_7175] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.complex_fld_15 N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [aux_lem_15331 H.aux_sym_7568]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : aux_sym_7037.aux_decl_755 Γ₁ (ρ₁.aux_decl_235 C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.aux_sym_939, hb.pull ρ₁⟩
  have aux_sym_2926 : AuxNs5212 fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (aux_sym_2926.comp ρ₁.aux_sym_939) (fun π x f h => ⟨f, aux_le_lem_6230 H.aux_sym_7568 H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.aux_sym_939.comp ρ₂.aux_sym_939
  have hf' : AuxNs5427 Γ₂ (ρ₂.aux_decl_235 (ρ₁.aux_decl_235 C)) (fun π => AuxNs5070 (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => aux_sym_84 (f π x) j.1 j.2 := by simpa only [aux_eq_lem_7175] using hf
  refine H.defs.fld_28 (aux_decl_66 H (e := fun π x => aux_sym_84 (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun h_step_42516 h_step_45275 h => ?_
  exact hR h_step_42516 ((h_step_45275.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (h_step_45275.pt x))) (fun π x => aux_sym_84 (f _ (h_step_45275.pt x)))
    (P₂.x.pull h_step_45275) (hf'.pull h_step_45275) h

end aux_sym_5167.aux_sym_7037.AuxNs3502

namespace aux_sym_5167.aux_sym_7037

open AuxNs3502

theorem aux_sym_8645 : auxDef_10112 := fun O H =>
  { model := aux_decl_200 H
    branch := aux_decl_107 H
    exact := aux_lem_33042 H
    aux_sym_7090 := aux_eq_lem_7015 H
    aux_sym_3124 := aux_sym_3124 H
    basis := aux_decl_210 H
    pair := aux_lem_18917 H O.val
    fixed := aux_decl_66 H
    aux_sym_9617 := aux_sym_9617 H
    aux_sym_3390 := aux_sym_3390 H }

end aux_sym_5167.aux_sym_7037
