module

public import Proofs.Matrix.MatrixFinsetCard4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G aux_sym_9652 AuxStruct196 L Y P : Type} [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def aux_decl_62 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure AuxNs6024 (H G AuxStruct196 L Y : Type) where
  aux_sym_9411 : ((aux_sym_6424 ⊕ AuxStruct196) ⊕ H × L → F) → aux_sym_7418
  aux_sym_10369 : H → ((aux_sym_6424 ⊕ AuxStruct196) ⊕ L ⊕ (Bool × G) × Y → F) → aux_sym_7418
  good : ∀ c y, c fail ≠ 1 → aux_sym_9411 (Sum.elim c y) = 1

variable (T : AuxNs6024 H G AuxStruct196 L Y) (fl : G → Equiv.Perm H)

def AuxNs6024.aux_sym_7739 (c : aux_sym_6424 ⊕ AuxStruct196 → F) (x : H × L → F) (u : (H × G) × Y → F) : aux_sym_7418 :=
  T.aux_sym_9411 (Sum.elim c x) * ∏ v, T.aux_sym_10369 v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (aux_decl_62 fl v p.1, p.2)))
def AuxNs6024.aux_sym_10171 (κ : ℕ) (s : optionDef_97) (X : aux_sym_9652 → H × L → F) : aux_sym_7418 :=
  ∑ c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F, aux_sym_294 (AuxNs2245 κ s c) * ∏ b, ∑ u, T.aux_sym_7739 fl (c b) (X b) u

def AuxNs6024.aux_sym_1611 (c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F) (sl : Fin (2 * κ) → H × L → F) : aux_sym_7418 :=
  ∑ y : aux_sym_9652 × H × L → F, aux_sym_294 ((∀ q : aux_sym_9652 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = aux_decl_384 (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.aux_sym_9411 (Sum.elim (c b) fun p => y (b, p))

lemma AuxNs6024.prod_eq_lem_86 {c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F} (h : AuxNs2245 κ none c) (X : aux_sym_9652 → H × L → F) :
    T.aux_sym_1611 (κ := κ) c (fun i => aux_decl_384 (fun b => c b fail = 1) X i) = ∏ b, T.aux_sym_9411 (Sum.elim (c b) (X b)) := by
  let := Val.aux_sym_209
  let y₀ : aux_sym_9652 × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : aux_sym_9652 × H × L → F, ((∀ q : aux_sym_9652 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      aux_decl_384 (fun b => c b fail = 1) X i = aux_decl_384 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : aux_sym_332 (fun b => c b fail = 1) q.1 < 2 * κ :=
          (aux_lt_lem_1161 (S := fun b => c b fail = 1) hq).trans_le (by convert h.aux_le_lem_1365)
        have := h2 ⟨_, hlt⟩
        rw [aux_eq_lem_5703 (S := fun b => c b fail = 1) hq, aux_eq_lem_5703 (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold aux_decl_384
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [AuxNs6024.aux_sym_1611, key, sum_eq_lem_921]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev aux_sym_4874 (κ : ℕ) (H aux_sym_9652 AuxStruct196 L P : Type) := aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : aux_sym_4874 κ H aux_sym_9652 AuxStruct196 L P)
def AuxNs6024.aux_sym_196 (Θ : P → F) : aux_sym_7418 :=
  aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (aux_sym_294 (AuxNs2245 κ none fun b k => Θ (e (.inl (b, k)))) *
    T.aux_sym_1611 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def AuxNs6024.aux_sym_118 (v : H) (Θ : P → F) (x : aux_sym_9652 → L → F) (w : aux_sym_9652 → (Bool × G) × Y → F) : aux_sym_7418 :=
  aux_sym_294 (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = aux_decl_384 (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.aux_sym_10369 v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma AuxNs6024.ring (X : aux_sym_9652 → H × L → F) :
    ∑ u : aux_sym_9652 → (H × G) × Y → F, ∑ Θ : P → F, T.aux_sym_196 e Θ *
      ∏ v, T.aux_sym_118 e v Θ (fun b l => X b (v, l)) (fun b p => u b (aux_decl_62 fl v p.1, p.2)) = T.aux_sym_10171 fl κ none X := by
  rw [sum_comm]
  let Φ : (aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) ⊕ Fin (2 * κ) × H × L → F) → aux_sym_7418 := fun a =>
    aux_sym_294 (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = aux_decl_384 (fun b => a (.inl (b, fail)) = 1) X i) *
      (aux_sym_294 (AuxNs2245 κ none fun b k => a (.inl (b, k))) * T.aux_sym_1611 (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : aux_sym_9652 → (H × G) × Y → F, ∏ b, ∏ v, T.aux_sym_10369 v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (aux_decl_62 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : aux_sym_9652 → (H × G) × Y → F, T.aux_sym_196 e Θ *
      ∏ v, T.aux_sym_118 e v Θ (fun b l => X b (v, l)) (fun b p => u b (aux_decl_62 fl v p.1, p.2)) =
      aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [AuxNs6024.aux_sym_196, AuxNs6024.aux_sym_118, Φ, prod_mul_distrib, prod_eq_lem_128, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, aux_eq_lem_4920 (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = aux_decl_384 (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : aux_sym_9652 → Prop) i v l, aux_decl_384 S (fun b l => X b (v, l)) i l = aux_decl_384 S X i (v, l) := fun S i v l => by
        unfold aux_decl_384; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_eq_lem_564 0 e e.injective Φ, sum_eq_lem_922, AuxNs6024.aux_sym_10171, ← sum_eq_lem_59]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_eq_lem_59 fun sl : Fin (2 * κ) → H × L → F => aux_sym_294 (∀ i : Fin (2 * κ), sl i =
    aux_decl_384 (fun b => c (b, fail) = 1) X i) * (aux_sym_294 (AuxNs2245 κ none fun b k => c (b, k)) * T.aux_sym_1611 (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => aux_decl_384 (fun b => c (b, fail) = 1) X i), sum_eq_lem_921]
  by_cases hc : AuxNs2245 κ none fun b k => c (b, k)
  · rw [T.prod_eq_lem_86 hc, mul_assoc, sum_prod_eq_lem_34 fun b (u : (H × G) × Y → F) => ∏ v, T.aux_sym_10369 v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (aux_decl_62 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [AuxNs6024.aux_sym_7739, mul_sum]
  · simp only [aux_sym_7818 hc, zero_mul]

def AuxNs4271 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_prod_eq_lem_42 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : AuxNs4271 fl) (i₀ : G) (f : H → Z → aux_sym_7418) :
    ∑ θ : H × G → Z, ∏ v, (aux_sym_294 (∀ p, θ (aux_decl_62 fl v p) = θ (aux_decl_62 fl v (false, i₀))) * f v (θ (aux_decl_62 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra aux_sym_8036
  have h1 : ∀ v p, θ (aux_decl_62 fl v p) = θ (v, i₀) := fun v =>
    aux_lem_23864 (left_ne_zero_of_mul fun h0 => aux_sym_8036 (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [aux_decl_62, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end aux_sym_4249.AuxNs385.AuxNs821
