module
public import Proofs.Matrix.MatrixFinsetCard13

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
  classical
  let _ : Val := Val.aux_sym_209
  have key : ∀ y : aux_sym_9652 × H × L → F, ((∀ q : aux_sym_9652 × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
      ∀ i : Fin (2 * κ), aux_decl_384 (fun b => c b fail = 1) X i = aux_decl_384 (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔
      y = fun q => if c q.1 fail = 1 then X q.1 q.2 else 0 := by
    intro y
    constructor
    · rintro ⟨h0, hp⟩
      funext q
      obtain ⟨b, p⟩ := q
      by_cases hb : c b fail = 1
      · have hi := hp ⟨aux_sym_332 (fun b => c b fail = 1) b, (aux_lt_lem_1161 (S := fun b => c b fail = 1) hb).trans_le (by convert h.aux_le_lem_1365)⟩
        simp only [aux_eq_lem_5703 (S := fun b => c b fail = 1) hb] at hi
        simp [hb, hi]
      · simp [hb, h0 (b, p) hb]
    · rintro rfl
      refine ⟨fun q hq => by simp [hq], fun i => funext fun p => ?_⟩
      rw [aux_sym_3300, aux_sym_3300]
      exact congrFun (aux_eq_lem_9633 fun j hj => by simp [hj]) _
  simp only [AuxNs6024.aux_sym_1611, key, sum_eq_lem_921]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp [hb]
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
  classical
  let _ : Val := Val.aux_sym_209
  let Ψ : (aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F) → (Fin (2 * κ) → H × L → F) → aux_sym_7418 := fun c sl =>
    aux_sym_294 (sl = fun i : Fin (2 * κ) => aux_decl_384 (fun b => c b fail = 1) X i) * (aux_sym_294 (AuxNs2245 κ none c) * (T.aux_sym_1611 c sl *
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.aux_sym_10369 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (aux_decl_62 fl v p.1, p.2)))))
  have hS : ∀ (S : aux_sym_9652 → Prop) (sl : Fin (2 * κ) → H × L → F),
      (∀ v : H, ∀ i : Fin (2 * κ), (fun l => sl i (v, l)) = aux_decl_384 S (fun b l => X b (v, l)) i) ↔
        sl = fun i : Fin (2 * κ) => aux_decl_384 S X i := by
    intro S sl
    simp only [funext_iff, aux_sym_3300, Prod.forall]
    exact ⟨fun h i v l => h v i l, fun h v i l => h i v l⟩
  have hU : ∀ c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F, (∑ u : aux_sym_9652 → (H × G) × Y → F, ∏ v, ∏ b,
      T.aux_sym_10369 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => u b (aux_decl_62 fl v p.1, p.2)))) =
      ∏ b, ∑ w : (H × G) × Y → F, ∏ v,
        T.aux_sym_10369 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (aux_decl_62 fl v p.1, p.2))) := fun c =>
    (Finset.sum_congr rfl fun u _ => Finset.prod_comm).trans
      (sum_prod_eq_lem_34 (X := fun _ : aux_sym_9652 => (H × G) × Y → F) fun b w => ∏ v,
        T.aux_sym_10369 v (Sum.elim (c b) (Sum.elim (fun l => X b (v, l)) fun p => w (aux_decl_62 fl v p.1, p.2))))
  have hA : ∀ Θ : P → F, ∑ u : aux_sym_9652 → (H × G) × Y → F, T.aux_sym_196 e Θ *
      ∏ v, T.aux_sym_118 e v Θ (fun b l => X b (v, l)) (fun b p => u b (aux_decl_62 fl v p.1, p.2)) =
      aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))) := by
    intro Θ
    rw [← Finset.mul_sum]
    simp only [AuxNs6024.aux_sym_118, Finset.prod_mul_distrib, prod_eq_lem_128]
    rw [← Finset.mul_sum, hU (fun b k => Θ (e (.inl (b, k)))),
      aux_eq_lem_4920 (hS (fun b => Θ (e (.inl (b, fail))) = 1) fun i p => Θ (e (.inr (i, p))))]
    simp only [Ψ, AuxNs6024.aux_sym_196]
    ring
  have hD : ∀ c : aux_sym_9652 → aux_sym_6424 ⊕ AuxStruct196 → F, ∑ sl, Ψ c sl = aux_sym_294 (AuxNs2245 κ none c) * ∏ b, ∑ u, T.aux_sym_7739 fl (c b) (X b) u := by
    intro c
    simp only [Ψ, sum_eq_lem_921]
    by_cases h : AuxNs2245 κ none c
    · rw [T.prod_eq_lem_86 h X]
      congr 1
      simp only [AuxNs6024.aux_sym_7739, ← Finset.mul_sum, Finset.prod_mul_distrib]
    · rw [aux_sym_7818 h, zero_mul, zero_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ Θ : P → F, aux_sym_294 (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) *
        Ψ (fun b k => Θ (e (.inl (b, k)))) (fun i p => Θ (e (.inr (i, p)))) :=
        Finset.sum_congr rfl fun Θ _ => hA Θ
    _ = ∑ a : aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) ⊕ Fin (2 * κ) × H × L → F,
        Ψ (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) :=
        sum_eq_lem_564 (0 : F) e e.injective fun a => Ψ (fun b k => a (.inl (b, k))) fun i p => a (.inr (i, p))
    _ = ∑ c' : aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) → F, ∑ sl' : Fin (2 * κ) × H × L → F,
        Ψ (fun b k => c' (b, k)) (fun i p => sl' (i, p)) := sum_eq_lem_922 _
    _ = ∑ c' : aux_sym_9652 × (aux_sym_6424 ⊕ AuxStruct196) → F, ∑ sl, Ψ (fun b k => c' (b, k)) sl :=
        Finset.sum_congr rfl fun c' _ => sum_eq_lem_59 fun sl => Ψ (fun b k => c' (b, k)) sl
    _ = ∑ c, ∑ sl, Ψ c sl := sum_eq_lem_59 fun c => ∑ sl, Ψ c sl
    _ = T.aux_sym_10171 fl κ none X := Finset.sum_congr rfl fun c _ => hD c

def AuxNs4271 (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_prod_eq_lem_42 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : AuxNs4271 fl) (i₀ : G) (f : H → Z → aux_sym_7418) :
    ∑ θ : H × G → Z, ∏ v, (aux_sym_294 (∀ p, θ (aux_decl_62 fl v p) = θ (aux_decl_62 fl v (false, i₀))) * f v (θ (aux_decl_62 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty H›
  symm
  refine Fintype.sum_of_injective (fun y _ => y) (fun a b h => congrFun h (v₀, i₀)) _ _ ?_ ?_
  · intro θ hθ
    by_contra aux_sym_8036
    apply hθ
    have aux_sym_6589 : ∀ v p, θ (aux_decl_62 fl v p) = θ (aux_decl_62 fl v (false, i₀)) := fun v =>
      aux_lem_23864 (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 aux_sym_8036 v (Finset.mem_univ _)))
    have he : ∀ v i, θ (v, i) = θ (v, i₀) := fun v i => aux_sym_6589 v (false, i)
    have hq : ∀ v, θ (v, i₀) = θ (v₀, i₀) := by
      refine fun v => h (fun w => θ (w, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
      have h1 := aux_sym_6589 (fl i v) (true, i)
      simp only [aux_decl_62, Bool.cond_true, Bool.cond_false, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      rw [← h1, he v i]
    refine ⟨θ (v₀, i₀), funext fun q => ?_⟩
    obtain ⟨v, i⟩ := q
    rw [he v i, hq v]
  · intro y
    simp [aux_eq_lem_2840]

end
end aux_sym_4249.AuxNs385.AuxNs821
