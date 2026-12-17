import Proofs.General.AuxLemmas1470
import Proofs.IntermediateField.IntermediateFieldMatrixComplex

set_option autoImplicit false
namespace aux_sym_4729.J
open aux_sym_6671
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : aux_sym_10109}
theorem aux_decl_434 (G : Sc) : aux_sym_8270^[0] G = G := rfl
theorem aux_sym_7635 (G : Sc) : aux_sym_8270^[1] G = aux_sym_8270 G := by rw [Function.iterate_one]
theorem aux_sym_4725 (G : Sc) : aux_sym_8270^[2] G = aux_sym_8270 (aux_sym_8270 G) := by rw [Function.iterate_succ_apply', aux_sym_7635]
theorem aux_sym_5959 (G : Sc) : aux_sym_8270^[3] G = aux_sym_8270 (aux_sym_8270 (aux_sym_8270 G)) := by rw [Function.iterate_succ_apply', aux_sym_4725]
theorem aux_sym_6145 (G : Sc) : aux_sym_8270^[4] G = aux_sym_8270 (aux_sym_8270 (aux_sym_8270 (aux_sym_8270 G))) := by rw [Function.iterate_succ_apply', aux_sym_5959]
theorem aux_sym_2504.aux_sym_212 (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = aux_sym_8270^[k] G) (h : ∀ F, AuxStruct114 F → B m ≤ F → X (T (aux_sym_8270^[i] F))) : aux_sym_2504 m (k + i) X :=
  .aux_decl_436 k fun F g l => e _ ▸ h F g l
theorem aux_sym_2504.aux_sym_76 (h : aux_sym_2504 m i X) (g : AuxStruct114 F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = aux_sym_8270^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (aux_sym_8270^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem aux_sym_2504.aux_lem_127 (M : AuxNs407 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = aux_sym_8270^[k] (aux_sym_4729.aux_sym_17 (aux_sym_8270^[j] G)))
    (h : ∀ F, AuxStruct114 F → B m ≤ F → X (T (aux_sym_8270^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : aux_sym_2504 (m + 1) k X :=
  .aux_sym_17 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem aux_sym_2504.aux_sym_8265 (h : ∀ F G, AuxStruct114 F → B m ≤ F → (∀ R, aux_sym_4729.aux_sym_17 (aux_sym_8270 (aux_sym_8270^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : aux_sym_2504 (m + 1) 0 X := fun G _ l =>
  h _ G (aux_lem_28081 a) le_rfl (by have := (aux_lem_30292 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → AuxStruct114 F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (aux_lem_28081 a) le_rfl

theorem aux_sym_7446 {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : aux_sym_1701 a z) (l : a ≤ b) : aux_sym_1701 b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem aux_lem_20432 {K α : Type} [Field K] {T : aux_sym_4578 K} [AuxNs165 K α] {a b : ℕ} {P : T.W → α → Prop} (h : auxDef_1846 T a P) (l : a ≤ b) : auxDef_1846 T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => aux_sym_7446 (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => aux_sym_7446 (q.2 μ) l⟩
theorem aux_lem_26632 {D : AuxStruct54} {a b : ℕ} (h : aux_sym_2788 D a) (l : a ≤ b) : aux_sym_2788 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => aux_sym_7446 (h.2.2 j) l⟩
theorem aux_lem_20285 (h : AuxNs3439 F S) (l : ∀ R, aux_sym_6058 R → F R ≤ G R) : AuxNs3439 G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, aux_sym_7446 n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => aux_lem_20432 (h.aux_sym_8744 D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def aux_sym_7322 (S : aux_sym_10109) : Prop := AuxNs3439 aux_sym_849 S ∧ ∀ D, AuxStruct65 (S.C D)
theorem aux_decl_200 (h : aux_sym_2504 m i auxDef_11663) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : auxDef_11663 aux_sym_849 :=
  (h _ (aux_lem_28081 a.1) le_rfl).imp fun _ n => aux_lem_20285 n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem aux_decl_435 (n : aux_sym_7322 S) : aux_sym_2504 13 0 fun F => AuxNs3439 F S := fun _ _ l => aux_lem_20285 n.1 fun R _ => (aux_le_lem_9940 13 R).trans (l R)
theorem aux_lem_4387 : aux_sym_2504 13 0 aux_decl_957 := fun _ g l => ⟨g, fun R => (aux_le_lem_9940 13 R).trans (l R)⟩
theorem aux_sym_8227 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : aux_sym_6058 R) :
    aux_sym_8270^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end aux_sym_4729.J
