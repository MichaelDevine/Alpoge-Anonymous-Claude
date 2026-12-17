module

public import Proofs.Finset.FinsetCardOption18

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J AuxStruct224 L : Type} [Fintype J] [Fintype AuxStruct224] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : AuxStruct224 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def auxDef_176 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev AuxNs2891 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma aux_lem_26252 {κ : Type} (ρ : J × (Bool ⊕ AuxStruct224) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (aux_sym_6589 : ∀ j, aux_sym_9419 (v · j)) (hu : aux_sym_9419 u) (ψ : AuxNs2891 D → F) : aux_sym_5976 (8 * 2 ^ auxDef_176 D) fun z => aux_sym_294 (z o =
      ψ ((aux_decl_295 g (aux_decl_309 fun p => z (ρ p)) D y, fun s => v z ((aux_sym_192 g D s)⁻¹ y)), aux_decl_309 (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, aux_sym_9419 f → aux_sym_2032 1 f := fun ⟨i, φ, h⟩ => funext h ▸ aux_sym_2032.aux_sym_62 i φ
  have t : ∀ j, aux_sym_2032 2 fun z : κ → F => aux_decl_309 (fun p => z (ρ p)) j := fun j => (aux_sym_2032.aux_sym_353 _).aux_sym_105 (.aux_sym_353 _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (aux_lem_16218 g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have aux_sym_6193 := card_lem_34 fun s => (f s ((aux_sym_192 g D s)⁻¹ y)).aux_sym_105 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (aux_sym_6193.aux_sym_105 (card_lem_34 fun s => l (aux_sym_6589 ((aux_sym_192 g D s)⁻¹ y))) Prod.mk).aux_sym_105
    ((t y).aux_sym_105 ((l (aux_sym_6589 y)).aux_sym_105 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact aux_lem_29348 (((aux_sym_2032.aux_sym_353 o).aux_sym_105 view fun a b => aux_sym_294 (a = b)).mono (by simp [auxDef_176]; omega))

def AuxNs2891.aux_sym_98 {D : ℕ} (b : Bool) (p : AuxNs2891 D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def AuxNs2891.aux_decl_142 {D : ℕ} (b : Bool) (p : AuxNs2891 D) : F := cond b (aux_sym_294 (p.2.1 true) * p.2.2.1) (aux_sym_10991 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ AuxStruct224) → ι) (ρ' : J × L → ι)

lemma card_lem_86 : aux_sym_6047 (card (Bool × J) * (8 * 2 ^ auxDef_176 D))
    fun (z : ι → F) (p : Bool × J) => aux_sym_294 (aux_sym_98 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aux_sym_209
  exact aux_lem_33111 (card_lem_107 fun p : Bool × J => aux_lem_26252 g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => aux_sym_294 (u.aux_sym_98 p.1)) fun z => aux_eq_lem_4920 funext_iff

lemma card_eq_lem_68 (hk : card J < 2 ^ n) (r : Bool × J → ι) : aux_sym_6047 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => aux_sym_7789 n (aux_sym_1771 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aux_sym_209
  refine aux_lem_33111 (card_lem_107 fun b => card_eq_lem_134 (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .aux_sym_353 _) fun _ _ => .aux_sym_353 _) fun z => aux_eq_lem_4920 ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact aux_sym_845 ((card_le_univ _).trans_lt hk),
    fun h => congrFun (aux_sym_4108 h)⟩

def aux_sym_10363 (c : J × (Bool ⊕ AuxStruct224) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : aux_sym_5128 (t + 1) L → F :=
  Sum.elim (aux_sym_135 g D e₄ e₅ c ν j) fun p => aux_decl_142 g D c (fun y => z (y, p.2)) p.1 j

lemma card_lem_57 (r : Bool → J → Fin n → ι) : aux_sym_6047 (card (J × aux_sym_5128 (t + 1) L) * (8 * 2 ^ auxDef_176 D))
    fun (z : ι → F) (p : J × aux_sym_5128 (t + 1) L) =>
      aux_sym_10363 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aux_sym_209
  let κ := ι ⊕ J × aux_sym_5128 (t + 1) L
  refine aux_lem_33111 (card_lem_107 ?_) fun z => aux_eq_lem_4920 funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact aux_lem_26252 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => aux_sym_294 (u.2.1 true ∨ u.aux_sym_98 true)
  · refine i.cases (aux_lem_26252 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => aux_sym_294 (u.aux_sym_98 b)) fun j => ?_
    exact aux_lem_26252 g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => aux_lem_2087 e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (aux_lem_2087 e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.aux_sym_98 b then u.2.2.2 else u.aux_decl_142 b
  · exact aux_lem_26252 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .aux_sym_353 (.inl (ρ' (y, i.2)))) (.const 0)
      (AuxNs2891.aux_decl_142 i.1)

lemma card_lem_58 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × aux_sym_5128 (t + 1) L → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (card J * (50 * 2 ^ auxDef_176 D * (n + card (aux_sym_5128 (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      aux_sym_10363 g D e₄ e₅ (fun p => z (ρ p)) (aux_sym_1009 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (card_lem_86 g D ρ).use ((card_eq_lem_68 hk Sum.inr).use
    ((card_lem_57 g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (aux_lem_20789 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine aux_lem_18852 (aux_lem_33111 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, aux_sym_9302]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have aux_sym_1247 : 1 ≤ 2 ^ auxDef_176 D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ auxDef_176 D = a, card (aux_sym_5128 (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_1247
    ring_nf
    omega

end
end aux_sym_4249.AuxNs385.AuxNs228
