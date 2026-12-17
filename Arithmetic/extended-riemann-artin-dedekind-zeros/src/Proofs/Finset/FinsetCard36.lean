module

public import Proofs.Finset.FinsetCardOption66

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
variable {J AuxStruct224 L : Type} [Fintype J] [Fintype AuxStruct224] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : AuxStruct224 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def auxDef_176 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev AuxNs2891 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma aux_lem_26252 {κ : Type} (ρ : J × (Bool ⊕ AuxStruct224) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (aux_sym_6589 : ∀ j, aux_sym_9419 (v · j)) (hu : aux_sym_9419 u) (ψ : AuxNs2891 D → F) :
    aux_sym_5976 (8 * 2 ^ auxDef_176 D) fun z => aux_sym_294 (z o = ψ ((aux_decl_295 g (aux_decl_309 fun p => z (ρ p)) D y,
      fun s => v z ((aux_sym_192 g D s)⁻¹ y)), aux_decl_309 (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, aux_sym_9419 f → aux_sym_2032 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact aux_sym_2032.aux_sym_62 i φ
  have h_step_40749 (j : J) : aux_sym_2032 2 fun z : κ → F => aux_decl_309 (fun p => z (ρ p)) j :=
    (aux_sym_2032.aux_sym_353 (ρ (j, .inl true))).aux_sym_105 (aux_sym_2032.aux_sym_353 (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (aux_lem_16218 g h_step_40749 r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have h_step_53483 := card_lem_34 fun r => (hfr r ((aux_sym_192 g D r)⁻¹ y)).aux_sym_105 (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := card_lem_34 fun s : Fin (D + 1) => lit _ (aux_sym_6589 ((aux_sym_192 g D s)⁻¹ y))
  refine aux_lem_29348 (((aux_sym_2032.aux_sym_353 o).aux_sym_105 ((h_step_53483.aux_sym_105 hvs Prod.mk).aux_sym_105 ((h_step_40749 y).aux_sym_105
    ((lit _ (aux_sym_6589 y)).aux_sym_105 (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => aux_sym_294 (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [auxDef_176]; ring)

def AuxNs2891.aux_sym_98 {D : ℕ} (b : Bool) (p : AuxNs2891 D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def AuxNs2891.aux_decl_142 {D : ℕ} (b : Bool) (p : AuxNs2891 D) : F :=
  cond b (aux_sym_294 (p.2.1 true) * p.2.2.1) (aux_sym_10991 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ AuxStruct224) → ι) (ρ' : J × L → ι)

lemma card_lem_86 : aux_sym_6047 (card (Bool × J) * (8 * 2 ^ auxDef_176 D))
    fun (z : ι → F) (p : Bool × J) => aux_sym_294 (aux_sym_98 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aux_sym_209
  exact aux_lem_33111 (card_lem_107 fun p : Bool × J => aux_lem_26252 g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => aux_sym_294 (AuxNs2891.aux_sym_98 p.1 w))
    fun x => aux_eq_lem_4920 funext_iff

lemma card_eq_lem_68 (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    aux_sym_6047 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      aux_sym_7789 n (aux_sym_1771 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aux_sym_209
  refine aux_lem_33111 (card_lem_107 fun b => card_eq_lem_134 (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ _ => aux_sym_9419.aux_sym_353 _)
    fun x => aux_eq_lem_4920 ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg aux_sym_8261 (funext (h b t))).trans
      (aux_sym_845 ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (aux_sym_4108 (h b t)) k⟩

def aux_sym_10363 (c : J × (Bool ⊕ AuxStruct224) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    aux_sym_5128 (t + 1) L → F :=
  Sum.elim (aux_sym_135 g D e₄ e₅ c ν j) fun p => aux_decl_142 g D c (fun y => z (y, p.2)) p.1 j

lemma card_lem_57 (r : Bool → J → Fin n → ι) : aux_sym_6047 (card (J × aux_sym_5128 (t + 1) L) * (8 * 2 ^ auxDef_176 D))
    fun (z : ι → F) (p : J × aux_sym_5128 (t + 1) L) =>
      aux_sym_10363 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aux_sym_209
  refine aux_lem_33111 (card_lem_107 fun p => ?_) fun x => aux_eq_lem_4920 funext_iff
  have aux_sym_2167 := aux_lem_26252 g D (κ := ι ⊕ J × aux_sym_5128 (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact aux_sym_2167 _ j (fun _ => .const 0) (.const 0)
      fun w => aux_sym_294 (w.2.1 true ∨ AuxNs2891.aux_sym_98 true w)
  · cases i using Fin.cases with
    | zero =>
      exact aux_sym_2167 _ j (fun _ => .const 0) (.const 0)
        fun w => aux_sym_294 (AuxNs2891.aux_sym_98 b w)
    | succ i =>
      exact aux_sym_2167 _ j (fun y => aux_lem_2087 e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (aux_lem_2087 e₅ (fun k => .inl (r b j k)) i)
        fun w => if AuxNs2891.aux_sym_98 b w then w.2.2.2 else AuxNs2891.aux_decl_142 b w
  · exact aux_sym_2167 _ j (fun y => aux_sym_9419.aux_sym_353 (.inl (ρ' (y, l)))) (aux_sym_9419.aux_sym_353 (.inr (j, .inr (b, l))))
      (AuxNs2891.aux_decl_142 b)

lemma card_lem_58 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × aux_sym_5128 (t + 1) L → F) → aux_sym_7418}
    (h : aux_sym_5976 s Φ) : aux_sym_5976 (card J * (50 * 2 ^ auxDef_176 D * (n + card (aux_sym_5128 (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => aux_sym_10363 g D e₄ e₅ (fun p => z (ρ p))
        (aux_sym_1009 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((card_lem_86 g D ρ).use <| (card_eq_lem_68 hk fun q => .inr q).use <|
    (card_lem_57 g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    aux_lem_20789 h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [aux_sym_1009, aux_sym_1771, aux_sym_332, aux_sym_9302]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := auxDef_176 D))
    rw [hc, hm]
    ring_nf
    omega

end
end aux_sym_4249.AuxNs385.AuxNs228
