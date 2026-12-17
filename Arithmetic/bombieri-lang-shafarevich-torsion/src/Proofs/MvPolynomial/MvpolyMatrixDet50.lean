import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Galois.GaloisIntermediateFieldNumberField17

noncomputable section

open MvPolynomial aux_sym_4970.AuxStruct245

namespace aux_sym_4033.aux_sym_7037

def auxDef_11555 : Prop := (∀ Γ P Q, aux_sym_4950 Γ P → aux_sym_4950 Γ Q → (aux_sym_4950 Γ fun a => P a ∨ Q a) ∧ aux_sym_4950 Γ fun a => P a → Q a) ∧
  (∀ Γ F G, aux_sym_2464 Γ F → aux_sym_2464 Γ G → (aux_sym_2464 Γ fun a => (F a)⁻¹) ∧ aux_sym_2464 Γ fun a => F a / G a) ∧
  (auxDef_11751 fun Γ ι _ _ => (∀ P : ∀ a, ι a → Prop, (aux_sym_4950 (Γ.aux_sym_9982 ι) fun z => P z.1 z.2) → aux_sym_4950 Γ fun a => ∃ i, P a i) ∧
    ∀ P : ∀ a, (ι a → ℂ) → Prop, (aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => P z.1 z.2) → aux_sym_4950 Γ fun a => ∃ x, P a x) ∧
  ∀ (Γ : AuxStruct232) (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → ℂ), aux_sym_4937 Γ p → aux_sym_3583 Γ M →
    aux_sym_2464 Γ fun a => (Matrix.of fun i j => M a (i, j)).det

def complexDef_230 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (t : Γ.α → ℂ), aux_sym_4937 Γ b → aux_sym_3583 Γ y → aux_sym_2464 Γ t →
  (aux_sym_4950 Γ fun a => Val (b a) (y a) (t a)) ∧ (aux_sym_4950 Γ fun a => auxDef_11332 (b a) (y a) (t a)) ∧ aux_sym_4950 Γ fun a => aux_sym_9507 (b a) (y a) (t a)

def complexDef_58 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (b : Γ.α → ℕ) (y : ∀ a, ι a → ℂ), aux_sym_4937 Γ b → aux_sym_3583 Γ y →
  (aux_sym_4950 Γ fun a => aux_sym_311 (b a) (y a)) ∧ ∀ (t : Γ.α → ℂ) (v : ∀ a, ι a → ℂ), aux_sym_2464 Γ t → aux_sym_3583 Γ v →
    aux_sym_4950 Γ fun a => AuxNs153 (b a) (y a) (t a) (v a)

def complexDef_364 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (κ : Γ.α → Type) [∀ a, aux_decl_845 (κ a)] [∀ a, Fintype (κ a)] (b c : Γ.α → ℕ)
  (y : ∀ a, ι a → ℂ) (h h' : ∀ a, Fin (c a) → κ a → ℂ), aux_sym_6522 Γ κ → aux_sym_4937 Γ b → aux_sym_4937 Γ c → aux_sym_3583 Γ y →
  (aux_sym_3583 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) → (aux_sym_3583 Γ fun a (q : Fin (c a) × κ a) => h' a q.1 q.2) →
    aux_sym_4950 Γ fun a => AuxNs2555 (b a) (y a) (h a) (h' a)

def complexDef_478 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), aux_sym_4937 Γ E → aux_sym_4937 Γ b →
  aux_sym_4937 Γ p → aux_sym_3583 Γ y → aux_sym_3583 Γ τ → aux_sym_4950 Γ fun a => optionDef_24 (E a) (b a) (y a) (τ a)

def complexDef_573 : Prop := ∀ (Γ : AuxStruct232) (n d N : Γ.α → ℕ) (y : ∀ a, aux_sym_6119 (n a) (d a) (N a) → ℂ), aux_sym_4937 Γ n → aux_sym_4937 Γ d → aux_sym_4937 Γ N → aux_sym_3583 Γ y →
  (aux_sym_6522 Γ fun a => aux_sym_6119 (n a) (d a) (N a)) ∧ (aux_sym_3715 Γ fun a => aux_decl_791 (y a)) ∧ aux_sym_4950 Γ fun a => AuxNs3220 (y a)

def mvpolyComplexDef_20 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (E b n : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (F : ∀ a, MvPolynomial (Fin (n a)) ℂ),
  aux_sym_4937 Γ E → aux_sym_4937 Γ b → aux_sym_4937 Γ n → aux_sym_3583 Γ y → aux_sym_3715 Γ F → aux_sym_4950 Γ fun a => mvpolyMatrixCoeffDef_4 (E a) (b a) (F a) (y a)

structure AuxStruct251 : Prop where
  aux_sym_9284 : AuxStruct41 → auxDef_11555
  aux_sym_4884 : AuxStruct41 → auxDef_11555 → complexDef_230
  aux_sym_6486 : AuxStruct41 → auxDef_11555 → complexDef_58
  aux_sym_10036 : AuxStruct41 → auxDef_11555 → complexDef_230 → complexDef_364
  aux_sym_3210 : AuxStruct41 → auxDef_11555 → complexDef_230 → complexDef_58 → complexDef_364 → complexDef_478
  aux_sym_9690 : AuxStruct41 → auxDef_11555 → complexDef_573
  aux_sym_787 : AuxStruct41 → auxDef_11555 → derivationMvpolyMatrixDef_4 → complexDef_230 → complexDef_478 → mvpolyComplexDef_20
  AuxNs3231 : auxDef_13449 → AuxStruct41 → complexComputableDef_2 → auxDef_11555 → complexDef_573 → mvpolyComplexDef_20 → AuxNs416 → AuxNs255

theorem aux_lem_28438 (aux_sym_6360 : auxDef_13449) (k : AuxStruct41) (s : complexComputableDef_2) (q : AuxStruct251) (l : AuxStruct97) (ce : AuxNs66) (ch : numberFieldFinrankLogDef_19) (aux_sym_4494 : AuxNs1184)
    (aux_sym_6682 : derivationMvpolyMatrixDef_4) (gi : mvpolyCoeffDef_21) (aux_sym_2758 : auxDef_9113) (aux_sym_3428 : numberFieldIdealFinsetDef_2) (sh : numberFieldFinrankAlgHomDef_4) (aux_sym_8261 : mvpolyCoeffDef_18) (aux_sym_7125 : AuxNs1765)
    (ta : numberFieldTraceRingHomDef) : numberFieldMvpolyFinrankDef_57 ∧ AuxNs3606 ∧ auxDef_4835 ∧ AuxNs20 :=
  have m := q.aux_sym_9284 k
  have v := q.aux_sym_4884 k m
  have sz := l.aux_sym_2246 l.C1
  have aux_sym_3644 := q.AuxNs3231 aux_sym_6360 k s m (q.aux_sym_9690 k m) (q.aux_sym_787 k m aux_sym_6682 v (q.aux_sym_3210 k m v (q.aux_sym_6486 k m) (q.aux_sym_10036 k m v)))
    (l.aux_sym_2359 aux_sym_6682 aux_sym_4494 sz l.aux_sym_6164 (l.aux_sym_10324 sz (l.aux_sym_11020 l.C1) ce) l.aux_sym_6541)
  have el := l.D2 l.C0 l.D1
  have ge := l.aux_sym_8961 l.C0 l.aux_sym_1531 aux_sym_6682 sh l.aux_sym_6164 l.aux_sym_6541 aux_sym_3644 ch el (l.aux_sym_753 aux_sym_6682 gi l.aux_sym_6541) (l.aux_sym_4567 l.C0 l.aux_sym_1531 l.C1)
  have aux_sym_9222 := l.aux_sym_8256 l.C0 l.aux_sym_1531 el aux_sym_6682 aux_sym_3428
  have aux_sym_9739 := l.aux_sym_542 l.C0 aux_sym_6682
  have aux_sym_7625 := l.aux_sym_4637
  have aux_sym_9440 := l.AuxNs3280 l.C0 l.aux_sym_1531 aux_sym_6682 aux_sym_3428 sh aux_sym_9222 aux_sym_8261 aux_sym_9739 (l.AuxNs4242 l.C0 l.aux_sym_1531 aux_sym_3428 aux_sym_7625 aux_sym_7125 ta) ge
  have sp := l.aux_sym_7054 l.C0 l.aux_sym_1531 aux_sym_2758 aux_sym_6682 gi aux_sym_3428 sh (l.fld_712 l.C0 l.aux_sym_1531) aux_sym_9440
  ⟨l.aux_sym_10177 l.C0 l.aux_sym_1531 aux_sym_6682 aux_sym_3428 sh aux_sym_9440, l.aux_sym_7522 l.C0 l.aux_sym_1531 aux_sym_6682 aux_sym_3428 aux_sym_9222 aux_sym_8261 aux_sym_9739 aux_sym_7625 aux_sym_9440, sp, l.AuxNs1373 l.C0 (l.aux_sym_3454 sh) sp⟩

end aux_sym_4033.aux_sym_7037
