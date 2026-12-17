import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.Scheme.SchemeIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix

def aux_sym_849 : ℕ → ℕ := ack 13
structure aux_decl_957 (F : ℕ → ℕ) : Prop extends AuxStruct114 F where
  aux_sym_1305 : ∀ R, aux_sym_849 R ≤ F R
def AuxStruct65 {D : AuxStruct54} (C : D.AuxNs171) : Prop := ∃ h : auxDef_11663 aux_sym_849, C = h.choose.C D
theorem AuxStruct65.aux_sym_376 {D D' : AuxStruct54} {C : D.AuxNs171} {C' : D'.AuxNs171} (h : AuxStruct65 C) (h' : AuxStruct65 C') : ∃ S, AuxNs3439 aux_sym_849 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem aux_exists_lem_475 (h : auxDef_11663 aux_sym_849) : ∃ S, AuxNs3439 aux_sym_849 S ∧ ∀ D, AuxStruct65 (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def iInfDef_8 (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem aux_le_lem_3307 {P : ℕ → Prop} {R : ℕ} (h : P R) : iInfDef_8 P ≤ R := iInf₂_le R h
theorem aux_lem_26432 {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : iInfDef_8 P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ iInfDef_8 P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def auxDef_3007 (P : ∀ D : AuxStruct54, D.AuxNs171 → ℕ → ℕ → Prop) : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M R, aux_sym_2788 D R → AuxStruct65 C → AuxNs34 M R → P D C M R
def auxDef_8773 : Prop := auxDef_3007 fun D C M R => aux_sym_4729.F.AuxStruct249 D M (C.θ M) (F R) (aux_decl_357 D.n (F R))
def auxDef_2017 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, aux_sym_4729.F.AuxStruct249 D M (C.θ M) b (aux_decl_357 D.n b)
def auxDef_12049 : Prop := auxDef_3007 fun _ C _ R => AuxNs6837 C (F R) ∧ AuxNs4246 C (F R) ∧ AuxNs1367 C (F R)
def auxDef_12833 : Prop := auxDef_3007 fun D C M R => aux_sym_4729.F.auxDef_4024 D M (C.θ M) (F R)
def auxDef_1429 : Prop := ∀ F, aux_decl_957 F → auxDef_12049 F → auxDef_12833 (aux_sym_8270 F)
def auxDef_13442 : Prop := auxDef_3007 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ AuxNs400 D.L D.y₀ θ' M (F R) ζ' ∧ aux_sym_4729.F.aux_sym_6157 D (C.θ M) θ' ζ' a
def auxDef_5913 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ J' ∈ aux_sym_94 L J, (∀ Γ s c, (AuxNs73 L J Γ s → AuxNs73 L J' Γ s) ∧
  (AuxNs6479 L J' Γ c → AuxNs6479 L J Γ c)) ∧ ∀ M R r (θ' : Fin r → aux_sym_2504 L J' → ℂ) ζ c k, AuxNs400 L J' θ' M R ζ → AuxNs203 L J' θ' M ζ c k →
    ∃ θ : Fin r → aux_sym_2504 L J → ℂ, AuxNs400 L J θ M R ζ ∧ AuxNs203 L J θ M ζ c k
structure AuxStruct123 : Prop where
  aux_sym_8744 : aux_decl_957 F ∧ ∀ R, aux_sym_6058 R → F R ≤ ack 18 R
  aux_sym_5355 : auxDef_11663 aux_sym_849
  aux_sym_3129 : aux_sym_3415 F
  aux_sym_10990 : auxDef_8773 F
  aux_sym_822 : auxDef_12833 F
def auxDef_6071 : Prop := aux_sym_4729.F.schemeIntermediateFieldDef → aux_sym_4729.F.auxDef_9597 → auxDef_5913 → ∀ F, AuxStruct123 F → auxDef_13442 F → AuxNs2938 ∧ auxDef_2724
def auxDef_10195 : Prop := aux_sym_4729.F.schemeIntermediateFieldDef → aux_sym_4729.F.auxDef_9597 → aux_sym_4729.F.auxDef_12833 → aux_sym_4729.F.auxDef_13442 → (∃ S, aux_sym_6671.aux_sym_7375 S) → auxDef_2017 → AuxNs2861

end aux_sym_4729
