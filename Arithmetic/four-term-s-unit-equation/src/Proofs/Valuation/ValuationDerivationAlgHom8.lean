import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def AuxStruct20.AuxNs3805 : Prop := ∀ i, ∃ η Φ, AuxNs454 (A.z i) (A.c i) η Φ ∧ (A.H i).toAuxStruct28.AuxNs1035 η ∧ AuxNs3358 (A.z i) (A.c i) η
def AuxStruct20.AuxNs465 (s : A.I × K) (w : Valuation F Γ) : Prop := (AuxStruct101 (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (aux_sym_9748 (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, aux_sym_7570 (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def AuxStruct20.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := aux_sym_9748 (w (A.z s.1 - ι s.2)) - aux_sym_9748 (w (D (A.z s.1)))
def AuxStruct20.auxDef_9895 (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, AuxStruct101 (A.c s.1) b ∧ ∀ g ∈ base, aux_sym_9748 ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ aux_sym_9748 (w g)
def AuxStruct20.valuationDef_6 (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := AuxStruct101 (A.c s.1) s.2 ∧ ∀ g ∈ T,
  aux_sym_9748 (w g) = aux_sym_9748 ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure AuxNs160 (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → aux_sym_348 p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  aux_sym_7026 : ∀ e, A.AuxNs465 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.auxDef_9895 base (src e) ((S e.1).w e.2) ∨
    A.valuationDef_6 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), aux_sym_9748 ((S e'.1).w e'.2 g) = -aux_sym_9748 ((S e.1).w e.2 g) ∧
      aux_sym_6360 ((S e'.1).w e'.2 g) = aux_sym_6360 ((S e.1).w e.2 g) - len * aux_sym_9748 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  aux_sym_7863 : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ AuxNs451 (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = aux_sym_7863 e.1 b)
  aux_sym_5571 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, AuxStruct101 (A.c i) a → (∃ g ∈ base, aux_sym_9748 ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.valuationDef_6 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def auxDef_11376 : Prop := Over fun _ _ _ _ _ D => ∀ l (A : AuxStruct20 l D), aux_decl_37 D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (AuxNs160 A base T)
def normDef_33 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, normDef_18 p l → aux_decl_799 D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : AuxStruct20 l D, A.AuxNs3805
def normDef_30 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, normDef_18 p l → aux_decl_799 D α x y → 1 < ‖α‖ →
  ∃ A : AuxStruct20 l D, A.AuxNs3805
def auxDef_598 : Prop := AuxNs6103 → aux_decl_610 → valuationAlgHomNormDef → auxDef_3301 → normDef_33
def auxDef_10422 : Prop := AuxNs6103 → aux_decl_610 → valuationAlgHomNormDef → auxDef_3301 → normDef_30
def auxDef_10456 : Prop := auxDef_11376 → AuxNs115

theorem aux_lem_22860 (h : auxDef_598) : auxDef_12546 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem aux_lem_4090 (h : auxDef_10422) : auxDef_10623 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end aux_sym_5167.AuxNs899
