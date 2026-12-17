import Proofs.IntermediateField.IntermediateFieldValuationDerivation67
import Proofs.Valuation.ValuationAlgHom2

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def norm_aux (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def AuxNs417 (t : F) : Set (Valuation F Γ) :=
  {w | norm_aux K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def AuxNs1678 (t : F) (k : ℕ) : Set F := {g | ∀ u, aux_sym_9762 K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ AuxNs417 K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def AuxStruct24 (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def aux_sym_326 (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def aux_sym_4585 (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (aux_sym_10853 : (F → F) → Set F), base.Finite → (∀ δ, (aux_sym_10853 δ).Finite) →
    ∃ C : Complex 2 K F D base aux_sym_10853, Nonempty (Core C) ∧ (∀ x, aux_sym_6426.auxDef_7427 (C.S x) ∅ ∧ norm_aux K (C.S x).aux_sym_6643) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ AuxNs417 K (g / h), ∃ x, (C.S x).aux_sym_6643.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ aux_sym_10853 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → aux_sym_348 2 K F D
  aux_sym_3533 : ∀ x, (S x).aux_sym_6643 ∈ AuxNs417 K t
  aux_sym_1139 : ∀ w ∈ AuxNs417 K t, ∃ x, (S x).aux_sym_6643.IsEquiv w
  fld_2792 : ∀ x, aux_sym_6426.auxDef_7427 (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.aux_sym_8606 (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.AuxNs1035 (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ AuxNs1678 K t s.1 → Le K t s.2 1 → Φ.aux_sym_8606 s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ AuxNs1678 K t k → 0 ≤ r → Le K t g r → aux_sym_9762 K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  aux_sym_8914 : ∀ k g, g ∈ AuxNs1678 K t k → ¬ AuxStruct24 K t g 1 → ∃ (u : Valuation F Γ) (b c : K), aux_sym_9762 K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ AuxNs1678 K t k → (∀ i, f i ∈ AuxNs1678 K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, AuxStruct24 K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      AuxStruct24 K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def aux_sym_2891 : F := a 2 - 1
def auxDef_11174 : F := a 0 - a 1
def aux_sym_9366 (i j : Fin 4) : F := aux_sym_68 D a j i / ι la
def aux_sym_2758 : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure AuxStruct10 : Prop where
  flow : aux_decl_37 D
  aux_sym_5632 : AuxNs699 K F
  aux_sym_3958 : aux_sym_4461.aux_sym_9970 D a
  aux_sym_8767 : aux_sym_4461.auxDef_1794 K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (aux_sym_9366 D a la i j) 1
  speed : AuxStruct24 K (a 1) (aux_sym_9366 D a la 0 2 - a 0 * a 2) 1
def AuxNs218 : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (aux_sym_3129 aux_sym_2778 : F), G.Finite → aux_sym_326 (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (aux_sym_2891 a) μ → Le K (a 1) (auxDef_11174 a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → aux_sym_3129 ∈ AuxNs1678 K (a 1) 3 → aux_sym_2778 ∈ AuxNs1678 K (a 1) 3 →
  Le K (a 1) (ι κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.AuxNs1035 G ∧ ∃ y y', Φ.aux_sym_8606 3 y ∧ Φ.aux_sym_8606 3 y' ∧ ∀ x, (Φ.S x).aux_sym_6643
    ((ι κ * aux_sym_2758 a ^ 2 * aux_sym_9366 D a la 0 2 / 2 - a 1 ^ 7 * aux_sym_3129 - aux_sym_2778) / ι π - a 1 ^ 7 * y x - y' x) < 1
def AuxNs1374 : Prop := AuxStruct10 D a la ∧ Spec K (a 1) ∧ AuxNs218 D a la

variable (K)
def AuxNs5559 (v : K) : Prop :=
  AuxStruct24 K (a 1) (aux_sym_2891 a - ι v * (1 + a 1)) ‖v‖ ∧ AuxStruct24 K (a 1) (auxDef_11174 a - ι v * (1 + a 1)) ‖v‖
def AuxNs4317 : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ AuxNs5559 K a v
def AuxNs385 : Prop := AuxStruct24 K (a 1) (aux_sym_2891 a) 1 ∧ AuxStruct24 K (a 1) (auxDef_11174 a) 1
def AuxNs3832 : Prop := ∃ (u : Valuation F Γ) (c : K), aux_sym_9762 K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ aux_sym_326 (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def aux_decl_607 : Prop := Le K (a 1) (aux_sym_2891 a) (aux_sym_326 (1 / 4)) ∧ Le K (a 1) (auxDef_11174 a) (aux_sym_326 (1 / 4))
def AuxNs5869 : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ aux_sym_2891 a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ AuxStruct24 K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (auxDef_11174 a - aux_sym_2891 a) ‖ρ‖
def aux_sym_5642 (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def aux_sym_7087 (r : ℝ) : Prop := aux_sym_5642 K (a 1) (a 0) (a 1) (a 2) r ∧ aux_sym_5642 K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def AuxNs5183 : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ AuxNs5559 K a v) ∧ (∃ s, AuxStruct24 K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (aux_sym_326 (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (aux_sym_9366 D a la 0 2 - ι k * a 0 * a 2) (aux_sym_326 (3 / 2))

def auxDef_8992 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def aux_sym_10853 {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end aux_sym_5167.AuxNs1900
