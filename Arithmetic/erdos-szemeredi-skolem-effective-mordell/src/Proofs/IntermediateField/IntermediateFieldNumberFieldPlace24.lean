module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField Module aux_sym_4157 Filter MvPolynomial

def aux_decl_646 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def AuxNs1781 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : AuxNs6563 U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def intermediateFieldNumberFieldTendstoDef : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : AuxNs6563 U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.AuxNs296 x

def numberFieldRingHomEventuallyDef : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : AuxNs6563 U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : AuxStruct13 K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def intermediateFieldNumberFieldMvpolyDef_7 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : AuxNs6563 U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.AuxNs296 y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def intermediateFieldRingHomSubfieldDef : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def intermediateFieldDerivationSumDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → AuxNs5957.AuxNs1177 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def intermediateFieldRingHomDef_4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (aux_sym_6518 : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), aux_sym_6518.FG ∧ (⊤ : IntermediateField aux_sym_6518 K₀).FG ∧ IsTranscendenceBasis aux_sym_6518 T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ aux_sym_6518, j x ∈ κ

def intermediateFieldDerivationRingHomDef_3 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (aux_sym_6518 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis aux_sym_6518 T₀ → (∀ x ∈ aux_sym_6518, j x ∈ κ) → AuxNs5957.AuxNs1177 aux_sym_6518 D₀ T₀ →
    AuxNs5957.AuxNs1177 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def placeIdealDef_3 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = aux_sym_5179 (some (e w)) x

open Classical in
def logOptionSumDef : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', aux_sym_5267 j u a b' = ∑ᶠ w, (Real.log (aux_sym_5179 w (j (b w))) -
    w.elim 0 fun q => if ∃ k, aux_sym_5179 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def auxDef_384 : Prop := aux_decl_646 → numberFieldTendstoFilterDef
def auxDef_13830 : Prop := aux_decl_646 → AuxNs1781 → intermediateFieldNumberFieldTendstoDef
def auxDef_13080 : Prop := AuxNs1781 → numberFieldRingHomEventuallyDef
def auxDef_6807 : Prop := AuxNs1781 → intermediateFieldNumberFieldMvpolyDef_7
def auxDef_2962 : Prop := AuxNs5957.intermediateFieldDerivationDef_13 → intermediateFieldDerivationSumDef_2 ∧ intermediateFieldDerivationRingHomDef_3
def auxDef_9065 : Prop := auxDef_12438 → intermediateFieldNumberFieldTendstoDef → intermediateFieldRingHomSubfieldDef → intermediateFieldDerivationSumDef_2 → auxDef_8798
def auxDef_5184 : Prop := placeIdealDef_3 → logOptionSumDef
def auxDef_13280 : Prop :=
  AuxNs1781 → numberFieldRingHomEventuallyDef → intermediateFieldNumberFieldMvpolyDef_7 → intermediateFieldRingHomDef_4 → intermediateFieldDerivationRingHomDef_3 → logOptionSumDef → auxDef_13611

theorem of_sum_lem_7 (dual : auxDef_12438) (ext : AuxNs5957.intermediateFieldDerivationDef_13) (height : aux_decl_646) (value : AuxNs1781)
    (generated : intermediateFieldRingHomSubfieldDef) (constants : intermediateFieldRingHomDef_4) (aux_sym_5528 : placeIdealDef_3) (aux_sym_2645 : auxDef_384)
    (aux_sym_4420 : auxDef_13830) (points : auxDef_13080) (relation : auxDef_6807) (aux_sym_1170 : auxDef_2962)
    (aux_sym_8886 : auxDef_9065) (sum : auxDef_5184) (gate : auxDef_13280) :
    numberFieldTendstoFilterDef ∧ auxDef_8798 ∧ auxDef_13611 :=
  ⟨aux_sym_2645 height, aux_sym_8886 dual (aux_sym_4420 height value) generated (aux_sym_1170 ext).1,
    gate value (points value) (relation value) constants (aux_sym_1170 ext).2 (sum aux_sym_5528)⟩

end aux_sym_5167.V.aux_sym_6479.AuxNs370
