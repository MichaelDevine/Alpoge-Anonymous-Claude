module
public import Proofs.MvPolynomial.MvpolyComputableFinset5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly68

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956
def auxDef_286 (h : auxDef_5887) : ℕ → ℕ :=
  aux_sym_7037.aux_sym_1727 fun g => AuxNs890.auxDef_9936 g + finsetSumDef_18 h g
end aux_sym_5167.V.aux_sym_956

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037

structure AuxNs4495 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def auxDef_10 {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → AuxNs4495 y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def auxDef_8338 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → AuxNs4495 (Y ∘ .inl) n), auxDef_10 A
def cardDef_105 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, aux_sym_9536 g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → AuxNs4495 (Y ∘ .inl) n,
      auxDef_10 A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, aux_sym_9536 (G g) Y ((A j).x i)) ∧ (∀ i, aux_sym_388 (G g) ((A j).ρ i)) ∧
        aux_sym_388 (G g) (A j).inv
def auxDef_12125 (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List AuxNs44) (c : List AuxNs5049),
  listDef_16 (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (AuxNs44.aux_decl_332 (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → AuxNs4495 (fun i : Fin a => x i) n, auxDef_10 A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, AuxNs6360 g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, aux_sym_388 g ((A j).ρ i)) ∧
          aux_sym_388 g (A j).inv
def computableListDef_14 (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List AuxNs44), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def numberFieldKaehlerSumDef : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : AuxNs4495 y n), HasTrdeg2 k K n → kaehlerLocalizationSubalgebraDef n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ subalgebraDef_22 (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def BigDivisorialInternal (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriFormInternal k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)
  IndependentRatios2 k n m ω ∧ ∀ i (O : ValuationSubring K), mvpolyAlgHomAevalDef_18 k n O → auxDef_11757 k n m (O : Set K) (ω i)
def auxDef_7548 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVarietyInternal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.auxDef_212),
    let w := aux_sym_2772 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, aux_sym_9536 g t (w o)) →
      (∀ i, AuxNs6360 g w (f i)) → BigDivisorialInternal k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.aux_decl_954 x → x b ≠ 0 →
        (aux_sym_6190 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs1179 : Prop := algHomSubalgebraDef_4 → auxDef_8338
def auxDef_8900 : Prop := mvpolyCoeffMultisetDef → auxDef_8338 → auxDef_5887
def auxDef_10229 : Prop := mvpolyCoeffMultisetDef → ∀ G G', Lift G G' → auxDef_12125 G'
def auxDef_4638 : Prop := ∀ G G', Lift G G' → computableListDef_14 G'
def auxDef_13920 : Prop := V.auxDef_12438 → mvpolyCoeffMultisetDef → ∀ h G G', Lift G G' → (∀ b, finsetSumDef_18 h b ≤ G b) →
  AuxNs32.AuxNs263 G → Field.mvpolyPolyDef_12 G → computableListDef_14 G → auxDef_12125 G → cardDef_105 G'
def auxDef_2822 : Prop := numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → numberFieldKaehlerSumDef →
  subalgebraDef_18 → kaehlerSubalgebraSumDef → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → cardDef_105 G →
    AuxNs890.auxDef_13057 G → auxDef_7548 G'
def auxDef_6935 : Prop := ∀ G, auxDef_7548 G → auxDef_8873

def computableDef_80 (h : auxDef_5887) : Prop :=
  Computable (auxDef_286 h) ∧ cardDef_105 (auxDef_286 h) ∧ auxDef_7548 (auxDef_286 h)

end aux_sym_5167.V.aux_sym_956
