import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation26
import Proofs.NumberField.NumberFieldPlacePoly22
import Proofs.MvPolynomial.MvpolyPolyMatrix48

noncomputable section

open NumberField Height Module Polynomial aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_279

def AuxNs239 (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def auxDef_1369 (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → AuxNs239 P G → AuxNs239 Q G'

def aux_sym_8728 (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def numberFieldPlacePolyDef_6 (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    polyProdDef_14 f α → w (q : K) ≤ aux_decl_97 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * aux_sym_6549 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def auxDef_11104 : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ aux_sym_8728 d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ aux_sym_8728 d * size f) ∧
    (∀ α : Fin d → ℂ, polyProdDef_14 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ aux_sym_8728 d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ aux_sym_8728 d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def complexNormFinsetDef_6 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ aux_sym_8728 d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def mvpolyPolyCoeffDef_18 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ aux_sym_8728 d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def auxDef_3772 : Prop := auxDef_1369 numberFieldFinrankLogDef_86 numberFieldPolyFinrankDef_30
def auxDef_8114 : Prop := auxDef_1369 numberFieldFinrankLogDef_86 fun d _ => finsetProdDef_35 d
def auxDef_6586 : Prop := auxDef_1369 numberFieldPolyFinrankDef_30 fun d _ => numberFieldPlacePolyDef_6 d
def auxDef_1425 : Prop := auxDef_1369 (fun d _ => numberFieldPlacePolyDef_6 d) fun d _ => polyComplexNormDef_17 d
def auxDef_13137 : Prop := auxDef_1369 (fun d _ => polyComplexNormDef_17 d) fun d _ => polyComplexNormDef_15 d
def auxDef_1297 : Prop := auxDef_11104 → auxDef_1369 (fun d _ => polyComplexNormDef_17 d) fun d _ ε B => polyComplexNormDef_5 d ε B⁻¹
def auxDef_7829 : Prop := auxDef_11104 → complexNormFinsetDef_6 →
  auxDef_1369 (fun d _ => polyComplexNormDef_17 d) fun d _ ε B => 3 ≤ d → mvpolyPolyEvalDef_4 d ε B
def auxDef_6883 : Prop := auxDef_11104 → mvpolyPolyCoeffDef_18 →
  auxDef_1369 (fun d _ ε B => 3 ≤ d → mvpolyPolyEvalDef_4 d ε B) fun d _ ε B => 3 ≤ d → coeffDef_28 d ε B
def auxDef_14253 : Prop := AuxNs6255.numberFieldDef_198 → AuxNs6255.numberFieldPolyFinrankDef_13 →
  auxDef_1369 numberFieldPolyFinrankDef_30 fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → numberFieldPolyFinrankDef_32 d m r ε B
def auxDef_11489 : Prop :=
  auxDef_1369 (fun d _ ε B => 3 ≤ d → coeffDef_28 d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → mvpolyCoeffEvalDef_5 d m ε B

end aux_sym_5167.aux_sym_7962.AuxNs2938
