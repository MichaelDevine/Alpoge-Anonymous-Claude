import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def auxDef_1205 : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def aux_sym_5438 (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure AuxNs38 (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (aux_sym_326 b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (aux_sym_326 b (u a) (i, j) - aux_sym_326 b (u a) (i, l))) < 1

def AuxNs296 (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (aux_sym_326 b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F aux_sym_7787] {s r : ℕ} (b : Fin s → aux_sym_7787)

structure AuxNs395 : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  aux_sym_940 : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i, ∃ j, γ (b i) = b j

structure AuxNs6129 (u : Fin r → Fin s → aux_sym_7787) (η : ℝ) : Prop where
  aux_sym_2144 : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : aux_sym_7787 →+* ℂ, AuxNs296 (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → AuxNs38 v b u p

end

def AuxStruct11 : Prop := ∀ d s : ℕ, ∃ D : ℕ, numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E aux_sym_7787), finrank ℚ E ≤ D ∧ AuxStruct101 F ≤ AuxStruct101 E ∧
    (∀ i, AuxStruct101 E (b i)) ∧ ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def auxDef_12652 : Prop := AuxNs1230 → AuxStruct11

def AuxNs5088 : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → aux_sym_7787, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ aux_sym_5438 b q' ≠ 0
def auxDef_1219 : Prop := AuxNs5088

def AuxNs985 : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def auxDef_5008 : Prop := AuxNs985

def AuxNs3860 : Prop := ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (s r : ℕ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787),
  (∀ η, 0 ≤ η → AuxNs296 v b u η → aux_sym_308 v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (aux_sym_326 b (u a) π) ≤ Real.exp η) → aux_sym_308 v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → AuxNs38 v b u p →
    aux_sym_308 v b u r ≤ aux_sym_308 v b u 1 ∧ ∀ a π, v (p * aux_sym_326 b (u a) π) ≤ 1)
def AuxNs3278 : Prop := AuxNs3860

def placeDef_25 : Prop := numberFieldDef_25 fun F _ _ _ => ∀ (P : AuxNs72 F) (s r : ℕ) (b : Fin s → aux_sym_7787)
  (u : Fin r → Fin s → aux_sym_7787) (η : ℝ) (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F), AuxNs395 F b → AuxNs6129 F b u η →
    AuxNs4698 v l → auxDef_1205 v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def auxDef_4864 : Prop := AuxNs1230 → placeDef_25

def placeFinrankFinsetDef_2 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787,
  AuxNs395 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, aux_sym_225 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, AuxNs4698 v l → auxDef_1205 v b
def AuxNs5412 : Prop := AuxNs1230 → AuxStruct11 → placeFinrankFinsetDef_2

def finrankDef_76 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → aux_sym_7787) (r : ℕ) (u : Fin r → Fin s → aux_sym_7787) (η : ℝ), 0 ≤ η → AuxNs395 F b → AuxNs6129 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + aux_decl_142 F + 1)
def auxDef_12137 : Prop := AuxNs1230 → placeDef_25 → placeFinrankFinsetDef_2 → finrankDef_76

structure AuxStruct317 : Prop where
  split : AuxStruct11
  aux_sym_597 : AuxNs5088
  coords : AuxNs985
  pole : AuxNs3860
  unit : placeDef_25
  aux_sym_8494 : placeFinrankFinsetDef_2
  height : finrankDef_76

end aux_sym_5167.AuxNs6225.AuxNs9
