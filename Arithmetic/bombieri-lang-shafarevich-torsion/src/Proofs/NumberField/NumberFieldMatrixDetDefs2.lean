import Proofs.NumberField.NumberFieldMatrixDet9
import Proofs.Scheme.SchemeNumberFieldMvpolyDefs
import Proofs.NumberField.NumberFieldMatrixTrace

namespace AuxNs4304

open AuxNs2092.K SchemeGaloisNs AlgebraicGeometry Matrix Height Module NumberField

structure AuxNs1145 {K : AuxStruct297} (A : AuxNs4256 K) (σ : K →+* ℂ) (g k N m : ℕ) where
  aux_sym_7565 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, aux_sym_7565)
  exp : (Fin g → ℂ) →+ aux_sym_3628 A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  aux_sym_10633 : AuxNs6103 A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  exp_fld_19 : RingHomComplexDerivStruct parameter exp
  aux_sym_5808 : aux_sym_4990 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ auxDef_170 Ω
  exponent : ∀ v ∈ auxDef_170 Ω, k • exp (linear *ᵥ v) = 0
  aux_sym_4241 : ∀ l, aux_sym_8435 Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ aux_sym_5201 Ω x) = 0 → aux_sym_79 (N ^ 2 : ℕ) x (form l) = form l
  aux_sym_2770 : ∀ b, (fun x => aux_sym_296 N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  aux_sym_9165 : ∀ x, aux_sym_10633.AuxNs2941 (exp (linear *ᵥ aux_sym_5201 Ω x)).aux_decl_92 (form · x)

def numberFieldEventuallyFilterDef {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def AuxNs4178 (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) σ m
  (X : AuxNs1145 A σ g k N m) (P : aux_sym_3628 A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → ringHomDef_20 P → (∀ j, X.aux_sym_10633.AuxNs2941 (j • P).aux_decl_92 (z j)) → numberFieldEventuallyFilterDef z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    AuxNs352 i y (aux_sym_1156 N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def auxDef_5135 (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * aux_sym_5756 g ≤ N ∧ 16 ∣ N

def computableDef_143 : Prop :=
  (AuxNs2565.AuxNs417 → ∀ g k N n, auxDef_5135 g N → ∃ c, AuxNs4178 g k N n c (·.natAbs ≤ n)) ∧
  (AuxNs2565.computableDef_110 → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → auxDef_5135 g N →
    AuxNs4178 g k N n (c n) (·.natAbs ≤ n)) ∧
  (AuxNs2565.AuxNs3104 → ∀ g k N d, auxDef_5135 g N → ∃ c, AuxNs4178 g k N d c fun _ => True)

def numberFieldRingHomAlgHomDef_11 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) g (F : AuxNs4899 A e g) χ E
  k N, AuxNs947 χ → AuxNs1974 F.complex E k → k ≠ 0 → (∀ s, AuxNs3118 (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (AuxNs1145 A (e.comp (algebraMap K aux_sym_4014)) g k N m)

def numberFieldRingHomDef_2 : Prop := ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) σ g k N m (X : AuxNs1145 A σ g k N m)
  (P : aux_sym_3628 A (RingHom.id K)), N ≠ 0 → 16 ∣ N → ringHomDef_20 P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.aux_sym_10633.AuxNs2941 (j • P).aux_decl_92 (z j)) ∧ ∃ η, numberFieldEventuallyFilterDef z η

def numberFieldRingHomDef_16 : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : AuxStruct297) (_ : NumberField K) (A : AuxNs4256 K) (σ : _) (m : ℕ)
  (_ : AuxNs1145 A σ 1 1 N m) (P : aux_sym_3628 A (RingHom.id K)), ringHomDef_20 P

end AuxNs4304
