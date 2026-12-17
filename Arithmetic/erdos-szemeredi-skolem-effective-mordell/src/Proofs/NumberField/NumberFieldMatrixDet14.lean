import Proofs.Scheme.SchemeNumberFieldMvpolyDefs
import Proofs.NumberField.NumberFieldMatrixDet11
import Proofs.Matrix.MatrixComplexComap

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs Height

def AuxNs4488 (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure aux_sym_280 (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  aux_sym_5808 : aux_sym_4990 Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = aux_sym_5846 l
  exponent : ∀ l, map (k • aux_sym_5846 l) = 0
  conjugate : ∀ σ : Γ, ∃ F, aux_sym_8435 Ω 1 F ∧ (∀ l, map l = 0 → aux_sym_79 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (aux_sym_4578 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace aux_sym_280
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : aux_sym_280 g k C Γ)

def AuxNs431 (F : V (Fin g) → ℂ) : Prop := aux_sym_8435 X.Ω 1 F ∧ ∀ l, X.map l = 0 → aux_sym_79 1 (16 • l) F = F

def AuxNs2408 (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def aux_decl_183 (b : aux_sym_6119 (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b) then aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 X.Ω) else 0

structure AuxNs55 (M B : ℕ) (ω : ℂ) : Prop where
  low : AuxNs4488 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure AuxNs5471 (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  aux_sym_4310 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → AuxNs4488 B (F x)

structure AuxNs3886 {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.AuxNs431 (ψ i)
  aux_sym_2455 : ∀ σ i, X.AuxNs2408 σ (ψ i) (ψ i)
  aux_sym_2770 : ∀ b, X.aux_decl_183 b ∈ Submodule.span ℂ (Set.range ψ)

structure AuxNs6188 {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : AuxNs1173 f Λ
  mem_iff : ∀ a, aux_sym_5201 X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (aux_sym_5201 X.Ω a) = c • fun i => ψ i (16 • a)

end aux_sym_280

def aux_decl_888 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def AuxNs4899.AuxNs151 {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k : ℕ} (F : AuxNs4899 A e g)
    (X : aux_sym_280 g k (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ aux_sym_5201 X.Ω a)) ∧
    ∀ σ P, (X.action σ P).aux_decl_92 = CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ)) P.aux_decl_92

variable (β : ℕ → ℕ)

def AuxNs295 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun {_ _ _ g} F =>
  ∃ X : aux_sym_280 g (H n).factorial _ _, F.AuxNs151 X

def complexComputableDef_3 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, numberFieldFinrankRingHomDef_20 (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : aux_sym_280 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.AuxNs151 X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.AuxNs55 M (H n t) ω ∧ ∀ b, X.AuxNs5471 M (H n t) (c • X.aux_decl_183 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x

end AuxNs4304
