import Proofs.General.AuxLemmas1470
import Proofs.Matrix.MatrixFinrankPrime
import Proofs.General.Card32
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.Norm.ComplexNorm2
import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.Polynomial.PolyMatrixSubmoduleIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.X
open aux_sym_6671 AuxNs4961 Matrix NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_10647)
open AuxNs2521 (aux_sym_6097 aux_sym_10453 aux_sym_8606 aux_sym_8954)
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_10688 (P : ℕ → ℕ → Prop) : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → ∃ c ≤ F R, P n c
def auxDef_2564 (P : AuxStruct54 → ℕ → Prop) : Prop := ∀ D R, aux_sym_2788 D R → ∃ c ≤ F R, P D c
def auxDef_7314 (P : AuxStruct54 → ℕ → Prop) : Prop := ∀ D R, aux_sym_5021.AuxNs363 R D → ∃ c ≤ F R, P D c

def auxDef_1254 : Prop := ∀ R, aux_sym_6058 R → AuxNs4961.auxDef_150 R
def auxDef_11313 := auxDef_10688 F fun n => aux_sym_2926 fun h : aux_sym_10278.auxDef_11313 => h n
def AuxNs1720 := auxDef_10688 F fun n => aux_sym_2926 fun h : aux_sym_10278.AuxNs1720 => h n
def auxDef_7120 := auxDef_10688 F fun n => aux_sym_2926 fun h : aux_sym_10278.auxDef_7120 => h n
def auxDef_3471 := auxDef_2564 F fun D => aux_sym_2926 fun h : aux_sym_2639.auxDef_3471 => h D

def AuxNs6120 : Prop := ∀ (D : AuxStruct54) R k, aux_sym_2788 D R → (∀ i, D.AuxStruct153 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, aux_sym_1701 (F R) ζ ∧ aux_sym_2926 (fun h : H.AuxNs6120 ∧ ∀ i, D.AuxStruct153 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def auxDef_13685 : Prop := ∀ D n R, aux_sym_5021.AuxNs363 R D → n ≤ R → AuxNs5415.auxDef_12055 S D n (F R)
def auxDef_1912 : Prop := ∀ D n R, aux_sym_5021.AuxNs363 R D → n ≤ R → AuxNs5415.auxDef_12753 S D n (F R)
def auxDef_229 : Prop := M.auxDef_229 F S fun b 𝒢 => ∀ g ∈ 𝒢, C.AuxNs2430 b g
def auxDef_3853 : Prop := ∀ D R, aux_sym_2788 D R → Top.auxDef_13952 D → ∃ c ≤ F R, ∃ n ≤ F R, auxDef_574 S D c n

def auxDef_2239 {D : AuxStruct54} (p E : ℕ) (γ : ℕ → aux_sym_5046 D.n ℤ) (w : ℕ → aux_sym_5527 D.n) (δ : aux_sym_5046 D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, aux_sym_10647 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', aux_sym_7836.auxDef_2239 p E' γ w δ
section
variable (D : AuxStruct54) (r₀ : ℕ) [Fact r₀.Prime]
def auxDef_2196 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) y γ, AuxNs2424.aux_sym_7783 v → aux_sym_10453 D r₀ y → aux_sym_2711 r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → aux_sym_8606 (S.C D) v y → (S.C D).AuxNs1714 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_7836.aux_sym_3308 c p ∧ auxDef_2239 p (p ^ c') γ w δ
def primeDef_32 (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
  aux_sym_4504.AuxStruct27 D U t y → D.AuxNs313 U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, AuxNs2424.aux_sym_7783 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_2711 r₀ (γ r₀) 1 → aux_sym_8954 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_7836.aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ AuxNs5415.Sub c' p E U t y x γ w 𝔱
end
def auxDef_591 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], aux_sym_2788 D R → Top.auxDef_13952 D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, aux_sym_1701 (F R) ζ ∧ auxDef_2196 S D r₀ c c' ζ
def auxDef_12506 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], aux_sym_2788 D R → Top.auxDef_13952 D → Lie.AuxNs46 D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, primeDef_32 S D r₀ c c'
structure AuxStruct101 (D : AuxStruct54) (U₀ : aux_sym_5898 D.n) (R : ℕ) : Prop where
  aux_sym_10991 : Top.AuxNs3660 D U₀
  sz : AuxNs4961.aux_sym_1601 D R
  aux_sym_5355 : (S.C D).r 3 ≤ R ∧ aux_sym_1701 R ((S.C D).ζ 3)
  aux_sym_5212 : ∃ c ≤ R, ∃ n ≤ R, auxDef_574 S D c n
  aux_sym_3262 : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → aux_sym_10453 D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, aux_sym_1701 R ζ ∧ auxDef_2196 S D r₀ c c' ζ) ∧ (aux_sym_10278.AuxNs363 D → ∃ c, ∃ c' ≤ R, primeDef_32 S D r₀ c c')
def auxDef_8892 : Prop := ∀ D U₀ R, aux_sym_5021.AuxNs3660 R D U₀ → AuxStruct101 S D U₀ (F R)

def auxDef_3701 := auxDef_7314 F fun D => aux_sym_2926 fun h : aux_sym_2639.auxDef_3701 ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2
def auxDef_13383 := auxDef_7314 F fun D => aux_sym_2926 fun h : aux_sym_2639.auxDef_13383 S ∧ aux_sym_10278.AuxNs363 D => h.1 D h.2
def auxDef_9023 := auxDef_2564 F (AuxNs619.auxDef_6674 S)
def auxDef_12649 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs619.auxDef_9741 S D (F R)
def auxDef_1514 : Prop := ∀ D R, aux_sym_2788 D R → H.auxDef_11379 (F R) (S.C D)
def auxDef_8703 : Prop := ∀ D R, aux_sym_2788 D R → H.AuxStruct101 S D (F R)
end aux_sym_4729.X
