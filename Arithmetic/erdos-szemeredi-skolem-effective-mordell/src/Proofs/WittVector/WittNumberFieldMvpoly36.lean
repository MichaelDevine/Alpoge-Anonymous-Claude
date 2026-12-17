import Proofs.NumberField.NumberFieldMvpolyPoly50
import Proofs.NumberField.NumberFieldMvpolyPoly56
import Proofs.MvPolynomial.MvpolyZmodPrime
import Proofs.MvPolynomial.MvpolyPrimeFinset2
import Proofs.MvPolynomial.MvpolyAlgHomPrime2
import Proofs.General.ExpLog
import Proofs.General.ExpLogSqrt
import Proofs.MvPolynomial.MvpolyLogNnreal
import Proofs.WittVector.WittNumberFieldMvpoly12
import Proofs.NumberField.NumberFieldMvpolyPolyLe19
import Proofs.NumberField.NumberFieldMvpolyPoly10
import Proofs.NumberField.NumberFieldPlaceMvpolyLe21
import Proofs.NumberField.NumberFieldMvpolyPoly45
import Proofs.WittVector.WittNumberFieldDerivation
import Proofs.NumberField.NumberFieldMvpolyPoly12
import Proofs.WittVector.WittNumberFieldMvpoly5
import Proofs.WittVector.WittNumberFieldMvpoly6

namespace aux_sym_5167.AuxNs403
open D E

def auxDef_4559 (r n M : ℕ) : ℕ := aux_sym_10514.auxDef_10321 n (r * M)
def auxDef_13468 (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def auxDef_5 (b n k : ℕ) : ℕ := 2 * k * aux_sym_5792.aux_decl_712 b n (20 * k ^ 4)
def auxDef_5953 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def aux_sym_5678 (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def auxDef_4771 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def auxDef_2903 : ℕ → ℕ → ℕ → ℕ :=
  auxDef_4765 (auxDef_7748 (auxDef_14258 auxDef_4771) auxDef_4872)
    (auxDef_9253 (auxDef_10309 auxDef_4771) auxDef_6623) (auxDef_10293 auxDef_4771)
def auxDef_3316 (a N d : ℕ) : ℕ := aux_sym_10515 (aux_sym_825 a N d)
def auxDef_564 (a N d : ℕ) : ℕ := aux_sym_5678 (24 * d + 28) (AuxNs5223.aux_sym_1369 (auxDef_3316 a N d))
def auxDef_14172 (a N d : ℕ) : ℕ := auxDef_5 (24 * d + 28) 2 (auxDef_564 a N d)
def auxDef_5098 (a N d : ℕ) : ℕ := (auxDef_5953 (auxDef_14172 a N d) + 1) * auxDef_564 a N d
def AuxNs336 (a N d : ℕ) : ℕ := auxDef_2903 a N d * ((auxDef_5098 a N d + 1 + 1) * auxDef_3316 a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (AuxStruct286.aux_sym_10695 2 (auxDef_14172 a N d)) (auxDef_5098 a N d))
  ((10 ^ 4 * auxDef_3316 a N d ^ 8 * (auxDef_5098 a N d + 1)) ^ 2)

end aux_sym_5167.AuxNs403

noncomputable section
namespace aux_sym_5167.AuxNs403
open E aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

section Calculus
open MvPolynomial aux_sym_10514

def auxDef_9689 : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], auxDef_4559 r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : AuxStruct4 K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ auxDef_4559 r n M) → Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0

def auxDef_13985 : Prop := auxDef_9689 → aux_sym_9444.auxDef_2544 auxDef_4559

def cardDef_57 : Prop := ∀ (T : AuxNs4834) (b : ℕ), T.AuxNs406 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  primeDef_102 T (AuxStruct286.aux_sym_10695 T.n (auxDef_5 b T.n T.k)) (auxDef_5953 (auxDef_5 b T.n T.k))

structure AuxNs1035 (r b n s k R : ℕ) : Prop where
  aux_sym_7269 : 100 * k ^ 3 + 24 ≤ R
  count : aux_sym_8628 k s s / R < (auxDef_12410 k s / 2) ^ b
  theta : 3 ≤ auxDef_12410 k s * R
  aux_sym_7090 : auxDef_4559 r n (aux_sym_3479 k s) < R
  log : (k + 1 : ℝ) * Real.log ((aux_sym_9892 r n k s + 2) * (k + 1)) + 2 ≤ aux_sym_2158 k / k * R
  aux_sym_4681 : (k + 2) ^ s * ((1 + (auxDef_4559 r n (aux_sym_3479 k s) + 1) ^ r) + 4) ≤ R

def cardDef_109 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    auxDef_13468 (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → AuxNs1035 (Fintype.card ι) b n s k R →
    (∀ T : AuxNs4834, T.AuxNs406 → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → primeDef_102 T J₀ Q) →
    mvpolyPrimeLogDef_3 ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def auxDef_9777 : Prop := aux_sym_9444.auxDef_2544 auxDef_4559 → cardDef_109

def auxDef_3292 : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → AuxNs1035 r b 2 1 k (aux_sym_5678 b k)

def cardDef_75 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    mvpolyPrimeLogDef_3 (AuxNs5223.auxDef_1121 ι φ s) (AuxNs5223.auxDef_12142 κ φ s) φ n s (AuxNs5223.aux_sym_1369 k) J₀ Q →
    AuxStruct12 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def auxDef_6501 : Prop := ∀ a N d : ℕ,
  wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 (D.aux_sym_825 a N d) (shift a N d) ((auxDef_5098 a N d + 1 + 1) * auxDef_3316 a N d)

def auxDef_8311 : Prop := cardDef_57 → cardDef_109 → auxDef_3292 → cardDef_75 → cardDef_132 aux_sym_10515 → auxDef_6501
end Calculus

section Field
open NumberField Polynomial D
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def wittNumberFieldMvpolyDef_11 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam < aux_sym_4157.ht t → (J₀ : ℝ) ≤ aux_sym_4157.ht t →
    ∃ (J : ℝ) (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_44867 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_44867 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_44867 * wt a l * J ∧ h_step_44867 * wt a l ≤ 1 / 5) ∧
      (∀ i, (aux_sym_7793 aux_sym_5294 m0 i).totalDegree ≤ aux_sym_825 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((aux_sym_7793 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (aux_sym_7793 aux_sym_5294 m0 i) = 0) ∧
      aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * aux_decl_457 a N * h_step_44867 : ℝ) + 1 / aux_sym_825 a N d ≤ (aux_decl_457 a N + 1 : ℕ) * (aux_sym_17 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ aux_sym_17 M ≤ aux_sym_825 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ M → aux_sym_825 a N d < p →
        ∃ (α' β' : aux_sym_7932 p) (h_step_53604 : AuxStruct153 (aux_sym_7932 p)), AuxNs6769 a N (aux_sym_5294.map (MvPolynomial.map σ)) ∧
          MvpolyStruct3 a N ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983)) α' β' h_step_53604 ∧
          MvPolynomial.eval ![0, 1] (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983))
            (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983)))) ≠ 0 ∧
          MvPolynomial.eval ![aux_decl_983 (σ (z 0)), aux_decl_983 (σ (z 2))]
            (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983))
              (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983)))) ≠ 0 ∧
          aux_decl_983 (σ (z 0)) ≠ 0 ∧ aux_decl_983 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (aux_sym_7793 (aux_sym_5294.map (MvPolynomial.map σ)) (σ m0) q) = 0

def auxDef_3134 : Prop := numberFieldMvpolyPolyDef_12 auxDef_4771 → numberFieldPlaceMvpolyDef_20 auxDef_4872 → wittNumberFieldMvpolyDef_11 auxDef_2903

def auxDef_7793 : Prop := wittNumberFieldMvpolyDef_11 auxDef_2903 → wittPrimeDef_9 → wittMvpolySubmoduleDef_11 → auxDef_6501 →
  ∀ a N d, numberFieldMvpolyFinrankDef_48 a N d (AuxNs336 a N d) (shift a N d)
end Field

section AuxNs4519
def auxDef_11104 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → auxDef_3316 a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ AuxNs5223.aux_sym_1369 (auxDef_3316 a N d) ∧ 2 * AuxNs5223.aux_sym_1369 (auxDef_3316 a N d) + 2 ≤ (15 * a * N * d) ^ 288
def auxDef_1110 : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → auxDef_5 b 2 R ≤ R ^ (602 * b ^ 2)
def auxDef_6270 : Prop := 200 * aux_sym_5477 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def auxDef_8455 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → auxDef_2903 a N d ≤ (15 * a * N * d) ^ 40
def auxDef_6534 : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  AuxNs336 a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def auxDef_6321 : Prop := auxDef_11104 → auxDef_1110 → auxDef_6270 → auxDef_8455 → auxDef_6534
end AuxNs4519

def auxDef_6031 : Prop :=
  (∀ a N d, numberFieldMvpolyFinrankDef_48 a N d (AuxNs336 a N d) (shift a N d)) → auxDef_6534 → auxDef_8284
def auxDef_6730 : Prop := D.numberFieldMvpolyPolyDef_14 (fun _ m => m + 2) → auxDef_8284 → numberFieldPolyFinrankDef_6
def auxDef_6481 : Prop := D.numberFieldMvpolyEvalDef_5 (fun N => 100 * (N + 1) ^ 6) → auxDef_8284 → numberFieldMvpolyFinrankDef_42

end aux_sym_5167.AuxNs403
