import Proofs.Computability.Computable51
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs3
import Proofs.NumberField.NumberFieldFinrankLog15

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial Module aux_sym_4249 aux_sym_5167.D aux_sym_349
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def numberFieldDef_65 {F : Type} [Field F] [NumberField F] (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : ℝ :=
  coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam

def numberFieldMvpolyEvalDef_2 (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → aux_sym_4157.ht t ≤ B * numberFieldDef_65 G α β lam + auxDef_26 B F

def auxDef_6710 (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, numberFieldMvpolyEvalDef_2 a N (B a N)

def numberFieldMvpolyRingHomDef_20 (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AuxNs5932.aux_sym_4014) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → AuxNs5932.auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ B δ * H + auxDef_26 (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure AuxStruct30 : Prop where
  nonneg : 0 ≤ Λ
  form : AuxNs6769 a N G
  size : ∀ i m, aux_sym_2211 ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G))) ≠ 0
structure MvpolyAlgHomCoeffStruct (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends AuxStruct30 a N Λ G where
  data : AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : aux_sym_2211 α ≤ Λ ∧ aux_sym_2211 β ≤ Λ ∧ ∀ m, aux_sym_2211 (lam.coeff m) ≤ Λ
structure AuxNs6790 (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (aux_sym_7793 G m₀ i).totalDegree ≤ aux_sym_1615 a N ∧ (∀ m, aux_sym_2211 ((aux_sym_7793 G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (aux_sym_7793 G m₀ i) = 0
  aux_sym_4420 : aux_sym_2211 m₀ ≤ Λ
  size : ∀ l, aux_sym_2211 (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ aux_sym_4393 (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G))) ≠ 0
end Integral

def numberFieldPlaceMvpolyDef_35 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) (Λ : ℝ), AuxStruct29 a N G α β lam →
    Λ = c a N * (numberFieldDef_65 G α β lam + aux_sym_7889 F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    aux_sym_4157.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (h_step_53604 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      MvpolyAlgHomCoeffStruct a N Λ G' α' β' h_step_53604 ∧
      MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G') (derivative (numberFieldMvpolyAlgHomDef_10 G'))) ≠ 0 ∧
      (numberFieldMvpolyAlgHomDef_10 G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ aux_sym_4157.ht t ≤ aux_sym_4157.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def aux_decl_720 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    AuxStruct30 a N Λ G → MvPolynomial.eval ![1, t] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 G) (derivative (numberFieldMvpolyAlgHomDef_10 G))) ≠ 0 →
    (numberFieldMvpolyAlgHomDef_10 G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, AuxNs6790 a N (c a N * (Λ + aux_sym_7889 F)) G (aux_sym_4157.ht t) m₀ z

def numberFieldMatrixRingHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, aux_sym_2211 (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ aux_sym_2211 E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def numberFieldMvpolyRingHomDef_4 (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (AuxStruct153 (aux_sym_7932 p))[X] → aux_sym_7932 p → aux_sym_7932 p → AuxStruct153 (aux_sym_7932 p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), MvpolyAlgHomCoeffStruct a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ aux_sym_2211 E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ E) → aux_sym_1615 a N < p →
      Q a N p (wittNumberFieldMvpolyDef_8 σ G) (aux_decl_983 (σ α)) (aux_decl_983 (σ β)) (lam.map (aux_decl_983.comp σ))

def auxDef_12668 (c : ℕ → ℕ → ℕ) : Prop := numberFieldMvpolyRingHomDef_4 c fun _ _ _ _ G _ _ _ => Irreducible G
def mvpolyDef_307 (c : ℕ → ℕ → ℕ) : Prop := numberFieldMvpolyRingHomDef_4 c fun a N _ _ G α β lam =>
  ∀ h, h ∣ aux_sym_81 G (derivative G) → h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def auxDef_5118 (c : ℕ → ℕ → ℕ) : Prop := numberFieldMvpolyRingHomDef_4 c fun a N _ _ G α β lam => MvpolyStruct3 a N G α β lam

def numberFieldMvpolyRingHomDef_15 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), AuxStruct30 a N Λ G → AuxNs6790 a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ aux_sym_2211 E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ E) → AuxNs6769 a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ G) (derivative (wittNumberFieldMvpolyDef_8 σ G))) ≠ 0 ∧
        MvPolynomial.eval ![aux_decl_983 (σ (z 0)), aux_decl_983 (σ (z 2))] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ G) (derivative (wittNumberFieldMvpolyDef_8 σ G))) ≠ 0 ∧
        aux_decl_983 (σ (z 0)) ≠ 0 ∧ aux_decl_983 (σ m₀) ≠ 0

def numberFieldMvpolyRingHomDef_17 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AuxNs5932.aux_sym_4014) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → AuxNs5932.auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∃ (M : AuxNs5932.AuxNs400 K δ ((δ + 2) ^ 16 * (H + aux_sym_7889 K))) (Ω : Type) (_ : Field Ω) (_ : Algebra AuxNs5932.aux_sym_4014 Ω)
      (C : AuxNs5932.AuxStruct209 Ω) (y : Ω) (g : ℕ), M.AuxNs4317 i C y ∧ C.expDef_19 ∧ 2 ≤ g ∧ AuxNs5932.AuxNs3968 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, AuxNs5932.aux_sym_42 (RingHom.id K) t₀ y₀ M.g = 0 ∧ aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + aux_sym_4157.ht t₀)

def numberFieldMvpolyRingHomDef_14 : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AuxNs5932.aux_sym_4014) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → AuxNs5932.auxDef_9401 (MvPolynomial.map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K), AuxStruct29 (28 * δ ^ 9) N G' α β lam ∧
      numberFieldDef_65 G' α β lam ≤ (δ + 2) ^ 210 * (H + aux_sym_7889 K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 210 * (H + aux_sym_7889 K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ aux_sym_4157.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + aux_sym_4157.ht t)
end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open aux_sym_5167.D
def aux_sym_3671 (cm aux_sym_8218 cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * aux_sym_1615 a N * (cm a N + 1) * (aux_sym_8218 a N + 1) * (cd a N + cp a N + 1) * (B (aux_sym_1615 a N) + 1)
def aux_sym_10775 (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def auxDef_7327 : Prop := ∀ ci cg, auxDef_12668 ci → mvpolyDef_307 cg → auxDef_5118 fun a N => ci a N + cg a N
def auxDef_8897 : Prop := ∀ cm aux_sym_8218 cd cp B, numberFieldFinrankLogDef_28 → numberFieldPlaceMvpolyDef_35 cm → aux_decl_720 aux_sym_8218 → auxDef_5118 cd →
  numberFieldMvpolyRingHomDef_15 cp → wittPrimeDef_9 → auxDef_14062 B → auxDef_6710 (aux_sym_3671 cm aux_sym_8218 cd cp B)
def auxDef_1398 : Prop := ∀ B, numberFieldLogDef_19 → auxDef_6710 B →
  aux_sym_2011 fun a N _ => 9 * B a N * (B a N).factorial
def auxDef_7487 : Prop := numberFieldMvpolyRingHomDef_17 → AuxNs5932.AuxNs6724 → AuxNs5932.numberFieldRingHomAlgHomDef_20 →
  AuxNs5932.numberFieldMvpolyRingHomDef_3 → AuxNs5932.auxDef_85 → AuxNs5932.AuxNs3519 → numberFieldMvpolyRingHomDef_14
def auxDef_8025 : Prop := ∀ B, numberFieldFinrankLogDef_28 → numberFieldMvpolyRingHomDef_14 → auxDef_6710 B → numberFieldMvpolyRingHomDef_20 (aux_sym_10775 B)
end aux_sym_5167.aux_sym_10058
