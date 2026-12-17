import Proofs.NumberField.NumberFieldMvpolyPoly21
import Proofs.NumberField.NumberFieldComputableCard2

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable {R : Type} [CommRing R]
def auxDef_1973 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def aux_sym_7793 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![auxDef_1973 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure AuxNs6769 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure MvpolyStruct3 {K : Type} [Field K] (a N : ℕ) (G : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : AuxNs781 a N G
  aux_sym_6910 : lam.IsHomogeneous (a - 1)
  aux_sym_4779 : Irreducible G
  R : ∀ h : AuxStruct153 K, h ∣ aux_sym_81 G (derivative G) → h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def aux_sym_4230 (a N : ℕ) : ℕ := 8 * a * N ^ 2
def aux_decl_457 (a N : ℕ) : ℕ := aux_sym_4230 a N * (a * N + 2) + 2 * a * (N - 1)
def aux_sym_1615 (a N : ℕ) : ℕ := aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5
def aux_sym_825 (a N d : ℕ) : ℕ := 2 * (d + 1) * aux_sym_1615 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev aux_decl_560 : Fin 5 → ℕ := fun _ => 2
def aux_decl_983 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def wittPrimeDef_9 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], aux_sym_1615 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (aux_sym_7932 p)))[X]) (m0 : WittVector p (aux_sym_7932 p)) (ζ : Fin 5 → WittVector p (aux_sym_7932 p))
    (α β : aux_sym_7932 p) (lam : AuxStruct153 (aux_sym_7932 p)), AuxNs6769 a N G →
    MvpolyStruct3 a N (G.map (MvPolynomial.map aux_decl_983)) α β lam →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (G.map (MvPolynomial.map aux_decl_983)) (derivative (G.map (MvPolynomial.map aux_decl_983)))) ≠ 0 →
    MvPolynomial.eval ![aux_decl_983 (ζ 0), aux_decl_983 (ζ 2)]
      (aux_sym_81 (G.map (MvPolynomial.map aux_decl_983)) (derivative (G.map (MvPolynomial.map aux_decl_983)))) ≠ 0 →
    aux_decl_983 (ζ 0) ≠ 0 → aux_decl_983 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (aux_sym_7793 G m0 q) = 0) →
    ∃ P : AuxStruct4 (aux_sym_7932 p) aux_decl_560, P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧ P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) (wt a) (aux_decl_457 a N) ∧
      P ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p aux_decl_560 (aux_sym_7932 p) (MvPolynomial.X 0) ^ (aux_decl_457 a N + 1)} ⊔
          aux_sym_8787 p (aux_sym_7932 p) 2 (aux_sym_1615 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p aux_decl_560 (aux_sym_7932 p)) (aux_sym_7793 G m0 q))) *
        submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧
      ev (aux_sym_7932 p) aux_decl_560 ζ P ≠ 0

def wittMvpolySubmoduleDef_11 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_7932 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_step_44867 : ℝ), 0 ≤ h_step_44867 → 2 * d * aux_sym_1615 a N ≤ k →
    (∀ i, ∃ P : AuxStruct4 (aux_sym_7932 p) aux_decl_560, P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧ P ∈ submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) (wt a) (aux_decl_457 a N) ∧
      P ∈ (Submodule.span (aux_sym_7932 p) {aux_sym_2528 p aux_decl_560 (aux_sym_7932 p) (MvPolynomial.X 0) ^ (aux_decl_457 a N + 1)} ⊔
          aux_sym_8787 p (aux_sym_7932 p) 2 (aux_sym_1615 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p aux_decl_560 (aux_sym_7932 p))
            (aux_sym_7793 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        submoduleDef_45 p aux_decl_560 (aux_sym_7932 p) 1 (aux_sym_1615 a N) ∧
      ev (aux_sym_7932 p) aux_decl_560 (fun l => σ i (z l)) P ≠ 0) →
    ∃ AuxStruct77 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (aux_sym_7932 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : Fin 5 × Fin d => 2) (aux_sym_7932 p) (l, q.2)) (aux_sym_7793 G m0 q.1))
        (fun q => (fun l => h_step_44867 * wt a l) q.1) (fun _ => d * aux_decl_457 a N * h_step_44867)
        (fun j _ => (∏ i, aux_sym_2528 p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => aux_decl_457 a N + 1) j) 1,
      ev (aux_sym_7932 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) AuxStruct77 ≠ 0

def wittNumberFieldMvpolyDef_13 (aux_sym_10316 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((aux_sym_10316 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam + Real.log |(discr F : ℝ)|) < aux_sym_4157.ht t →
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

end aux_sym_5167.D
