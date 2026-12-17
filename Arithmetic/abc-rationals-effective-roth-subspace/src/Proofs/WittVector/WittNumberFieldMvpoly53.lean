import Proofs.Measure.MeasurableMeasureIntegral5
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.NumberField.NumberFieldMvpolyPoly21
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5

noncomputable section
namespace aux_sym_4781.AuxNs6255
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section
variable {R : Type} [CommRing R]

def mvpolyEvalDef_16 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def mvpolyDef_220 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![mvpolyEvalDef_16 G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure MvpolyPolyCoeffStruct2 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeff_fld : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure MvpolyStruct {K : Type} [Field K] (a N : ℕ) (G : (AuxStruct153 K)[X]) (α β : K)
    (lam : AuxStruct153 K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  fld_2949 : AuxNs781 a N G
  fld_1497 : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  fld_2562 : ∀ h : AuxStruct153 K, h ∣ aux_sym_81 G (derivative G) →
    h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def auxDef_2086 (a N : ℕ) : ℕ := 8 * a * N ^ 2

def auxDef_9966 (a N : ℕ) : ℕ := auxDef_2086 a N * (a * N + 2) + 2 * a * (N - 1)

def auxDef_6314 (a N : ℕ) : ℕ := auxDef_9966 a N + 100 * a ^ 2 * N ^ 4 + 5

def auxDef_3609 (a N d : ℕ) : ℕ := 2 * (d + 1) * auxDef_6314 a N

def auxDef_4596 (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev auxDef_7375 : Fin 5 → ℕ := fun _ => 2

def wittRingHomPrimeDef {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def wittMvpolySubmoduleDef_8 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], auxDef_6314 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (aux_sym_7932 p)))[X]) (m0 : WittVector p (aux_sym_7932 p))
    (ζ : Fin 5 → WittVector p (aux_sym_7932 p)) (α β : aux_sym_7932 p) (lam : AuxStruct153 (aux_sym_7932 p)),
    MvpolyPolyCoeffStruct2 a N G →
    MvpolyStruct a N (G.map (MvPolynomial.map wittRingHomPrimeDef)) α β lam →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (G.map (MvPolynomial.map wittRingHomPrimeDef))
      (derivative (G.map (MvPolynomial.map wittRingHomPrimeDef)))) ≠ 0 →
    MvPolynomial.eval ![wittRingHomPrimeDef (ζ 0), wittRingHomPrimeDef (ζ 2)]
      (aux_sym_81 (G.map (MvPolynomial.map wittRingHomPrimeDef))
        (derivative (G.map (MvPolynomial.map wittRingHomPrimeDef)))) ≠ 0 →
    wittRingHomPrimeDef (ζ 0) ≠ 0 → wittRingHomPrimeDef m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (mvpolyDef_220 G m0 q) = 0) →
    ∃ P : AuxStruct4 (aux_sym_7932 p) auxDef_7375, P ∈ submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) 1 (auxDef_6314 a N) ∧
      P ∈ submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) (auxDef_4596 a) (auxDef_9966 a N) ∧
      P ∈ (Submodule.span (aux_sym_7932 p)
            {aux_sym_2528 p auxDef_7375 (aux_sym_7932 p) (MvPolynomial.X 0) ^ (auxDef_9966 a N + 1)} ⊔
          aux_sym_5167.aux_sym_8787 p (aux_sym_7932 p) 2 (auxDef_6314 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p auxDef_7375 (aux_sym_7932 p))
              (mvpolyDef_220 G m0 q))) *
        submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) 1 (auxDef_6314 a N) ∧
      ev (aux_sym_7932 p) auxDef_7375 ζ P ≠ 0

def wittMvpolySubmoduleDef_17 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (aux_sym_7932 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_step_44867 : ℝ), 0 ≤ h_step_44867 →
    2 * d * auxDef_6314 a N ≤ k →
    (∀ i, ∃ P : AuxStruct4 (aux_sym_7932 p) auxDef_7375, P ∈ submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) 1 (auxDef_6314 a N) ∧
      P ∈ submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) (auxDef_4596 a) (auxDef_9966 a N) ∧
      P ∈ (Submodule.span (aux_sym_7932 p)
            {aux_sym_2528 p auxDef_7375 (aux_sym_7932 p) (MvPolynomial.X 0) ^ (auxDef_9966 a N + 1)} ⊔
          aux_sym_5167.aux_sym_8787 p (aux_sym_7932 p) 2 (auxDef_6314 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p auxDef_7375 (aux_sym_7932 p))
              (mvpolyDef_220 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        submoduleDef_45 p auxDef_7375 (aux_sym_7932 p) 1 (auxDef_6314 a N) ∧
      ev (aux_sym_7932 p) auxDef_7375 (fun l => σ i (z l)) P ≠ 0) →
    ∃ AuxStruct77 ∈ aux_sym_5167.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (aux_sym_7932 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : Fin 5 × Fin d => 2) (aux_sym_7932 p) (l, q.2)) (mvpolyDef_220 G m0 q.1))
        (fun q => (fun l => h_step_44867 * auxDef_4596 a l) q.1) (fun _ => d * auxDef_9966 a N * h_step_44867)
        (fun j _ => (∏ i, aux_sym_2528 p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => auxDef_9966 a N + 1) j) 1,
      ev (aux_sym_7932 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) AuxStruct77 ≠ 0

def wittNumberFieldMvpolyDef_4 (aux_sym_10316 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((aux_sym_10316 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam +
          Real.log |(discr F : ℝ)|) < aux_sym_4157.ht t →
    ∃ (J : ℝ) (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_44867 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_44867 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_44867 * auxDef_4596 a l * J ∧
        h_step_44867 * auxDef_4596 a l ≤ 1 / 5) ∧
      (∀ i, (mvpolyDef_220 aux_sym_5294 m0 i).totalDegree ≤ auxDef_3609 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((mvpolyDef_220 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (mvpolyDef_220 aux_sym_5294 m0 i) = 0) ∧
      aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * auxDef_9966 a N * h_step_44867 : ℝ) + 1 / auxDef_3609 a N d ≤
        (auxDef_9966 a N + 1 : ℕ) * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ aux_sym_5167.aux_sym_17 M ≤ auxDef_3609 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ M →
        auxDef_3609 a N d < p →
        ∃ (α' β' : aux_sym_7932 p) (h_step_53604 : AuxStruct153 (aux_sym_7932 p)),
          MvpolyPolyCoeffStruct2 a N (aux_sym_5294.map (MvPolynomial.map σ)) ∧
          MvpolyStruct a N ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef))
            α' β' h_step_53604 ∧
          MvPolynomial.eval ![0, 1]
            (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef))
              (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef))))
                ≠ 0 ∧
          MvPolynomial.eval ![wittRingHomPrimeDef (σ (z 0)), wittRingHomPrimeDef (σ (z 2))]
            (aux_sym_81 ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef))
              (derivative ((aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef))))
                ≠ 0 ∧
          wittRingHomPrimeDef (σ (z 0)) ≠ 0 ∧ wittRingHomPrimeDef (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (mvpolyDef_220 (aux_sym_5294.map (MvPolynomial.map σ)) (σ m0) q) = 0

def numberFieldMvpolyPolyDef_2 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam ∧
        coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam ≤
          cS N m * (1 + auxDef_24 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def numberFieldMvpolyEvalDef_8 (aux_sym_3979 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    auxDef_101 N G →
    ∃ (G' : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 1 N G' α β lam ∧
      coeffSumDef G' + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam ≤
        aux_sym_3979 N * (1 + mvpolyCoeffSumDef G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        aux_sym_4157.ht (P j / P i) ≤ aux_sym_3979 N * (1 + mvpolyCoeffSumDef G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          aux_sym_4157.ht (P j / P i) ≤ aux_sym_3979 N * (1 + mvpolyCoeffSumDef G + aux_sym_4157.ht t)

end aux_sym_4781.AuxNs6255
