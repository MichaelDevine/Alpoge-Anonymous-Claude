import Proofs.MvPolynomial.MvpolyLaurentLocalRing
import Proofs.Analytic.ComplexAnalyticEventually2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209 AuxNs2916)
open AuxNs5282 (aux_decl_124 AuxNs923 AuxNs3603 AuxNs146 aux_sym_8060 AuxNs3650 shift aux_sym_6131 aux_decl_738)

def complexDef_658 {g n k d : ℕ} (M : aux_sym_126 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : AuxNs3673 k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.toAuxStruct209 k a → f.1 = shift M.toAuxStruct209 (k + 1) a' → AuxNs3650 φ f u.1) ∧
    ∀ i, u.2 i = (aux_sym_42 (M.val i) (shift M.toAuxStruct209 k a), aux_sym_42 (M.val i) (shift M.toAuxStruct209 (k + 1) a'))

def mvpolyComplexOptionDef_7 : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (AuxStruct7 k)) ℤ, ∀ (d : ℕ) (u : AuxNs1909 k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (AuxStruct7 k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def subalgebraComplexFinsetDef : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → aux_sym_126 ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).AuxNs91 ∧ (M p).aux_sym_7455 = G) → (∀ q, (fun p => (M p).aux_sym_201 q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → AuxNs3673 k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, complexDef_658 (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).aux_sym_8606) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def laurentSubalgebraDef_5 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), AuxNs146 φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (aux_sym_8060 φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def algHomComplexDef_14 : Prop := ∀ (g k : ℕ) (C : AuxStruct209 ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.AuxNs91 →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → AuxNs2916 (k + 1) f.1 →
    ∃ φ : C.ring, AuxNs2916 k φ.1 ∧ k ≤ (aux_sym_8060 φ (x φ)).ncard ∧ InjOn (fun y => y f) (aux_sym_8060 φ (x φ))

def AuxNs2341 : Prop := ∀ (g k : ℕ) (C : AuxStruct209 ℂ g), C.AuxNs91 → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), AuxNs3603 C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (aux_sym_6131 C.ring B ∪ Z)

def mvpolyComplexEvalDef_6 : Prop := ∀ (g n k d : ℕ) (M : aux_sym_126 ℂ g n) (a' : Fin (k + 1) → ℂ), M.AuxNs91 → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : AuxNs3673 k d n),
    MvPolynomial.eval a Q ≠ 0 → complexDef_658 M a a' u → u.AuxNs1889 ∧ (u.AuxNs285 ↔ M.AuxNs2807) ∧ (M.AuxNs2807 → u.aux_sym_8606)

def mvpolyComplexEvalDef_5 : Prop := ∀ (g n k d : ℕ) (M : ℂ → aux_sym_126 ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).AuxNs91 →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → AuxNs3673 k d n), MvPolynomial.eval a Q ≠ 0 →
    aux_decl_738 (fun s => (M s).toAuxStruct209) a (fun s => (u s).1) → complexDef_658 (M 0) a 0 (u 0) → AuxNs3673.complexDef_341 u → (M 0).aux_sym_9380

def auxDef_181 : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : AuxNs3673 k d n), 0 < k → ((u.aux_sym_226 κ).AuxNs285 ↔ u.AuxNs285) ∧
  ((u.aux_sym_226 κ).aux_sym_8606 ↔ u.aux_sym_8606) ∧ ∀ (g : ℕ) (M M' : aux_sym_126 ℂ g n) Φ a a' b b', 2 * g ≤ k → M.AuxNs91 → M'.AuxNs91 →
    M.AuxNs199 M' κ⁻¹ Φ → (M.AuxNs2807 ↔ M'.AuxNs2807) ∧ (Φ (shift M.toAuxStruct209 k a) = (κ : ℂ) ^ k • shift M'.toAuxStruct209 k b →
      Φ (shift M.toAuxStruct209 (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.toAuxStruct209 (k + 1) b' → complexDef_658 M' b b' u →
        complexDef_658 M a a' (u.aux_sym_226 κ))

def AuxNs37 : Prop := ∀ (g n k d : ℕ) (M : ℂ → aux_sym_126 ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).aux_sym_201 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).aux_sym_7455 = (M 0).aux_sym_7455 ∧ (M s).AuxNs91) → ¬ (M 0).aux_sym_9380 →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).AuxNs2807 ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → AuxNs3673 k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).AuxNs1889 ∧ ¬ AuxNs3673.complexDef_341 u ∧ ((u 0).AuxNs285 ↔ (M 0).AuxNs2807) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      complexDef_658 (M s) a 0 (u s) ∧ (u s).aux_sym_8606 ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def complexDef_389 : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → aux_sym_126 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → AuxNs3673 k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → AuxNs6188 M N e M' → ¬ (M' 0).aux_sym_9380 →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).AuxNs91 ∧ complexDef_658 (M s) a a' (y s) ∧ (y s).aux_sym_8606 ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, AuxNs3673.AuxNs6188 y N (-e) u ∧ ((u 0).AuxNs285 ↔ (M' 0).AuxNs2807)

def ringHomComplexDef_58 : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : aux_sym_126 R g n), M.AuxNs91 → M.auxDef_101 → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : AuxNs3673 k d n), ρ h ≠ 0 →
    complexDef_658 (M.map ρ) (fun j => a j) (fun j => a' j) u → u.aux_sym_8606 ∧ Function.Injective fun i => (u.2 i).2

structure AuxStruct306 : Prop where
  fld_1119 : AuxNs5282.AuxNs2638
  aux_sym_4016 : AuxNs5282.laurentSubalgebraComplexDef_3
  fld_1465 : AuxNs5282.polyLaurentSubalgebraDef_2
  aux_sym_7593 : AuxNs5282.AuxNs782
  aux_sym_6295 : AuxNs5282.polyLaurentRingHomDef_2
  aux_sym_6335 : AuxNs5282.AuxNs3069
  aux_sym_930 : AuxNs5282.AuxNs6431
  aux_sym_1088 : AuxNs5282.eventuallyDef_17
  aux_sym_2261 : AuxNs5282.laurentSubalgebraComplexDef_2
  avoid : AuxNs5282.auxDef_8943
  aux_sym_7074 : AuxNs5282.complexDef_370
  aux_sym_554 : AuxNs5282.AuxNs3719
  aux_sym_7213 : AuxNs3968.ringHomDef_49
  points : aux_decl_999

def auxDef_12376 : Prop := AuxStruct306 → mvpolyComplexOptionDef_7 → subalgebraComplexFinsetDef

def auxDef_4077 : Prop := AuxStruct306 → laurentSubalgebraDef_5 → algHomComplexDef_14

def auxDef_12611 : Prop := AuxStruct306 → AuxNs2341

def auxDef_955 : Prop := AuxStruct306 → subalgebraComplexFinsetDef → algHomComplexDef_14 → AuxNs2341 → mvpolyComplexEvalDef_6

def auxDef_11565 : Prop := AuxStruct306 → AuxNs2341 → mvpolyComplexEvalDef_5

def auxDef_13376 : Prop := AuxStruct306 → auxDef_181

def auxDef_9198 : Prop := AuxStruct306 → subalgebraComplexFinsetDef → AuxNs2341 → mvpolyComplexEvalDef_6 → mvpolyComplexEvalDef_5 → AuxNs37

def auxDef_2592 : Prop := AuxStruct306 → subalgebraComplexFinsetDef → auxDef_181 → AuxNs37 → complexDef_389

def auxDef_644 : Prop := AuxStruct306 → mvpolyComplexOptionDef_7 → subalgebraComplexFinsetDef → AuxNs2341 → mvpolyComplexEvalDef_6 → ringHomComplexDef_58

def auxDef_7776 : Prop := AuxNs263 → continuousDef_12 → AuxStruct306 → subalgebraComplexFinsetDef → complexDef_389 → ringHomComplexDef_58 → continuousDef_20 → ringHomComplexContinuousDef

structure AuxNs5867 : Prop where
  fld_2369 : mvpolyComplexOptionDef_7
  aux_sym_5593 : laurentSubalgebraDef_5
  aux_sym_8503 : auxDef_12376
  aux_sym_6186 : auxDef_4077
  aux_sym_4098 : auxDef_12611
  aux_sym_5054 : auxDef_955
  aux_sym_10731 : auxDef_11565
  transport : auxDef_13376
  central : auxDef_9198
  aux_sym_4287 : auxDef_2592
  aux_sym_5240 : auxDef_644
  aux_sym_916 : auxDef_7776

theorem AuxNs5867.top (s : AuxNs5867) (l : AuxNs263) (a : continuousDef_12) (e : AuxStruct306) (t : continuousDef_20) :
    ringHomComplexContinuousDef := by
  have aux_sym_8503 := s.aux_sym_8503 e s.fld_2369
  have aux_sym_6186 := s.aux_sym_6186 e s.aux_sym_5593
  have aux_sym_4098 := s.aux_sym_4098 e
  have aux_sym_5054 := s.aux_sym_5054 e aux_sym_8503 aux_sym_6186 aux_sym_4098
  have aux_sym_10731 := s.aux_sym_10731 e aux_sym_4098
  have transport := s.transport e
  have central := s.central e aux_sym_8503 aux_sym_4098 aux_sym_5054 aux_sym_10731
  have aux_sym_4287 := s.aux_sym_4287 e aux_sym_8503 transport central
  have aux_sym_5240 := s.aux_sym_5240 e s.fld_2369 aux_sym_8503 aux_sym_4098 aux_sym_5054
  have aux_sym_916 := s.aux_sym_916 l a e aux_sym_8503 aux_sym_4287 aux_sym_5240 t
  exact aux_sym_916

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
