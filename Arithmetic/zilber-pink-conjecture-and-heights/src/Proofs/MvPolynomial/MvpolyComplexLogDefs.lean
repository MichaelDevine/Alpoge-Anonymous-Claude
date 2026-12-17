import Proofs.MvPolynomial.MvpolyPolyDet4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

structure MvpolyComplexOptionStruct (D : AuxStruct54) {r : ℕ} (w : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) (G : aux_sym_3583 D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (aux_decl_190 D + 1) → Fin r → ℂ)
    (q : Fin (aux_decl_190 D) → MvPolynomial (Fin (aux_decl_190 D)) aux_sym_924) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ aux_sym_1830 B d ∧ (Q : ℝ) ≤ B
  lin : aux_sym_929 z A ∧ (∀ j i, A j i ∈ aux_sym_4014) ∧ ∀ j, AuxNs188 D.X B 1 (aux_sym_10768 z A · j) z
  aux_sym_1254 : AuxNs188 D.X B (w * (aux_decl_190 D + 1) + 1) (fun y => d * G y) (aux_sym_10768 z A)
  aux_sym_9805 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  aux_sym_6360 : ∀ y, AuxNs2107 D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ aux_sym_10768 z A y 0 ≠ 0 ∧ (∀ j, aux_sym_3994 (aux_sym_10778 (aux_sym_10768 z A y)) (q j) ≠ 0) ∧
    ∀ i, aux_sym_9152 Q (aux_sym_10778 (aux_sym_10768 z A y)) (z y i / aux_sym_10768 z A y 0) ∧ aux_sym_5128 q (aux_sym_10778 (aux_sym_10768 z A y)) B w (d * (z y i * aux_sym_10768 z A y 0 ^ (w * (aux_decl_190 D + 1)) / G y))
def auxDef_3254 : Prop := auxDef_9058 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, MvpolyComplexOptionStruct D w z (fun y => lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure aux_sym_1065 (D D' : AuxStruct54) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (β' : Fin (aux_decl_190 D') → aux_sym_3583 D'.n ℂ) (π : aux_sym_3583 D'.n ℝ → aux_sym_3583 D.n ℝ) (J : aux_sym_3583 D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  aux_sym_5811 : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.aux_sym_8435 J ∧ ∀ f, D.aux_sym_8435 f → D'.aux_sym_8435 fun x => f (π x)
  wr : ∃ h : aux_decl_190 D' = aux_decl_190 D, ∀ s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ, (∀ j, D.aux_sym_8435 (s · j)) → ∀ y ∈ D'.X,
    aux_decl_357 D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * aux_decl_357 D β s (π y)
  aux_sym_4243 : ∀ M k f, D.AuxStruct153 M k f → D'.AuxStruct153 (M * L) k fun y => J y ^ k * f (π y)
def auxDef_9567 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_step_53604
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  AuxNs79 D M w z Δ → AuxNs79 D' M' w' z' Δ → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B → aux_sym_2064 D' M' w' z' β' h_step_53604 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, aux_sym_1065 D D' β β' π J L → AuxNs1361 D'.X (fun y => z (π y)) z' ν → ∀ i,
    AuxNs188 D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (h_step_53604 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def auxDef_6859 : Prop := complexDef_243 → auxDef_6107 → auxDef_9567 → detComplexLogDef

end aux_sym_6671.aux_sym_7188.H
