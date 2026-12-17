import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.MvPolynomial.MvpolyLinIndepIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951

open aux_sym_2662

noncomputable section

def aux_sym_1629 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k) :=
  {w | ∀ a : aux_sym_1422.aux_sym_4014, (MvPolynomial.X w - MvPolynomial.C a : mvpolyDef_295 n k) ∉ p}

def aux_sym_861 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Ideal (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014) :=
  p.comap (MvPolynomial.rename (R := aux_sym_1422.aux_sym_4014) (Sum.inl : Fin n → Fin n ⊕ Fin k))

def finsetDef_313 {k : ℕ} (a : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun j => (a j).natAbs

def auxDef_12743 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) : ℤ :=
  a j * a' j' - a j' * a' j

def aux_sym_9258 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → ∀ v ∈ aux_sym_1629 p, ∀ F : mvpolyDef_295 n k, F ∉ p →
    ∃ (w : Polynomial aux_sym_1422.aux_sym_4014) (G : Polynomial (Polynomial aux_sym_1422.aux_sym_4014)), w ≠ 0 ∧
      Polynomial.aeval (MvPolynomial.X v : mvpolyDef_295 n k) w -
          F * Polynomial.evalEval (MvPolynomial.X v) F
            (G.map (Polynomial.mapRingHom (algebraMap aux_sym_1422.aux_sym_4014 (mvpolyDef_295 n k)))) ∈ p

def aux_sym_9505 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → ∀ F : mvpolyDef_295 n k, F ∉ p →
    {P | P ∈ AuxNs2107 p ∧ MvPolynomial.aeval P F = 0}.Finite ∧
      ∀ P ∈ AuxNs2107 p, MvPolynomial.aeval P F = 0 → ∀ v, IsAlgebraic ℚ (P v)

def auxDef_4154 : Prop :=
  ∀ (k : ℕ) (θ : Fin k → ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
      ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ)

def complexDef_645 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v → aux_sym_8266.aux_decl_372 (u * v) ≤ aux_sym_8266.aux_decl_372 u + aux_sym_8266.aux_decl_372 v

def complexLogDef_7 : Prop :=
  ∀ u v : ℂ, IsAlgebraic ℚ u → IsAlgebraic ℚ v →
    aux_sym_8266.aux_decl_372 (u + v) - Real.log 2 ≤ aux_sym_8266.aux_decl_372 u + aux_sym_8266.aux_decl_372 v

def complexDef_248 : Prop :=
  ∀ (u : ℂ) (m : ℤ), IsAlgebraic ℚ u → aux_sym_8266.aux_decl_372 (u ^ m) = |(m : ℝ)| * aux_sym_8266.aux_decl_372 u

def polyComplexNormDef_11 : Prop :=
  ∀ u : ℂ, IsAlgebraic ℚ u → ∀ u' : ℂ, Polynomial.aeval u' (minpoly ℚ u) = 0 →
    Real.log ‖u'‖ ≤ ((minpoly ℚ u).natDegree : ℝ) * aux_sym_8266.aux_decl_372 u

def polyComplexLogDef : Prop :=
  ∀ f : Polynomial ℂ, f ≠ 0 → (∀ i : ℕ, IsAlgebraic ℚ (f.coeff i)) →
    ∀ α : ℂ, f.eval α = 0 →
      aux_sym_8266.aux_decl_372 α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), aux_sym_8266.aux_decl_372 (f.coeff i)) +
        Real.log (f.natDegree : ℝ)

def polyComplexLogDef_2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (R : Polynomial ℂ) (B : ℝ), R.natDegree ≤ e →
    (∀ a : ℕ, a ≤ e → IsAlgebraic ℚ (R.eval (a : ℂ)) ∧ aux_sym_8266.aux_decl_372 (R.eval (a : ℂ)) ≤ B) →
      ∀ i : ℕ, IsAlgebraic ℚ (R.coeff i) ∧
        aux_sym_8266.aux_decl_372 (R.coeff i) ≤ C * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2))

def auxDef_6 : Prop := complexDef_645 ∧ complexLogDef_7 ∧ complexDef_248 ∧ polyComplexNormDef_11 ∧ polyComplexLogDef ∧ polyComplexLogDef_2

def AuxNs474 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (m : ℕ) (Φ : Polynomial (Polynomial ℂ)), m ≤ N ^ 4 ∧ Φ.Monic ∧
    Φ.natDegree ≤ m ∧ (∀ i : ℕ, (Φ.coeff i).natDegree ≤ m) ∧
      ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ aux_sym_1422.complexDef_349 N x y

def AuxNs138 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x y : ℂ), aux_sym_1422.complexDef_349 N x y → IsAlgebraic ℚ x →
    aux_sym_8266.aux_decl_372 y ≤ C * (aux_sym_8266.aux_decl_372 x + Real.log (N : ℝ) + 1)

def aux_sym_5587 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → idealComplexDef_10 p →
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ mvpolyIdealAlgHomDef_4 p, ∀ (i i' : Fin n) (N : ℕ), aux_sym_1422.AuxNs297 N (complexDef_34 P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ aux_sym_1629 p ∧
        aux_sym_8266.aux_decl_372 (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40

def aux_sym_9345 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → ∀ v ∈ aux_sym_1629 p,
    ∃ (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), 0 < C ∧ E.Finite ∧
      ∀ P ∈ mvpolyIdealAlgHomDef_4 p, P ∉ E → ∀ w : Fin n ⊕ Fin k, aux_sym_8266.aux_decl_372 (P w) ≤ C * (aux_sym_8266.aux_decl_372 (P v) + 1)

def aux_sym_7683 : Prop :=
  ∀ (G : Polynomial (Polynomial ℂ)) (δ : ℕ),
    (∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) → (∀ i : ℕ, (G.coeff i).natDegree ≤ δ) →
      ∃ C : ℝ, ∀ φ y : ℂ, IsAlgebraic ℚ φ → Polynomial.evalEval φ y G = 0 →
        G.map (Polynomial.evalRingHom φ) ≠ 0 → aux_sym_8266.aux_decl_372 y ≤ (δ : ℝ) * aux_sym_8266.aux_decl_372 φ + C

def auxDef_361 : Prop := auxDef_6 → AuxNs474 → AuxNs138 → aux_sym_5587 ∧ aux_sym_9345 ∧ aux_sym_7683

def AuxNs382 : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α → (∀ m : ℕ, 0 < m → α ^ m ≠ 1) →
    1 / (50 * ((minpoly ℚ α).natDegree : ℝ) ^ 3) ≤ aux_sym_8266.aux_decl_372 α

def AuxNs459 : Prop :=
  ∀ (ζ : ℂ) (m d : ℕ), 0 < m → ζ ^ m = 1 → (minpoly ℚ ζ).natDegree ≤ d →
    orderOf ζ ≤ 2 * d ^ 2

def complexDef_213 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q : ℕ),
    (∀ j : Fin k, P (Sum.inr j) ≠ 0) → (∀ j : Fin k, IsAlgebraic ℚ (P (Sum.inr j))) →
      (∀ j : Fin k, aux_sym_8266.aux_decl_372 (P (Sum.inr j)) ≤ H) → a ≠ 0 → aux_sym_8126 a P = 1 → 1 ≤ Q →
        ∃ b : Fin k → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → b j = 0) ∧
          (∀ j, (a j).natAbs = finsetDef_313 a → b j ≠ 0) ∧
            aux_sym_8266.aux_decl_372 (aux_sym_8126 b P) ≤ (k : ℝ) * H / (Q : ℝ)

def complexDef_427 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, aux_sym_8266.aux_decl_372 (P (Sum.inr j)) ≤ H) → a ≠ 0 → aux_sym_8126 a P = 1 → 1 ≤ Q →
          50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ c : Fin k → ℤ, c ≠ 0 ∧ aux_sym_8126 c P = 1 ∧
              (∀ j, |c j| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ (∀ j, a j = 0 → c j = 0) ∧
                (∀ j, (a j).natAbs = finsetDef_313 a → c j ≠ 0)

def linIndepComplexDef_6 : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ), (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
    LinearIndependent ℤ ![a, a'] → aux_sym_8126 a P = 1 → aux_sym_8126 a' P = 1 →
      ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ auxDef_12743 a a' j j' ≠ 0 ∧
        (∀ l l' : Fin k, |auxDef_12743 a a' l l'| ≤ |auxDef_12743 a a' j j'|) ∧
          c j = auxDef_12743 a a' j j' ∧ c j' = 0 ∧ c' j = 0 ∧ c' j' = auxDef_12743 a a' j j' ∧
            (∀ l, |c l| ≤ |auxDef_12743 a a' j j'|) ∧ (∀ l, |c' l| ≤ |auxDef_12743 a a' j j'|) ∧
              aux_sym_8126 c P = 1 ∧ aux_sym_8126 c' P = 1

def intermediateFieldFinrankLinIndepDef : Prop :=
  ∀ (n k : ℕ) (P : Fin n ⊕ Fin k → ℂ) (a a' : Fin k → ℤ) (H : ℝ) (Q d : ℕ)
    (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F → Module.finrank ℚ F ≤ d →
      (∀ j : Fin k, P (Sum.inr j) ∈ F) → (∀ j : Fin k, P (Sum.inr j) ≠ 0) →
        (∀ j : Fin k, aux_sym_8266.aux_decl_372 (P (Sum.inr j)) ≤ H) → LinearIndependent ℤ ![a, a'] →
          aux_sym_8126 a P = 1 → aux_sym_8126 a' P = 1 → 1 ≤ Q → 50 * (k : ℝ) * H * (d : ℝ) ^ 3 < (Q : ℝ) →
            ∃ (j j' : Fin k) (c c' : Fin k → ℤ), j ≠ j' ∧ c j ≠ 0 ∧ c j' = 0 ∧ c' j = 0 ∧
              c' j' ≠ 0 ∧ (∀ l, |c l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧
                (∀ l, |c' l| ≤ 2 * (d : ℤ) ^ 2 * (Q : ℤ) ^ k) ∧ aux_sym_8126 c P = 1 ∧ aux_sym_8126 c' P = 1

def auxDef_11289 : Prop := AuxNs382 → AuxNs459 → complexDef_213 → linIndepComplexDef_6 → complexDef_427 ∧ intermediateFieldFinrankLinIndepDef

def mvpolyIdealDef_37 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → (∃ i : Fin n, Sum.inl i ∈ aux_sym_1629 p) →
    (aux_sym_861 p).IsPrime ∧ ringKrullDim (MvPolynomial (Fin n) aux_sym_1422.aux_sym_4014 ⧸ aux_sym_861 p) = 1

def idealDef_115 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), idealComplexDef_10 p → aux_sym_1422.mvpolyIdealAlgHomDef_7 (aux_sym_861 p)

def idealDef_62 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), ∀ P ∈ AuxNs2107 p, complexDef_34 P ∈ aux_sym_1422.mvpolyIdealComplexDef_50 (aux_sym_861 p)

def idealComplexDef_12 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → (∃ i : Fin n, Sum.inl i ∈ aux_sym_1629 p) →
    ∀ x : Fin n → ℂ, {P | P ∈ AuxNs2107 p ∧ complexDef_34 P = x}.Finite

def idealDef_42 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), idealComplexDef_10 p → (∀ i : Fin n, Sum.inl i ∉ aux_sym_1629 p) → idealComplexDef_11 p = ∅

def auxDef_12917 : Prop :=
  aux_sym_1422.AuxNs6434 → mvpolyIdealDef_37 → idealDef_115 → idealDef_62 → idealComplexDef_12 → idealDef_42 → aux_sym_2662.aux_sym_10006

def auxDef_9163 : Prop := aux_sym_9258 → mvpolyIdealDef_37

def aux_decl_919 : Prop := auxDef_4154 → complexDef_213

def auxDef_6552 : Prop := AuxNs382 → AuxNs459 → auxDef_4154 → linIndepComplexDef_6 → complexDef_213 ∧ complexDef_427 ∧ intermediateFieldFinrankLinIndepDef

def auxDef_2869 : Prop := aux_sym_1422.AuxNs6434 → aux_sym_9258 → idealDef_115 → idealComplexDef_12 → idealDef_42 → aux_sym_2662.aux_sym_10006

theorem aux_lem_3946 : idealDef_62 := by
  intro n k p P hP
  have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
  show ∀ F ∈ aux_sym_861 p, MvPolynomial.aeval (complexDef_34 P) F = 0
  intro F hF
  have h := hP' _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.aeval_rename] at h
  exact h

example : IsAlgClosed aux_sym_1422.aux_sym_4014 := inferInstance

theorem aux_eq_lem_7679 {k : ℕ} (a a' : Fin k → ℤ) (j j' : Fin k) :
    auxDef_12743 a a' j' j = - auxDef_12743 a a' j j' := by
  unfold auxDef_12743; ring

theorem aux_le_lem_6999 {k : ℕ} (a : Fin k → ℤ) (j : Fin k) : (a j).natAbs ≤ finsetDef_313 a :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)

theorem of_ideal_lem_53 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (hp : mvpolyIdealDef_13 p) : (aux_sym_861 p).IsPrime := by
  have : p.IsPrime := hp.1
  unfold aux_sym_861
  exact Ideal.comap_isPrime _ _

theorem aux_le_lem_5230 (θ : Fin 0 → ℝ) (Q : ℕ) :
    ∃ (u : ℕ) (b : Fin 0 → ℤ), 1 ≤ u ∧ u ≤ Q ^ 0 ∧
      ∀ j : Fin 0, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) :=
  ⟨1, fun j => j.elim0, le_rfl, by rw [pow_zero], fun j => j.elim0⟩

theorem aux_lem_18720 (h : auxDef_12917) (hc : auxDef_9163) : auxDef_2869 :=
  fun h_step_18094 h_step_20556 h_step_44574 hF hC => h h_step_18094 (hc h_step_20556) h_step_44574 aux_lem_3946 hF hC

theorem aux_lem_14797 (h : auxDef_11289) (h3 : aux_decl_919) : auxDef_6552 :=
  fun h1 h2 hD h4 => ⟨h3 hD, (h h1 h2 (h3 hD) h4).1, (h h1 h2 (h3 hD) h4).2⟩

end

end aux_sym_2662.AuxNs5951
