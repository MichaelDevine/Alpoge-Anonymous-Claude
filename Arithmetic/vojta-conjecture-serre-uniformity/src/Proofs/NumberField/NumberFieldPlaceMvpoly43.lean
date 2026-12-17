import Proofs.NumberField.NumberFieldPlaceMvpoly21
import Proofs.Galois.GaloisNumberFieldMvpoly4

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

def AuxNs144 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def numberFieldMatrixDetDef_22 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (AuxNs336 x₀ (v b))).det

open Classical in
def numberFieldPlaceIdealDef_7 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def numberFieldPlaceMvpolyDef_32 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (aux_sym_7170 : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), auxDef_100 P w →
    (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
      w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
    P (AuxNs336 x₀ u) ≤ Real.exp (aux_sym_7170 P) * min (P x₀) (P (1 - x₀))

def numberFieldMvpolyMatrixDef_41 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ∧
      ∀ b, V b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) (v b) f

def AuxNs1104 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, AuxNs144 ι W w) ∧ (∀ W w w', AuxNs144 ι W w → AuxNs144 ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def AuxNs1937 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def AuxNs707 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def AuxNs5339 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def numberFieldPlaceFinrankDef_8 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def numberFieldPlaceMvpolyDef_4 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → auxDef_100 P w → order w π = 1 → (∀ t : k, ∃ γ, auxDef_9398 (aux_sym_10132 k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 →
    w (auxDef_7086 (aux_sym_10132 k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)) ≤ 1) →
  P (AuxNs336 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (AuxNs336 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (AuxNs336 x₀ u) * P (algebraMap k F π) < 1)

def numberFieldPlaceAlgHomDef_3 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), auxDef_100 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def AuxNs2907 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), numberFieldPlaceAlgHomDef_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), numberFieldPlaceIdealDef_7 d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def numberFieldPlaceFinrankDef_3 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → numberFieldPlaceAlgHomDef_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), numberFieldPlaceIdealDef_7 d x₀ e P ≤ finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F)

def numberFieldPlaceDef_10 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → numberFieldPlaceAlgHomDef_3 k e →
    (Function.support (numberFieldPlaceIdealDef_7 d x₀ e)).Finite

def AuxNs4350 : Prop := AuxNs1104 → AuxNs1937 → AuxNs707 → numberFieldPlaceMvpolyDef_4 → AuxNs2907 → numberFieldPlaceFinrankDef_3 → numberFieldPlaceDef_10 →
  numberFieldPlaceMvpolyDef_3

def matrixDetProdDef_7 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def numberFieldPlaceMatrixDef_17 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (aux_sym_7170 : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V →
  numberFieldPlaceMvpolyDef_32 k d x₀ aux_sym_7170 → AuxNs144 (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, auxDef_12480 w x ((C * V) a)) →
    W (numberFieldMatrixDetDef_22 x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def numberFieldPlaceMatrixDef_22 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (numberFieldMatrixDetDef_22 x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def numberFieldPlaceMatrixDef_14 : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), AuxNs144 (algebraMap k L) W w → (∀ a, auxDef_12480 w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → matrixDetLogDef x V G

def numberFieldPlaceFinrankDef_28 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (aux_sym_7170 : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, aux_sym_7170 P = 0) → ∑ P ∈ S, aux_sym_7170 P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (aux_sym_7170 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def AuxNs6328 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ aux_sym_471 d

def AuxNs4108 : Prop := numberFieldMatrixDetDef_6 → AuxNs4785 → numberFieldPlaceMvpolyDef_3 → numberFieldPlaceMatrixDef_17 → numberFieldPlaceMatrixDef_22 → numberFieldPlaceMatrixDef_14 →
  numberFieldPlaceFinrankDef_28 → AuxNs6328 → numberFieldMvpolyMatrixDef_50

def auxDef_2090 : Prop := AuxNs5515 → AuxNs1937 → numberFieldPlaceMvpolyDef_4
def auxDef_1278 : Prop := AuxNs2122 → numberFieldPlaceFinrankDef_3
def AuxNs5035 : Prop := AuxNs2122 → numberFieldPlaceDef_10
def AuxNs2511 : Prop := matrixDetProdDef_7 → AuxNs1104 → numberFieldPlaceMatrixDef_17
def AuxNs2148 : Prop := AuxNs5515 → aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276.AuxNs6312 → numberFieldPlaceMatrixDef_22
def AuxNs3408 : Prop := AuxNs4785 → AuxNs5339 → numberFieldPlaceFinrankDef_8 → numberFieldPlaceMatrixDef_14
def AuxNs6269 : Prop := AuxNs4785 → numberFieldPlaceFinrankDef_8 → AuxNs1297 → numberFieldPlaceFinrankDef_28

end aux_sym_5167.AuxNs108
