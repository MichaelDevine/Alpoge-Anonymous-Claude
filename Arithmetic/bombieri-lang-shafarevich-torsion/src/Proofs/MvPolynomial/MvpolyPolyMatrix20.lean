import Proofs.Measure.MeasureMvpolyRingHom

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.aux_sym_8837
open Filter Set MvPolynomial aux_sym_10601.A Matrix
section aux_sym_4681
variable {ι κ M : Type}
abbrev aux_sym_7815 (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def aux_sym_176 {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : aux_sym_7815 κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def aux_decl_262 [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def aux_sym_272 [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def aux_sym_1701 (p : Ideal (aux_sym_360 ι)) : Prop := (range fun τ => mvpolyIdealRingHomDef_16 τ p).Finite
def aux_sym_9324 (s : κ → aux_sym_360 ι) : Prop := ∀ τ, aux_sym_8248 τ s = s
def aux_sym_1032 (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : AuxNs120, τ ∘ y ∈ S}
def AuxNs262 (A : aux_sym_6599) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : AuxNs120), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def aux_sym_4509 [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * aux_sym_272 b ≤ q ∧ ∀ x ∈ S, q * aux_decl_262 a (m x) = aux_decl_262 b (m x)
end aux_sym_4681

def auxDef_12220 : Prop := ∀ (A : AuxStruct122) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), aux_decl_262 a m ≠ 0 → (∀ T q, aux_sym_4509 univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * aux_decl_262 a m = aux_decl_262 b m → A.h ![1, z] ≤ A.h m + (aux_sym_272 a + aux_sym_272 b)
def auxDef_11167 : Prop := ∀ (A : AuxStruct122) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (aux_sym_176 s y : aux_sym_7815 κ ι e c → ℂ) ≠ 0 ∧
  A.h (aux_sym_176 s y : aux_sym_7815 κ ι e c → ℂ) = e * A.h s + c * A.h (ev (aux_sym_3151 ι) y)

def auxDef_10392 : Prop := (∀ a : ℂ, (∀ τ : AuxNs120, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : AuxNs120 => τ a).Finite ↔ IsAlgebraic ℚ a
def auxDef_10987 : Prop := ∃ A, AuxNs262 A
def aux_sym_672 : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (aux_sym_360 ι), p.IsPrime ∧ aux_sym_1701 p ∧ ∃ᶠ x in gen p, x ∈ aux_sym_1032 {y}
def auxDef_4220 : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : AuxNs120, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def aux_decl_292 {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def mvpolyDef_92 : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * aux_decl_292 w ≤ q ∧
  aux_decl_292 w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def polyComplexDef_4 : Prop := ∀ (A : AuxStruct122) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : AuxNs120, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def idealFrequentlySumDef : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (aux_sym_360 ι)) (s : Fin (r + 1) → Fin 2 → aux_sym_360 ι) A (Λ : ℕ), aux_sym_384 p r → AuxNs262 A → aux_sym_1701 p → (∀ i, aux_sym_9324 (s i) ∧ s i 1 ∉ p) →
  (aux_sym_6058 p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : aux_sym_7815 (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => aux_sym_176 (fun k => ∏ i, ev (s i) y (k i)) y
      aux_sym_4509 (aux_sym_1908 p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ aux_sym_1908 p, aux_decl_262 a (m y) ≠ 0
def auxDef_13308 : Prop := auxDef_8334 fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → aux_sym_360 ι) (u v : ℕ), aux_sym_1701 p → aux_sym_9324 s → Sub (aux_sym_251 p (aux_sym_3151 ι) ^ v) (aux_sym_251 p s ^ u) → ∃ c, ∀ j i, ∃ a b : aux_sym_7815 κ ι (u * j) c → ℤ,
  (∀ y ∈ aux_sym_1908 p, y i ^ (v * j) * aux_decl_262 a (aux_sym_176 (ev s y) y) = aux_decl_262 b (aux_sym_176 (ev s y) y)) ∧ ∃ y ∈ aux_sym_1908 p, aux_decl_262 a (aux_sym_176 (ev s y) y) ≠ 0

end aux_sym_4970.aux_sym_8837
