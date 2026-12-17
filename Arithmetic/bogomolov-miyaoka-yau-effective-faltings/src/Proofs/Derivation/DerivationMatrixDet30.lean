import Proofs.Matrix.MatrixTraceSubmodule9

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

set_option linter.unusedVariables false

def matrixTraceSubmoduleDef_3 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, linearMapDef_128 E → linearMapDef_128 E' → linearMapDef_128 (E + E') ∧ linearMapDef_128 (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    linearMapDef_128 E ∨ linearMapDef_128 E' → linearMapDef_128 (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), linearMapDef_128 E → linearMapDef_128 E' →
    traceLinearMapDef_2 (E + E') = traceLinearMapDef_2 E + traceLinearMapDef_2 E' ∧ traceLinearMapDef_2 (E - E') = traceLinearMapDef_2 E - traceLinearMapDef_2 E' ∧ traceLinearMapDef_2 (a • E) = a * traceLinearMapDef_2 E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), linearMapDef_128 u → traceLinearMapDef_2 (u ∘ₗ v) = traceLinearMapDef_2 (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → linearMapDef_128 E ∧ traceLinearMapDef_2 E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    linearMapDef_128 E ∧ traceLinearMapDef_2 E = ∑ x ∈ s, E (Finsupp.single x 1) x

def linearMapDef_34 : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), linearMapDef_69 p s →
    linearMapDef_128 (p ∘ₗ T - U ∘ₗ p) → linearMapDef_128 (p ∘ₗ T' - U' ∘ₗ p) →
    aux_decl_834 p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ linearMapDef_128 (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    aux_decl_834 p s (T + T') (U + U') = aux_decl_834 p s T U + aux_decl_834 p s T' U' ∧
    ∀ h_step_3945, linearMapDef_128 (U - h_step_3945) → aux_decl_834 p s T h_step_3945 = aux_decl_834 p s T U + traceLinearMapDef_2 (U - h_step_3945)

def finsetSumDef_20 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.aux_sym_7739 (T + T') = Y.aux_sym_7739 T + Y.aux_sym_7739 T') ∧
  ∀ (T : End k A) D N, Y.AuxNs3906 T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.AuxNs3906 T D' N') ∧
    (∀ T', Y.AuxNs3906 T' D N → Y.AuxNs3906 (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (aux_sym_6568 i) (T f') = 0) → Y.aux_sym_5331 (T f) (β, i) = Y.aux_sym_7739 T (Y.aux_sym_5331 f) (β, i)

def auxDef_266 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B) s
  (T T' : End k A) D N, linearMapDef_69 Y.aux_sym_5331 s → Y.AuxNs3906 T D N → Y.AuxNs3906 T' D N →
    Y.aux_sym_358 s (T + T') = Y.aux_sym_358 s T + Y.aux_sym_358 s T' ∧
    Y.aux_sym_358 s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (aux_sym_6568 j) l * Y.m T β l (aux_sym_6568 j) - Y.m T β (aux_sym_6568 j) l * Y.m T' β l (aux_sym_6568 j))

def AuxNs265 : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B) s (n : ℤ)
  (T T' : End k A) α α', linearMapDef_69 Y.aux_sym_5331 s → Y.AuxNs323 n T α → Y.AuxNs323 n T' α' →
    6 * Y.aux_sym_358 s (T * T' - T' * T) = (auxDef_1844 n : k) * aux_sym_7843 α α'

def AuxNs429 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B) (n : ℤ) aux_sym_10849 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.AuxNs1830 n aux_sym_10849 Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.aux_sym_5331 f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.aux_sym_5331 (s v)).support, y.1 ∈ aux_sym_10849 ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ aux_sym_10849, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def AuxNs240 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B) (n : ℤ) aux_sym_10849 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.AuxNs1830 n aux_sym_10849 Γ π D e q → Y.AuxNs323 n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ aux_sym_10849 then 1 else 0) → α β i = 0) →
  matrixTraceFinsetDef (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, linearMapDef_69 Y.aux_sym_5331 s ∧ 2 * Y.aux_sym_358 s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ aux_sym_10849, α β 1

def auxDef_11051 : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : aux_sym_10109 k A B) (n : ℤ) aux_sym_10849 Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.AuxNs1830 n aux_sym_10849 Γ π D e q → Y.AuxNs323 n T α → Y.AuxNs323 n T₀ α₀ → Y.AuxNs323 n T₁ α₁ → Y.AuxNs323 n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ aux_sym_10849 then 1 else 0) → α β i = 0) →
  matrixTraceFinsetDef (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (auxDef_1844 n : k) * (aux_sym_7843 α₀ α₂ + aux_sym_7843 α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ aux_sym_10849, α β 1

def matrixDetDef_28 : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def auxDef_12296 : Prop := matrixTraceSubmoduleDef_3
def auxDef_3644 : Prop := matrixTraceSubmoduleDef_3 → linearMapDef_34
def auxDef_1978 : Prop := finsetSumDef_20
def auxDef_9663 : Prop := matrixTraceSubmoduleDef_3 → linearMapDef_34 → finsetSumDef_20 → auxDef_266
def auxDef_9042 : Prop := finsetSumDef_20 → auxDef_266 → AuxNs265
def auxDef_12027 : Prop := AuxNs429
def auxDef_3126 : Prop := matrixTraceSubmoduleDef_3 → finsetSumDef_20 → AuxNs429 → AuxNs240
def AuxNs1490 : Prop := finsetSumDef_20 → auxDef_266 → AuxNs265 → AuxNs240 → auxDef_11051
def auxDef_10096 : Prop := matrixDetDef_28

end aux_sym_5167.AuxNs6291.AuxNs253
