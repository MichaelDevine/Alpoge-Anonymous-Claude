import Proofs.NumberField.NumberFieldMvpolyPoly120

noncomputable section
namespace aux_sym_5167.AuxNs2095
open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

def AuxNs3655 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), auxDef_210 s →
  (auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * numberFieldExpDef_8 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs385 : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (auxDef_210 fun i => c i * x i ^ N) → auxDef_7252 28 N c x

def AuxNs1402 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], AuxNs699 k L →
  aux_sym_2928 k L ≤ 1 → AuxNs4235 k L

def auxDef_3014 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], AuxNs699 k L →
  FiniteDimensional k (aux_decl_512 k L)

def auxDef_484 : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), auxDef_8992 u → auxDef_13978 u

def sumDef_122 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  auxDef_13978 u → auxDef_8992 u

def auxDef_8264 : Prop := AuxNs3403 → sumDef_122

def AuxNs279 : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ auxDef_523 u = 0 ∧ u ∉ aux_sym_187 '' aux_sym_7777 F}.Finite

def AuxNs4548 : Prop := AuxNs3403 → AuxNs164 → AuxNs279

def auxDef_8760 : Prop := AuxNs3655 → auxDef_484 → numberFieldFinrankLogDef_2

def auxDef_3326 : Prop := numberFieldFinrankLogDef_2 → AuxNs279 → numberFieldDef_221

def auxDef_8389 : Prop := numberFieldFinrankLogDef_2 → AuxNs279 → auxDef_10273

def auxDef_12400 : Prop := AuxNs385 → OffLinesInternal

def aux_sym_280 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), AuxNs699 k L ∧ AuxNs284 f t y

def auxDef_717 : Prop := AuxNs3403 → aux_sym_280 → mvpolySumDef_32

def auxDef_1210 (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  AuxNs699 k L → aux_sym_2928 k L ≤ 1 → AuxNs2755 k a → (auxDef_210 fun i => a i ^ N) → auxDef_13978 fun i => a i ^ N

def complexDef_14 : Prop := AuxNs1603.algHomComplexSumDef → auxDef_484 → auxDef_1210 ℂ

def auxDef_883 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], auxDef_1210 k

def auxDef_6279 : Prop := AuxNs1402 → AuxNs1254 → aux_sym_280 → auxDef_1210 ℂ → auxDef_883

def auxDef_1181 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), AuxNs699 k L → P ∈ aux_sym_7777 L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ aux_sym_2928 k L

def auxDef_10930 : Prop := auxDef_3014 → auxDef_1181

def sumDef_72 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  AuxNs699 k L → aux_sym_2928 k L ≤ 1 → AuxNs2755 k a → ∑ i, a i ^ N = 0 → (auxDef_13978 fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def auxDef_7355 : Prop := AuxNs3403 → AuxNs164 → auxDef_1181 → sumDef_72

def AuxNs285 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (auxDef_8992 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ auxDef_7056 δ β γ (a ∘ aux_sym_71 j)

def auxDef_4126 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  AuxNs2755 k a → auxDef_2049 ζ η a → aux_decl_194 k a = {x | auxDef_2049 ζ η x}

def auxDef_13996 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → AuxNs2755 k a → auxDef_7056 δ β γ a →
    aux_decl_194 k a = {x | auxDef_7056 δ β γ x}

def sumDef_213 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), AuxNs699 k L ∧ aux_sym_2928 k L = 1 ∧
    AuxNs2755 k a ∧ auxDef_7056 δ β γ a ∧ ∑ i, a i ^ 8 = 0

def auxDef_11487 : Prop := AuxNs1254 → aux_sym_280 → sumDef_213

def auxDef_6699 : Prop := auxDef_883 → sumDef_72 → sumDef_122 → AuxNs285 → auxDef_4126 → auxDef_13996 → sumDef_213 → auxDef_10016

end aux_sym_5167.AuxNs2095
