module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldPlaceMvpoly3
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def auxDef_8464 (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

def auxDef_5976 (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

def auxDef_4793 (N : ℕ) : ℕ := 1 + N ^ 3 * auxDef_5976 N

def auxDef_8642 (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + auxDef_4793 N + N * (N ^ 2 + 1))

def auxDef_9239 (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

def auxDef_10877 (N : ℕ) : ℕ := 3 * ((N + 2) * (N + 2))

def auxDef_656 (d : ℕ) : ℕ := 2 * d * (d + 1)

def auxDef_13037 (N : ℕ) : ℕ := ((N * (N - 1) / 2).factorial ^ N) ^ N

def auxDef_12002 (N : ℕ) : ℕ :=
  N * auxDef_656 N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) + auxDef_656 N + 1

def auxDef_6423 (N : ℕ) : ℕ := auxDef_656 N + N + 3

def auxDef_9842 (N : ℕ) : ℕ := N * N + 5 * N

def auxDef_2019 (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

def auxDef_4227 (N : ℕ) : ℕ := 2 * N * (N + 1)

def auxDef_1086 (N : ℕ) : ℕ :=
  3 * (N + 1) + 39 * ((N + 1) * (N + 1) * (N + 1) * (N + 1))

def auxDef_872 (N : ℕ) : ℕ := (N + 1) ^ N

def auxDef_11897 (N : ℕ) : ℕ := 3 * N + N * N

def auxDef_4458 (N : ℕ) : ℕ :=
  N * auxDef_11897 N + N * (4 * auxDef_11897 N)

def auxDef_7533 (N a : ℕ) : ℕ := a * (N + 1) + (auxDef_4458 N + N + 1)

def auxDef_2458 (N a : ℕ) : ℕ := 2 * auxDef_13207 N N N N a * N

def auxDef_5319 (b h : ℕ → ℕ) (N : ℕ) : ℕ :=
  (1 + (4 + 3 * N) * N) * (h N * (2 * (N * N) + 1)) +
    (N * N + (N * (2 * N + 2) + N * N) + N + b N)

def auxDef_5050 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

def auxDef_11427 (N : ℕ) : ℕ := auxDef_5050 N * (1 + N + N * N)

def auxDef_6967 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

def auxDef_8476 (c N : ℕ) : ℕ := N + auxDef_11427 N + auxDef_6967 c N

def auxDef_13508 (c N : ℕ) : ℕ := N + N * auxDef_8476 c N * (3 * N + 6)

def auxDef_6587 (N r : ℕ) : ℕ := 2 * N + r + 1

def auxDef_7653 (N p r : ℕ) : ℕ := p * (N * N + 2 * auxDef_6587 N r)

def auxDef_10550 (N p r : ℕ) : ℕ := (1 + N) * auxDef_7653 N p r + N

def auxDef_1674 (N p r : ℕ) : ℕ :=
  N * (N + 1) ^ (2 * N) + N * (2 * N * auxDef_10550 N p r)

def auxDef_10013 (N p r : ℕ) : ℕ :=
  p * (N * auxDef_1674 N p r + 2 * auxDef_6587 N r)

def auxDef_11951 (N p b r : ℕ) : ℕ :=
  b * (N * (auxDef_10013 N p r + auxDef_1674 N p r) + 2 * auxDef_6587 N r)

def auxDef_14248 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * auxDef_6587 N r) + auxDef_7653 N p r + auxDef_10550 N p r +
    auxDef_10013 N p r + auxDef_11951 N p b r

def auxDef_9677 (FC : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1))

def auxDef_9444 (F : ℕ → ℕ) (N : ℕ) : ℕ := (3 * N + 1) * (F N * (2 * N * N + 1))

def auxDef_2487 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

def auxDef_695 (N c₀ : ℕ) : ℕ :=
  (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

def auxDef_11684 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

def auxDef_13640 (h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 : ℕ → ℕ) (h_step_47971 h_step_53969 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := auxDef_11684 F₁ (auxDef_11684 h_step_34927 N)
  let M₃ := auxDef_11684 F₃ (auxDef_11684 F₂ M₁)
  let M₄ := auxDef_11684 F₄ M₃
  let M₅ := max M₄ (h_step_47971 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_step_47971 M₄ (c₀ M₃) + h_step_9000 M₅ + (2 * h_step_8114 M₅ * (a + a' + 1) + 1) +
    h_step_53969 M₅ (c₀ M₃) * (a + a' + 1)

def auxDef_7832 : Prop := numberFieldFinrankAevalDef auxDef_8464

def auxDef_13825 : Prop :=
  intermediateFieldNumberFieldFinrankDef_8 auxDef_8642

def auxDef_11630 : Prop := numberFieldFinrankRingHomDef_22 auxDef_9239

def auxDef_1407 : Prop := numberFieldFinrankLogDef_6 auxDef_10877

def auxDef_2494 : Prop :=
  intermediateFieldNumberFieldFinrankDef_23 auxDef_13037 auxDef_12002

def auxDef_8376 : Prop :=
  intermediateFieldNumberFieldFinrankDef_6 auxDef_6423

def auxDef_11483 : Prop := numberFieldFinrankRingHomDef_51 auxDef_9842

def auxDef_13392 : Prop := numberFieldRingHomAlgHomDef_10 auxDef_2019

def auxDef_11111 : Prop := intermediateFieldNumberFieldFinrankDef_35 auxDef_4227

def auxDef_1788 : Prop := intermediateFieldNumberFieldFinrankDef_27 auxDef_1086

def auxDef_6236 : Prop := numberFieldMatrixFinrankDef_9 auxDef_872

def auxDef_7546 : Prop :=
  primeCoeffEvalDef_2 auxDef_4458 (fun _ => 0) auxDef_7533

def auxDef_1435 : Prop := primeDef_136 auxDef_2458 (fun _ _ => 0)

def auxDef_12093 : Prop :=
  ∀ FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804 : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_6 FP → numberFieldFinrankRingHomDef_22 aux_sym_10213 →
    numberFieldFinrankRingHomDef_51 aux_sym_9505 → numberFieldRingHomAlgHomDef_10 aux_sym_3875 → intermediateFieldNumberFieldFinrankDef_8 aux_sym_4804 →
    numberFieldFinrankDef_64 (NumberFieldPlaceNs8.bound FP aux_sym_10213 aux_sym_9505 aux_sym_3875 aux_sym_4804)

def auxDef_1161 : Prop :=
  ∀ b h : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_35 b → intermediateFieldNumberFieldFinrankDef_27 h →
    numberFieldFinrankExpDef (auxDef_5319 b h)

def auxDef_425 : Prop :=
  ∀ h : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_27 h → numberFieldFinrankPrimeDef_12 fun N => auxDef_13508 (h N) N

def auxDef_1475 : Prop :=
  ∀ c₀ aux_sym_3875 FP aux_sym_10213 FS aux_sym_4804 : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_23 c₀ aux_sym_3875 → numberFieldFinrankLogDef_6 FP →
    numberFieldFinrankLogDef_101 aux_sym_10213 → numberFieldRingHomAlgHomDef_10 FS → intermediateFieldNumberFieldFinrankDef_8 aux_sym_4804 →
    numberFieldFinrankPrimeDef c₀ fun N => auxDef_14248 N (aux_sym_3875 N) (FP N) (aux_sym_10213 N) (aux_sym_4804 N)

def auxDef_5928 : Prop :=
  ∀ b h : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_35 b → intermediateFieldNumberFieldFinrankDef_27 h →
    numberFieldFinrankPrimeDef_6 fun N _ => auxDef_9677 h N

def auxDef_4945 : Prop :=
  ∀ h : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_27 h → numberFieldFinrankDef_65 (auxDef_9444 h)

def auxDef_5062 : Prop :=
  ∀ h : ℕ → ℕ, intermediateFieldNumberFieldFinrankDef_27 h →
    numberFieldFinrankLogDef_14 fun N => auxDef_2487 (N, h N)

def auxDef_8111 : Prop := numberFieldFinrankPrimeDef_4 auxDef_695

def auxDef_7786 : Prop :=
  ∀ (h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 : ℕ → ℕ) (h_step_47971 h_step_53969 : ℕ → ℕ → ℕ),
    numberFieldFinrankAevalDef h_step_34927 → numberFieldFinrankDef_64 F₁ → numberFieldFinrankExpDef F₂ →
    numberFieldFinrankPrimeDef_12 F₃ → numberFieldFinrankPrimeDef c₀ F₄ → numberFieldFinrankPrimeDef_6 h_step_47971 →
    numberFieldFinrankDef_65 h_step_9000 → primeFinsetDef_2 → numberFieldFinrankLogDef_14 h_step_8114 → numberFieldFinrankPrimeDef_4 h_step_53969 →
    numberFieldFinrankFinsetDef_4 →
    intermediateFieldNumberFieldFinrankDef_57 (fun n => 2 * (n + 1))
      (fun N _ a a' => auxDef_13640 h_step_34927 F₁ F₂ F₃ c₀ F₄ h_step_9000 h_step_8114 h_step_47971 h_step_53969 N a a')

end aux_sym_5167.aux_sym_6953
