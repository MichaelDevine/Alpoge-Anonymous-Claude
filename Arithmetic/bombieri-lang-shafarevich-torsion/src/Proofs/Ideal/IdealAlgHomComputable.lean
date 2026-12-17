module
public import Proofs.Computability.Computable41

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g M : ℕ}

def idealAlgHomDef_9 (P : AuxNs3551 g M) (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M)
    (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) : Prop :=
  auxDef_13019 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) ∧ (prodDef_72 M σ₀).1 ≠ 0 ∧
    sumDef_171 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
      (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def auxDef_4150 (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ submoduleFinsetDef_6 g M ∧ cardDef_86 g M ∧
  finsetSumDef_150 g M ∧ intermediateFieldLinIndepComplexDef g M ∧ matrixIdealComplexDef g M ∧
    ∀ P : AuxNs3551 g M, ∃ σ₀ n₂, idealAlgHomDef_9 P σ₀ n₂

def auxDef_4180 (g : ℕ) : ℕ := 4 * (aux_sym_10477 g + 1)

theorem computable_lem_551 : Computable auxDef_4180 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computable_lem_532 (Computable.const 1))).of_eq fun g =>
      (auxDef_4180.eq_1 g).symm

theorem aux_lem_20016 {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : aux_sym_10477 g ≤ M) :
    auxDef_4150 g M := by
  have hL := aux_lem_12276 hM h4 hle
  have hF : ∀ g' ≤ g, auxDef_1692 g' M := fun g' hg' => aux_lem_10455 (hL.mono hg')
  obtain ⟨hfin, aux_sym_6778, hgr, -, aux_sym_8683⟩ := hF g le_rfl
  have h_step_3470 := aux_lem_16847 hL hF
  refine ⟨hg, hM, h4, hfin, aux_sym_6778, hgr, aux_sym_8683, h_step_3470, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.alg_hom_ne_zero_lem_31 AuxNs109.aux_lem_14002 h_step_3470
    (AuxNs3551.ideal_alg_hom_le_lem_2 AuxNs109.aux_lem_27283 hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem aux_le_lem_3910 :
    ∀ g, 2 ≤ g → 0 < auxDef_4180 g ∧ ∀ M, 0 < M → auxDef_4180 g ∣ M → auxDef_4150 g M := by
  intro g hg
  refine ⟨by unfold auxDef_4180; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : aux_sym_10477 g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold auxDef_4180 at this
    omega
  exact aux_lem_20016 hg hM h4 hle

end aux_sym_5167.aux_sym_6953
