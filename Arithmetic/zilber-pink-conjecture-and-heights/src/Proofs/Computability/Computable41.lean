module
public import Proofs.Finset.FinsetMod11
public import Proofs.Matrix.MatrixDetComplexEq4
public import Proofs.Finset.FinsetExists
public import Proofs.MvPolynomial.MvpolyPolySubmodule4
public import Proofs.Matrix.MatrixComplex2
public import Proofs.Matrix.MatrixComplex5
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_722 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_lem_446 : Primrec auxDef_13946 :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem computable_lem_836 : Primrec auxDef_8725 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (computable_lem_48.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (computable_lem_48.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (computable_lem_48.comp .id (.const 2))) (computable_lem_48.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (computable_lem_48.comp h2 .id) (.const 1))

private theorem computable_lem_409 : Primrec auxDef_8532 := by
  have hs : Primrec fun g : ℕ => auxDef_13946 g + 1 := Primrec.nat_add.comp computable_lem_446 (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (computable_lem_722.comp hs)) hs) (computable_lem_48.comp (.const 2) hs)

private theorem computable_lem_389 : Primrec₂ auxDef_565 := by
  have aux_sym_8433 : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := computable_lem_48.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) aux_sym_8433)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    computable_lem_48.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) aux_sym_8433))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * auxDef_8532 p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (computable_lem_48.comp .snd (.const 6))) (computable_lem_409.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computable_lem_532 : Computable aux_sym_10477 :=
  (Primrec.nat_mul.comp (.const 2) (computable_lem_389.comp .id computable_lem_836)).to_comp.of_eq fun g =>
    (aux_sym_10477.eq_1 g).symm

theorem aux_lem_12276 {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : aux_sym_10477 g ≤ M) :
    AuxNs805 g (1 / auxDef_8725 g) M := by
  have hD : (0 : ℝ) < auxDef_8725 g := by exact_mod_cast aux_lt_lem_885 g
  have hL : 2 * auxDef_565 g (auxDef_8725 g) ≤ M := (aux_sym_10477.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, aux_lem_12344 (aux_lt_lem_885 g) (by omega),
    aux_lem_12344 (aux_lt_lem_885 g) (by omega)⟩
  refine (aux_lem_14950 g' hM h4).aux_sym_19 (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast aux_lt_lem_885 g'
  · exact_mod_cast aux_le_lem_5313 hg'

theorem aux_le_lem_819 : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → aux_sym_10477 g ≤ M → 4 ∣ M →
    (∃ T : AuxNs4691 g M, T.MvpolyPolyIdealStruct) ∧ cardDef_86 g M ∧ numberFieldMatrixRingHomDef_4 g M ∧
      intermediateFieldLinIndepComplexDef g M := by
  intro g hg M hM hle h4
  have hL := aux_lem_12276 hM h4 hle
  have hF : ∀ g' ≤ g, auxDef_1692 g' M := fun g' hg' => aux_lem_10455 (hL.mono hg')
  obtain ⟨hfin, aux_sym_6778, -, -, aux_sym_8683⟩ := hF g le_rfl
  exact ⟨aux_exists_lem_272 AuxNs109.aux_lem_26187 AuxNs109.aux_lem_14002
    AuxNs109.aux_lem_27283 AuxNs109.aux_lem_17892 hg hL hF, aux_sym_6778, aux_lem_14727 hfin, aux_sym_8683⟩

end aux_sym_5167.aux_sym_6953
