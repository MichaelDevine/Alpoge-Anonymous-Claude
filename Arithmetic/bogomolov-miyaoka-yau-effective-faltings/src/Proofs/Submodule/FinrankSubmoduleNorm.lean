import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.FinrankSubmoduleNs3

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem of_submodule_nnreal_lem_5 {ν : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V} (h : AuxNs1126 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem aux_lem_28127 {ν : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, aux_sym_2348 ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - aux_sym_2348 ν W ∧ finrankSubmoduleNnrealDef_4 ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = aux_sym_2348 ν U + a * finrank Ω U}
  have aux_sym_8036 : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, aux_sym_2348 ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup aux_sym_8036 (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem of_nnreal_lem_8 (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → aux_sym_10069 Ω ν e = 1 := by
  rintro n e rfl
  simp [aux_sym_10069]

theorem submodule_eq_zero_of_nnreal_lem (hA : ValuationNormNnrealStruct) (hB : AuxNs311 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) :
    aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [of_nnreal_lem_8 _ _ _ (finrank_bot Ω V), aux_sym_1385]
    rfl
  unfold aux_sym_2348
  rw [h]
  exact hM.fld_1035.aux_sym_256

theorem of_submodule_nnreal_lem_7 (hA : ValuationNormNnrealStruct) (hB : AuxNs311 L t) {ν ν' : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : AuxNs1126 ν W) (hν' : AuxNs1126 ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : finrankSubmoduleNnrealDef_4 ν W a) :
    finrankSubmoduleNnrealDef_4 ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : aux_sym_181 (fun b => drop (ν b) (ν' b) W) ≤ aux_sym_181 (fun b => drop (ν b) (ν' b) W') := by
    refine hM.fld_1035.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).nnreal_fld (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v aux_sym_6589 => by rw [one_mul]; exact hle b v aux_sym_6589)
    simpa [aux_sym_1385] using h
  linarith

theorem aux_le_lem_8812 (hA : ValuationNormNnrealStruct) (hB : AuxNs311 L t) {ν : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : AuxNs1126 ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → aux_sym_6081 ν v ≤ a) : aux_sym_2348 ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := of_submodule_nnreal_lem_5 hν
  by_cases hW : W = ⊥
  · subst hW
    rw [submodule_eq_zero_of_nnreal_lem hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → aux_sym_2348 ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, aux_sym_6589, aux_sym_10642, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v aux_sym_6589 aux_sym_10642]
    have h2 : aux_sym_2348 ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end aux_sym_5167.AuxNs6291.Pair.FinrankSubmoduleNs3
