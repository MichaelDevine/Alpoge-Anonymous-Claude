module

public import Proofs.Measure.MeasureGaloisNumberFieldLe261

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_441 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} (hn : 1 ≤ n) (a : 𝓞 L) :
    w.ι P hP a = (((w.aux_sym_3555 P n a).val : ℕ) : aux_sym_7243 P) := by
  have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.zmod_eq_lem_179 hP (j := 1) hn a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.fld_2554 P hP a, ← w.aux_lem_6856 hP, ← h1, ZMod.val_natCast, pow_one]
  exact (CharP.natCast_eq_natCast (aux_sym_7243 P) (P : ℕ)).2 (Nat.mod_modEq _ _)

theorem alg_hom_le_lem_7 {ϖ : 𝓞 L} (aux_sym_10268 : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : AuxNs1686 L) (P : Nat.Primes) (hP : P ∈ w.aux_sym_5458), C ≤ ((P : ℕ) : ℝ) →
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → w.ι P hP (τ • ϖ) ≠ (v : aux_sym_7243 P) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ v ∈ Finset.Icc (1 : ℤ) 3,
      ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ), by positivity, ?_⟩
  intro w P hP hC τ v hv1 h_step_38136 heq
  have h0 : w.ι P hP (τ • ϖ - (v : 𝓞 L)) = 0 := by rw [map_sub, map_intCast, heq, sub_self]
  have hdvd := w.norm_lem_7 hP ((w.aux_iff_lem_32 hP _).1 h0)
  have aux_sym_8036 : Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L)) ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff, sub_eq_zero]
    exact aux_sym_10268 τ v hv1 h_step_38136
  have hle : (P : ℕ) ≤ (Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 aux_sym_8036) (Int.natCast_dvd.1 hdvd)
  have h_step_12338 : ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) ≤ ∑ τ' : L ≃ₐ[ℚ] L,
      ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ) := by
    calc ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ)
        ≤ ∑ v' ∈ Finset.Icc (1 : ℤ) 3, ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ) :=
          Finset.single_le_sum (f := fun v' : ℤ => ((Algebra.norm ℤ (τ • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
            (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨hv1, h_step_38136⟩)
      _ ≤ _ := Finset.single_le_sum
          (f := fun τ' : L ≃ₐ[ℚ] L => ∑ v' ∈ Finset.Icc (1 : ℤ) 3,
            ((Algebra.norm ℤ (τ' • ϖ - (v' : 𝓞 L))).natAbs : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ τ)
  have h_step_39703 : ((P : ℕ) : ℝ) ≤ ((Algebra.norm ℤ (τ • ϖ - (v : 𝓞 L))).natAbs : ℝ) := by exact_mod_cast hle
  linarith

end aux_sym_10207.AuxNs214.AuxNs6437
