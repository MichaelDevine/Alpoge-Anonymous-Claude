module
public import Proofs.Measure.MeasureGaloisNumberField286

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs21
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
  {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}

open Classical in
theorem ring_hom_log_le_lem (p : aux_sym_360 L) :
    1 ≤ aux_sym_11017 p ∧ Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) = Real.log (aux_sym_11017 p) + Real.log (aux_sym_1974 p : ℝ) := by
  have hPp : (aux_sym_1974 p).Prime := p.1.P.2
  have hP1 : 1 < aux_sym_1974 p := hPp.one_lt
  have h_step_5230 : (0 : ℝ) < (aux_sym_1974 p : ℝ) := by exact_mod_cast hPp.pos
  have hle : Ideal.span {((aux_sym_1974 p : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ring_hom_mem_lem_6 p.1.ι
  have hnorm : Ideal.absNorm (Ideal.span {((aux_sym_1974 p : ℕ) : 𝓞 L)}) =
      aux_sym_1974 p ^ Module.finrank ℤ (𝓞 L) := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap]
    simp
  have hdvd : Ideal.absNorm (RingHom.ker p.1.ι) ∣ aux_sym_1974 p ^ Module.finrank ℤ (𝓞 L) :=
    hnorm ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hPp).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact RingHom.ker_ne_top p.1.ι (Ideal.absNorm_eq_one_iff.1 (by simpa using hm))
  have hf : ringHomDef_152 p = m := by
    change Nat.log (aux_sym_1974 p) (Ideal.absNorm (RingHom.ker p.1.ι)) = m
    rw [hm]
    exact Nat.log_pow hP1 m
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = aux_sym_1974 p ^ m := by
    rw [← hm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : aux_sym_11017 p = (aux_sym_1974 p : ℝ) ^ (m - 1) := by
    rw [aux_sym_11017, hf]
  refine ⟨?_, ?_⟩
  · rw [hQ]
    exact one_le_pow₀ (by exact_mod_cast hP1.le)
  · rw [hcard, hQ, ← Real.log_mul (pow_pos h_step_5230 _).ne' h_step_5230.ne', ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
    push_cast
    rfl

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs21
