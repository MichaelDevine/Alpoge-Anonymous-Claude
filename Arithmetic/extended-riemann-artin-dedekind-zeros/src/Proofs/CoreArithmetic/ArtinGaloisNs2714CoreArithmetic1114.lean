module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem core_arithmetic_prop_lem_1114 {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : IsDiffLtPred φ m f)
    (hg : IsDiffLtPred φ' m' g) : IsDiffLtPred (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := ArtinDedekindLSeries.CoreArithmeticNs70.sum_mem_lem_414 (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have matrix_linear_le_lem_250 : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, matrix_linear_le_lem_250, h, Complex.exp_add, pow_add]
  ring

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
