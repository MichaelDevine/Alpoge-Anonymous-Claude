module
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace PolynomialRingsNs116

variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PolynomialRingsNs116 k r) {h_step_hyp_20042 : Type}
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

def artin_galois_eq_lem_56 (ω : ArtinGaloisHelpersNs4 ρ) (I₀ I : Fin Z.n → Fin ω.g) : Z.K :=
  Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I / Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I₀

end PolynomialRingsNs116

def PolynomialRingsNs314 {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F)
    (f : MvPowerSeries T F) : Prop :=
  ∃ G H : MvPolynomial ι F, eval x H ≠ 0 ∧ f * aeval w H = aeval w G

section Series

variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}
  (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) {ι T F : Type} [Field F] [Algebra k F]
  (w : ι → MvPowerSeries T F) (wittSubspaceDef_1026 : Fin (r + 1) → ι)

def derivSumDef_6 (a : Fin ω.g) (t : T) : MvPowerSeries T F :=
  ∑ l, aeval (fun l => w (wittSubspaceDef_1026 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (wittSubspaceDef_1026 l))

def matrixDetDef_6 {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  (Matrix.of fun i j => derivSumDef_6 ω o w wittSubspaceDef_1026 (I i) (ν j)).det

def polynomialRingsDef_152 {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g) : MvPowerSeries T F :=
  matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I * (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀)⁻¹

end Series

end Corollaries.GeneratedCotangent
