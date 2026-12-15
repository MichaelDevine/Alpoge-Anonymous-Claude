module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs156
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2990

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem ideal_prime_mem_lem_6 (p : CoreArithmeticNs226 L) : p.1.prime_eventually_lem.IsPrime := RingHom.ker_isPrime p.1.ι

def polynomial_rings_eq_lem_5766 {P : Nat.Primes} (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    h.ArtinGaloisNs156 P 𝔓 :=
  (ArtinGaloisNs156.schemes_curves_nonempty_of_mvpoly_poly_lem h hP 𝔓 h_step_hyp_63464).some

def artinGaloisDef_276 (p : CoreArithmeticNs226 L) : h.ArtinGaloisNs156 p.1.P p.1.prime_eventually_lem :=
  haveI := ideal_prime_mem_lem_6 p
  h.polynomial_rings_eq_lem_5766 p.2 p.1.prime_eventually_lem (prime_mem_lem_20 p.1.ι)

def artinGaloisDef_1204 (p : CoreArithmeticNs226 L) : TensorLiouvilleNs6 L (𝓞 L) h.W.M p.1.P p.1.prime_eventually_lem :=
  h.IsPrimeZmodLtPred4 p (h.artinGaloisDef_276 p).val_fld_6550 (h.artinGaloisDef_276 p).ε (h.artinGaloisDef_276 p).hε (h.artinGaloisDef_276 p).prop_fld_734 (h.artinGaloisDef_276 p).hε0 (h.artinGaloisDef_276 p).hu
    (h.artinGaloisDef_276 p).hu' (h.artinGaloisDef_276 p).hcard

def artinGaloisDef_402 (p : CoreArithmeticNs226 L) : CoreArithmeticNs2216 (h.artinGaloisDef_1204 p) p.1.ι (h.A.res p.1.P).M :=
  h.polynomialRingsDef_1170 p (h.artinGaloisDef_276 p).val_fld_6550 (h.artinGaloisDef_276 p).ε (h.artinGaloisDef_276 p).hε (h.artinGaloisDef_276 p).prop_fld_734 (h.artinGaloisDef_276 p).hε0 (h.artinGaloisDef_276 p).hu
    (h.artinGaloisDef_276 p).hu' (h.artinGaloisDef_276 p).hcard

end Ext

end AnalyticZeroFree.Field
