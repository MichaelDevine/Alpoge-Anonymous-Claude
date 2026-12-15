import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs
import Proofs.ArtinGalois.ArtinGaloisNs674MvpolyPolyNe
set_option autoImplicit false

open Filter

namespace SmoothHypersurfaces.EffectiveForm

theorem core_arithmetic_eq_lem_20120 : MvpolyPolyCardStruct76 → Sized2 := by
  intro wd ι L _ _ _ y t
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨P, Q, h0, e⟩ := ArtinGaloisNs674.mvpoly_poly_ne_zero_lem_320 y h
    filter_upwards [(wd ι P 0).2.1, (wd ι Q 0).2.1] with b hP hQ
    exact ⟨_, h0, ⟨Q, hQ, rfl⟩, P, hP, e⟩
  obtain ⟨q, h0, h1⟩ := ArtinGaloisNs674.poly_deriv_ne_zero_lem y h
  refine ⟨?_, ?_⟩
  · filter_upwards [(wd ι 0 0).2.1, (eventually_all_finset q.support).2 fun k _ => (wd ι (q.coeff k) 0).2.1,
      eventually_gt_atTop q.natDegree] with b hz hs hb
    refine ⟨_, (ArtinGaloisNs674.mvpoly_poly_exists_of_ideal_prime_lem y q h0 h1 hb).1, fun k => ⟨q.coeff k, ?_, rfl⟩, (ArtinGaloisNs674.mvpoly_poly_exists_of_ideal_prime_lem y q h0 h1 hb).2⟩
    by_cases hk : (k : ℕ) ∈ q.support
    · exact hs k hk
    · rw [Polynomial.notMem_support_iff.1 hk]; exact hz
  · intro _ D hD
    obtain ⟨R, e, f⟩ := ArtinGaloisNs674.opt y t q
    filter_upwards [(wd (Option ι) R 0).2.1] with b hR
    refine ⟨R, hR, e.trans h0, f ▸ h1, fun a => (ArtinGaloisNs674.log_card_sum_le_lem y t (D a) a (hD a) R).trans ?_⟩
    rw [e, h0, map_zero]

end SmoothHypersurfaces.EffectiveForm
