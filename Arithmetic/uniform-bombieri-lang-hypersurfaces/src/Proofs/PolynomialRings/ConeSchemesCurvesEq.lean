import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.ArtinGalois.ConeConvexMeasureNs108

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace PolynomialRingsNs420

variable (Q : System)

theorem schemes_curves_eq_of_mvpoly_poly_lem {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem polynomial_rings_eq_lem_270 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.tensorLiouvilleDef_6 μ y = Q.tensorLiouvilleDef_6 (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.tensorLiouvilleDef_6, map_mul, map_zpow₀]

theorem polynomial_rings_eq_lem_3832 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.tensorLiouvilleDef_6 μ (Q.tensorLiouvilleDef_6 μ⁻¹ y) = y := by
  funext p
  simp only [System.tensorLiouvilleDef_6]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem polynomial_rings_eq_lem_4940 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.tensorLiouvilleDef_6 μ⁻¹ (Q.tensorLiouvilleDef_6 μ y) = y := by
  funext p
  simp only [System.tensorLiouvilleDef_6]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem polynomial_rings_prop_lem_524 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.IsWittSubspacePropPred52 x) : Q.IsWittSubspacePropPred52 (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [schemes_curves_eq_of_mvpoly_poly_lem, h1 i, map_zero], l, ?_⟩
  rw [schemes_curves_eq_of_mvpoly_poly_lem]
  exact (map_ne_zero ρ).mpr h2

theorem polynomial_rings_mem_lem_174 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.forms y) :
    (z.1, ρ ∘ z.2) ∈ Q.forms (ρ ∘ y) := by
  rw [System.forms, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.IsSubmoduleMatrixMatrixIffPred z.1 i) = 0
  rw [e, schemes_curves_eq_of_mvpoly_poly_lem, hb i, map_zero]

theorem polynomial_rings_eq_lem_952 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.CoreArithmeticNs134) (hx : Q.IsWittSubspacePropPred52 x) (hμ : μ ≠ 0)
    (hs : Q.CombinatoricsGraphNs2 x) :
    Q.forms (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) = (fun z => (z.1, Q.tensorLiouvilleDef_6 μ (ρ ∘ z.2))) '' Q.forms x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_step_hyp_63056 : Q.IsWittSubspacePropPred52 (ρ ∘ x) := polynomial_rings_prop_lem_524 Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) h_step_hyp_63056).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [polynomial_rings_eq_lem_4940 Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.tensorLiouvilleDef_6 μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, polynomial_rings_eq_lem_3832 Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (polynomial_rings_mem_lem_174 Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem convex_measure_eq_lem_2150 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.CoreArithmeticNs134) (p : Fin Q.N) : Q.pow (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.tensorLiouvilleDef_6
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem polynomial_rings_prop_lem_1772 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.CoreArithmeticNs134) (hx : Q.IsWittSubspacePropPred52 x) (hμ : μ ≠ 0) (hs : Q.CombinatoricsGraphNs2 x)
    (O : ValuationSubring L) (a : K) (hb : Q.Below x (O.comap ρ) a) :
    Q.Below (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [polynomial_rings_eq_lem_952 Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.tensorLiouvilleDef_6 μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.tensorLiouvilleDef_6, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end PolynomialRingsNs420

theorem PolynomialRingsNs420 : PolynomialRingsStruct76 := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have h_step_hyp_63056 := PolynomialRingsNs420.polynomial_rings_prop_lem_524 Q ρ x hx
  refine ⟨((hQ.point L _ h_step_hyp_63056).2.2.2 μ hμ).1, PolynomialRingsNs420.convex_measure_eq_lem_2150 Q ρ x μ hQ,
    fun hs => ⟨?_,
    PolynomialRingsNs420.polynomial_rings_eq_lem_952 Q ρ x μ hQ hx hμ hs,
    fun O a hb => PolynomialRingsNs420.polynomial_rings_prop_lem_1772 Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.tensorLiouvilleDef_6 μ (ρ ∘ x) = Q.tensorLiouvilleDef_6 (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [PolynomialRingsNs420.polynomial_rings_eq_lem_270]
    rfl
  rw [e, PolynomialRingsNs420.polynomial_rings_eq_lem_952 Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.tensorLiouvilleDef_6 μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [PolynomialRingsNs420.polynomial_rings_eq_lem_952 Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.tensorLiouvilleDef_6 (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.tensorLiouvilleDef_6 μ (ρ ∘ z'.2))
    rw [PolynomialRingsNs420.polynomial_rings_eq_lem_270]
    rfl

end Arithmetic2.MilnorWood.Cone
