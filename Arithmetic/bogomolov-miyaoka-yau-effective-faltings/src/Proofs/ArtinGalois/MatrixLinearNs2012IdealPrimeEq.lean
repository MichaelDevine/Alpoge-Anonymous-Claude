import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField Filter WithZero
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

namespace ArtinGaloisNs1946

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {ℓ : (∀ k, L k) →+* Ω} {M : IntermediateField K Ω}
  {Φ : CoreArithmeticStruct470} {d : ∀ k, Derivation (E k) (L k) (L k)} {S : ∀ k, SchemesCurvesNs40 Φ (d k)} {δ : Derivation K M M}
  {R : SchemesCurvesNs40 Φ δ} {U : Set M} {U' : ∀ k, Set (L k)} {κ : M} {κ' : ∀ k, L k}

theorem ideal_prime_eq_zero_lem (a : ∀ i, R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0)
    (b : ∀ i j, (κ ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => κ' k ^ Φ.k * (S k).B j / (S k).A i)
    (hU : ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ U' k) → z ∈ U) (h : ∀ᶠ k in 𝒰, CoreArithmeticModelNs2 (S k) (U' k) (κ' k)) :
    CoreArithmeticModelNs2 R U κ := by
  obtain ⟨i, h⟩ := Ultrafilter.eventually_exists_iff.1 h
  exact ⟨i, (a i).2 (h.mono fun k c => c.1), fun j => hU _ _ (b i j) (h.mono fun k c => c.2 j)⟩

theorem up (a : ∀ i, R.A i ≠ 0 ↔ ∀ᶠ k in 𝒰, (S k).A i ≠ 0)
    (b : ∀ i j, (κ ^ Φ.k * R.B j / R.A i : M) = ℓ fun k => κ' k ^ Φ.k * (S k).B j / (S k).A i)
    (hU : ∀ (z : M) w, z = ℓ w → z ∈ U → ∀ᶠ k in 𝒰, w k ∈ U' k) (h : CoreArithmeticModelNs2 R U κ) :
    ∀ᶠ k in 𝒰, CoreArithmeticModelNs2 (S k) (U' k) (κ' k) := by
  obtain ⟨i, h1, h2⟩ := h
  filter_upwards [(a i).1 h1, eventually_all.2 fun j => hU _ _ (b i j) (h2 j)] with k c c' using ⟨i, c, c'⟩

end ArtinGaloisNs1946

open ArtinGaloisNs1946 in
theorem artin_galois_eq_lem_3792 (h : WittSubspaceStruct76) : MatrixLinearNs2012.Bounded2 := by
  intro Φ g m hg
  unfold MatrixLinearStruct152
  by_contra! H
  choose E L _ _ _ _ _ _ d S x y gen top ap low no using fun n : ℕ => H ⟨n.factorial, n.factorial_pos⟩
  let 𝒰 := hyperfilter ℕ
  obtain ⟨⟨K, _, e, he⟩, -⟩ := core_arithmetic_eq_lem_13762.val_fld_3948 𝒰 E
  obtain ⟨⟨Ω, _, ℓ, hl⟩, mm⟩ := core_arithmetic_eq_lem_13762.val_fld_3948 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := mm E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  have := h.val_fld_3360 𝒰 E K e he fun _ => inferInstance
  obtain ⟨M, hM⟩ := h.val_fld_316 𝒰 E L K Ω e ℓ he hl hψ g gen
  obtain ⟨π, hπ⟩ := h.val_fld_6642 𝒰 E L K Ω e ℓ he hl hψ g gen M hM
  have polynomialRingsDef_390 := h.val_fld_5764 𝒰 E L K Ω e ℓ he hl hψ g gen M π hM hπ
  obtain ⟨δ, R, hR⟩ := h.val_fld_190 𝒰 E L K Ω e ℓ he hl hψ g gen M Φ d S hM top
  have fn := hM.fn
  have val : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => hπ.val P z w 0
  have one : ∀ (v : M) v', v = ℓ v' → ∀ i j, (δ v ^ Φ.k * R.B j / R.A i : M) =
      ℓ fun k => d k (v' k) ^ Φ.k * (S k).B j / (S k).A i := fun v v' core_arithmetic_eq_lem_15176 i j => by
    simpa only [div_one, Pi.one_apply] using (hR i).2 j v 1 v' 1 core_arithmetic_eq_lem_15176 (map_one ℓ).symm
  obtain ⟨T, good, polynomial_rings_iff_lem_290⟩ := h.val_fld_2886 K M Φ δ R m (π x) (fun j => π fun k => y k j) (by
    refine ⟨?_, fun j j' c => ?_⟩
    · rintro ⟨j, c⟩
      obtain ⟨k, c⟩ := ((hπ.inj _ _).1 c).exists
      exact (ap k).1 ⟨j, c⟩
    · obtain ⟨k, c⟩ := ((hπ.inj _ _).1 c).exists
      exact (ap k).2 c) (polynomialRingsDef_390 ▸ hg) (by
    refine ⟨fun P v core_arithmetic_eq_lem_15176 => ?_, fun j v => ?_⟩
    · obtain ⟨P, rfl⟩ := hπ.surj P
      obtain ⟨v', c⟩ := hl.1 v
      exact ideal_prime_eq_zero_lem (fun i => (hR i).1) (one v v' c.symm) (fun z w a => (val P z w a).2)
        (((val P v v' c.symm).1 core_arithmetic_eq_lem_15176).mono fun k => (low k).1 (P k) (v' k))
    · obtain ⟨v', c⟩ := hl.1 v
      exact ideal_prime_eq_zero_lem (fun i => (hR i).1) (fun i j => (hR i).2 j v v v' v' c.symm c.symm)
        (fun z w a => (val (fun k => y k j) z w a).2) (.of_forall fun k => (low k).2 j (v' k)))
  rw [polynomialRingsDef_390] at good polynomial_rings_iff_lem_290
  choose Δ' d1 d2 d3 core_arithmetic_le_lem_3474 using fun Δ : T => h.val_fld_5418 𝒰 E L K Ω e ℓ he hl hψ g gen M π x Δ hM hπ (good Δ Δ.2)
  choose β hβ schemes_curves_prop_lem_1272 using fun k => no k ((Finset.univ.image fun Δ => Δ' Δ k).filter
    fun Δ => Δ.CoreArithmeticNs3170 g (x k) ∧ Δ.n ≤ k.factorial) fun Δ c => (Finset.mem_filter.1 c).2
  obtain ⟨W, hW, hq⟩ := core_arithmetic_eq_lem_13762.val_fld_4956 𝒰 E K e β he hβ
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ N : ℕ, ∀ᶠ k in 𝒰, N ≤ k := fun N => (eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop
  have tr : ∀ a, e a ∈ (W : Set K) → ∀ᶠ k in 𝒰, a k ∈ β k ⟨k.factorial, k.factorial_pos⟩ := fun a ha => by
    obtain ⟨N, hN⟩ := (hW a).1 ha
    filter_upwards [hN, matrix_linear_mem_of_mvpoly_poly_lem_134 N] with n a b
    obtain ⟨c, hc⟩ : N ∣ ⟨n.factorial, n.factorial_pos⟩ := PNat.dvd_iff.2 (Nat.dvd_factorial N.2 b)
    exact hc ▸ (hβ n).mono _ _ a
  obtain ⟨Δ, hΔ, abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_iff_lem_290 W fun q => by
    rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem W q.num) (hq q.den)
  have submoduleDef_50 : ∀ᶠ k in 𝒰, MatrixLinearNs364 (S k) (x k) (Δ' ⟨Δ, hΔ⟩ k).u (β k ⟨k.factorial, k.factorial_pos⟩) :=
    up (fun i => (hR i).1) (one _ _ (d2 ⟨Δ, hΔ⟩)) (fun z w a b =>
      ((val x z w a).1 b.1).and (tr _ (hπ.ev x z w a ▸ b.2))) complexAnalyticDef_38
  obtain ⟨k, ⟨a, b⟩, c, f⟩ := ((submoduleDef_50.and (d3 ⟨Δ, hΔ⟩)).and ((core_arithmetic_le_lem_3474 ⟨Δ, hΔ⟩ m y _ _ tr abelianHeightsDef_260).and (matrix_linear_mem_of_mvpoly_poly_lem_134 Δ.n))).exists
  refine schemes_curves_prop_lem_1272 k _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), b, ?_⟩) c a
  rw [d1]
  exact f.trans (Nat.self_le_factorial k)

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
