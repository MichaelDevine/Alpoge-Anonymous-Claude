import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430
import Proofs.MatrixLinear.VArtinGaloisMem

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem artin_galois_eq_lem_3130 (C : CoreArithmeticNs2430 Ω) : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem polynomial_rings_subset_lem_14 (C : CoreArithmeticNs2430 Ω) (b : AlgebraicNumbers) : AlgebraicNumbers⟮C.t - algebraMap AlgebraicNumbers Ω b⟯ = AlgebraicNumbers⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self AlgebraicNumbers C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))
      (IntermediateField.algebraMap_mem AlgebraicNumbers⟮C.t - algebraMap AlgebraicNumbers Ω b⟯ b)

private theorem artin_galois_eq_lem_7088 (C : CoreArithmeticNs2430 Ω) (b : AlgebraicNumbers) :
    Transcendental AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b) := by
  have := artin_galois_eq_lem_3130 C
  rw [ArtinGaloisNs1868.V.artin_galois_iff_lem_116]
  rintro ⟨a, h⟩
  exact (ArtinGaloisNs1868.V.artin_galois_iff_lem_116.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem deg_eq_lem_94 (C : CoreArithmeticNs2430 Ω) (b : AlgebraicNumbers) :
    (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺.degree = C.degree_2 := by
  have := artin_galois_eq_lem_3130 C
  rw [ArtinGaloisNs1868.V.finrank_deg_eq_lem_6 (artin_galois_eq_lem_7088 C b)]
  exact_mod_cast congrArg (fun L : IntermediateField AlgebraicNumbers Ω => finrank L Ω) (polynomial_rings_subset_lem_14 C b)

private theorem artin_galois_eq_lem_10122 (C : CoreArithmeticNs2430 Ω) {v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω} {b : AlgebraicNumbers} {e : ℕ} (h : C.Over v b e) :
    (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺ v = e := by
  have := artin_galois_eq_lem_3130 C
  change (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b) v)⁺ = e
  rw [ArtinGaloisNs1868.V.supp_eq_lem_4, ArtinGaloisNs1868.V.matrix_linear_eq_lem_5016 h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem deg_sum_le_lem_4 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem artin_galois_eq_lem_6956 : NcardAbsStruct32 := by
  intro Ω _ _ C
  have := artin_galois_eq_lem_3130 C
  change (∀ v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω) b e, C.Over v b e → e ≤ C.degree_2) ∧
    (∀ b, {v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω | ∃ e, C.Over v b e}.encard ≤ C.degree_2) ∧
    ∀ w : Ω, (∀ v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w
  refine ⟨fun P core_arithmetic_eq_lem_15176 => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.schemes_curves_le_lem_178 (f := C.t) core_arithmetic_eq_lem_15176
    have h0 : C.t - algebraMap AlgebraicNumbers Ω (P.ev C.t) ≠ 0 := fun e =>
      artin_galois_eq_lem_7088 C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.val_lt_lem_2 h0).2 hb
    refine ⟨P.ev C.t, (P.nat_deg_exists_lem (C.t - algebraMap AlgebraicNumbers Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.sum_eq_zero_lem_206 h0, Int.toNat_of_nonneg hpos.le]
  · have hle := deg_sum_le_lem_4 (posPart_nonneg (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))) {v}
    rw [Finset.sum_singleton, artin_galois_eq_lem_10122 C h, deg_eq_lem_94] at hle
    exact_mod_cast hle
  · set D := (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺ with hD
    have hsub : {v : ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (ArtinGaloisNs1868.V.CoreArithmeticNs226 AlgebraicNumbers Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, artin_galois_eq_lem_10122 C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := deg_sum_le_lem_4 (posPart_nonneg (ArtinGaloisNs1868.V.val_iff_lem_160 AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))) hfin.toFinset
    rw [deg_eq_lem_94] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 core_arithmetic_eq_lem_15176
      rw [hD, artin_galois_eq_lem_10122 C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact ArtinGaloisNs1868.V.artin_galois_prop_lem_2654 _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton AlgebraicNumbers C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers C.t, C.transcendental⟩

end ExplicitBounds.ArtinGaloisNs1930
