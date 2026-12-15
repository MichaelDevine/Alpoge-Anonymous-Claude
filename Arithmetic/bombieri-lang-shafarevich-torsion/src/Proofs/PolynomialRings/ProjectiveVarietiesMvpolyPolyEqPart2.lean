import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties
namespace ArtinGaloisNs390
variable {s N : ℕ} {L : Type} [Field L] {O : ValuationSubring L}

theorem mvpoly_poly_eq_lem {v : L} {H : PolynomialRingsNs1434 s N L} (a : MatrixLinearNs120 O (C 1 * H)) (b : MatrixLinearNs120 O (C v * H)) : O.valuation v = 1 := by
  rw [C_1, one_mul] at a
  obtain ⟨α, h⟩ := a.2
  obtain ⟨β, h'⟩ := b.2
  have u := (O.valuation_le_one_iff _).2 (b.1 α)
  rw [coeff_C_mul, map_mul, h, mul_one] at u
  rw [coeff_C_mul, map_mul] at h'
  exact u.antisymm (h'.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (a.1 β))))

theorem matrix_eq_lem_1402 (g : GL (Fin N) L) (t : Lˣ) : ∃ g' : GL (Fin N) L, g'.val = (t : L) • g.val ∧ (g'⁻¹).val = (t : L)⁻¹ • (g⁻¹).val :=
  ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by rw [smul_mul_smul_comm, mul_inv_cancel₀ t.ne_zero, one_smul, g.mul_inv], by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ t.ne_zero, one_smul, g.inv_mul]⟩, rfl, rfl⟩

theorem abs_le_of_sum_lem {t y : L} (h : O.valuation t = 1) (m : t * y ∈ O) : y ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, h, one_mul] at m

end ArtinGaloisNs390

open ArtinGaloisNs390 in
theorem polynomial_rings_eq_lem_2080 : CoreArithmeticStruct302 → CoreArithmeticNs82 → ArtinGaloisNs8 → IsValExistsPred22 → IsMatrixLinearLtPred20 := by
  intro matrix_linear_eq_lem_7804 sep cl fl s N n d a b L _ O _ F u g a0 d0 mu fa ⟨pr, I, hI, mvpolyPolyDef_182, e, γ, hc⟩
  obtain ⟨-, f2, linear_recurrence_eq_lem_228⟩ := fl s N n d a b L O F mu
  obtain ⟨t, ht⟩ := sep N n d a b e L O I _ γ g a0 hc mvpolyPolyDef_182 fa.2 (fun v f v0 h => by
    rw [Ideal.mem_comap] at h ⊢
    rw [map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (((map_ne_zero_iff _ O.subtype_injective).2 v0).isUnit.map C)).1 h) (by
    rw [hI, f2, (cl N L L O O (RingHom.id _) _ fun _ => rfl).1, polyIdealPrimeDef, (matrix_linear_eq_lem_7804.sat N L _).2.1])
  obtain ⟨g', g1, g2⟩ := matrix_eq_lem_1402 g t
  have hg : ∀ i j, g'.val i j ∈ O ∧ (g'⁻¹).val i j ∈ O := fun i j => by
    rw [g1, g2]
    exact ht i j
  have e1 : C (u : L) * matrixSumMatrixDef_20 g.val F = C ((u : L) * ((t : L) ^ ((s + 1) * d))⁻¹) * matrixSumMatrixDef_20 g'.val F := by
    rw [g1, ((matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N L F).2.2.2.1 d mu).2.1, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ (pow_ne_zero _ t.ne_zero)]
  rw [e1] at pr ⊢
  have v := mvpoly_poly_eq_lem ((linear_recurrence_eq_lem_228 fa).2.1 1 g' (map_one _) hg).1 pr
  refine ⟨(linear_recurrence_eq_lem_228 fa).2.1 _ g' v hg, fun u1 i j => ?_⟩
  rw [u1, Units.val_one, one_mul, map_inv₀, inv_eq_one, map_pow,
    pow_eq_one_iff_of_nonneg zero_le' (mul_ne_zero s.succ_ne_zero d0.ne')] at v
  exact ⟨abs_le_of_sum_lem v (ht i j).1, abs_le_of_sum_lem (by rw [map_inv₀, v, inv_one]) (ht i j).2⟩

end ProjectiveVarieties
