import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs5842

variable {Λ L M : Type} [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M]

theorem aux_sym_8037 (O : ValuationSubring L) (hO : ∀ c : Λ, algebraMap Λ L c ∈ O) {z : L}
    (hz : z ∈ O) (P : Λ[X]) : aeval z P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hO a) (pow_mem hz n)

theorem aux_mem_lem_1116 (O : ValuationSubring L) {Y : L} (h : Y ^ 2 ∈ O) : Y ∈ O := by
  rcases O.mem_or_inv_mem Y with hY | hY
  · exact hY
  · rcases eq_or_ne Y 0 with rfl | h0
    · exact O.zero_mem
    · have e : Y = Y ^ 2 * Y⁻¹ := by field_simp
      rw [e]; exact mul_mem h hY

omit [IsScalarTower Λ L M] in
theorem aux_sym_216 (D : Derivation Λ L M) (G : Λ[X]) (R : Λ) (x y c : L) (hy : y ≠ 0)
    (hG : y ^ 2 = aeval x G) (hR : AuxNs3129 R G) : ∃ A B : Λ[X],
    (algebraMap Λ L R * c / y) • D x =
      (c * aeval x A * y) • D x + (2 * c * aeval x B) • D y := by
  have h_step_12408 : C R ∈ Ideal.span {G, derivative G} := hR
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 h_step_12408
  refine ⟨A, B, ?_⟩
  have hR' : algebraMap Λ L R = aeval x A * y ^ 2 + aeval x B * aeval x (derivative G) := by
    have e := congrArg (aeval x) hAB
    simp only [map_add, map_mul, aeval_C] at e
    rw [← e, hG]
  have hD : aeval x (derivative G) • D x = (2 * y) • D y := by
    rw [← D.map_aeval, ← hG, D.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, smul_smul]
    norm_num
  rw [hR']
  calc ((aeval x A * y ^ 2 + aeval x B * aeval x (derivative G)) * c / y) • D x
      = (c * aeval x A * y) • D x + (c * aeval x B / y) • (aeval x (derivative G) • D x) := by
        rw [smul_smul, ← add_smul]; congr 1; field_simp
    _ = _ := by
        rw [hD, smul_smul, show c * aeval x B / y * (2 * y) = 2 * c * aeval x B by field_simp]

end AuxNs5842

theorem AuxNs5842 : derivationPolyAlgHomDef_3 := by
  intro Λ L M _ _ _ _ _ _ _ D O g G p R x y hO h_step_53182 hpdeg h_step_50127 h_step_2868 hy h_step_55440
  have h2 : (2 : L) ∈ O := by simp
  have hxc : x ∈ Subfield.closure {x, y} := Subfield.subset_closure (by simp)
  have hyc : y ∈ Subfield.closure {x, y} := Subfield.subset_closure (by simp)
  by_cases hx : x ∈ O
  · obtain ⟨A, B, h⟩ :=
      aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_sym_216 D G R x y (aeval x p) hy h_step_55440 h_step_50127
    have h_step_33697 : y ∈ O := aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_mem_lem_1116 O
      (h_step_55440 ▸ aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_sym_8037 O hO hx G)
    have hm := fun P => aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_sym_8037 O hO hx P
    exact ⟨_, mul_mem (mul_mem (hm p) (hm A)) h_step_33697, _, mul_mem (mul_mem h2 (hm p)) (hm B),
      x, hx, y, h_step_33697, hxc, hyc, h⟩
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have aux_sym_5944 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    let _ := invertibleOfNonzero hx0
    have h_step_37178 := eval₂_reflect_mul_pow (algebraMap Λ L) x (2 * (g + 1) + 2) G h_step_53182
    have aux_sym_2 := eval₂_reflect_mul_pow (algebraMap Λ L) x g p (by omega)
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at h_step_37178 aux_sym_2
    have h_step_33655 : y * x⁻¹ ^ (g + 2) ≠ 0 := mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hx0))
    have h_step_50571 : (y * x⁻¹ ^ (g + 2)) ^ 2 = aeval x⁻¹ (reflect (2 * (g + 1) + 2) G) := by
      rw [mul_pow, h_step_55440, ← h_step_37178, ← pow_mul, inv_pow, show (g + 2) * 2 = 2 * (g + 1) + 2 by ring]
      exact mul_inv_cancel_right₀ (pow_ne_zero _ hx0) _
    obtain ⟨A, B, h⟩ := aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_sym_216 D
      (reflect (2 * (g + 1) + 2) G) R x⁻¹ (y * x⁻¹ ^ (g + 2)) (-aeval x⁻¹ (reflect g p))
      h_step_33655 h_step_50571 h_step_2868
    have hm := fun P => aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_sym_8037 O hO aux_sym_5944 P
    have h_step_22895 : y * x⁻¹ ^ (g + 2) ∈ O :=
      aux_sym_5167.aux_sym_7962.AuxNs1254.AuxNs5842.aux_mem_lem_1116 O (h_step_50571 ▸ hm _)
    have hq := hm (reflect g p)
    refine ⟨_, mul_mem (mul_mem (neg_mem hq) (hm A)) h_step_22895, _,
      mul_mem (mul_mem h2 (neg_mem hq)) (hm B), x⁻¹, aux_sym_5944, _, h_step_22895, inv_mem hxc,
      mul_mem hyc (pow_mem (inv_mem hxc) _), ?_⟩
    rw [← h, D.leibniz_inv, smul_smul, ← aux_sym_2]
    congr 1
    simp only [inv_pow]
    field_simp
    ring

end aux_sym_5167.aux_sym_7962.AuxNs1254
