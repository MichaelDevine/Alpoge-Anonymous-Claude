module
public import Proofs.MvPolynomial.MvpolyPolyFinset24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3840
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518

private theorem mvpoly_aeval_le_lem_38 (L : Fin 2 → aux_sym_3199) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : aux_sym_3199) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def aux_sym_4519 (a b : ℚ) : aux_sym_3199 →ₐ[ℚ] aux_sym_3199 := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def algHomAevalDef_8 (a b : ℚ) : aux_sym_3199 →ₐ[ℚ] aux_sym_3199 := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem alg_hom_eq_lem_251 {a b : ℚ} (ha : a ≠ 0) :
    (algHomAevalDef_8 a b).comp (aux_sym_4519 a b) = AlgHom.id ℚ aux_sym_3199 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [aux_sym_4519, algHomAevalDef_8, ← C_mul, ← mul_assoc, ha]
  · simp [aux_sym_4519, algHomAevalDef_8]

private theorem alg_hom_eq_lem_293 {a b : ℚ} (ha : a ≠ 0) :
    (aux_sym_4519 a b).comp (algHomAevalDef_8 a b) = AlgHom.id ℚ aux_sym_3199 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [aux_sym_4519, algHomAevalDef_8]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [aux_sym_4519, algHomAevalDef_8]

private theorem mvpoly_le_lem_61 (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : aux_sym_3199).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem aux_sym_8428 : auxDef_12650 := by
  intro hT hM f q hq aux_sym_8921
  set a : ℚ := (q.num : ℚ) with h_step_6211
  set b : ℚ := (q.den : ℚ) with h_step_42297
  have ha : 0 < a := by rw [h_step_6211]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [h_step_42297]; exact_mod_cast q.den_pos
  have h_step_14066 : q = a / b := (Rat.num_div_den q).symm
  let σ : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 := AlgEquiv.ofAlgHom (aux_sym_4519 a b) (algHomAevalDef_8 a b)
    (alg_hom_eq_lem_293 ha.ne') (alg_hom_eq_lem_251 ha.ne')
  have aux_sym_7039 : ∀ z, aux_sym_3472 σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, aux_sym_3472, ev, aux_sym_4519]
  have h0 : aux_sym_3472 σ 0 = 0 := by rw [aux_sym_7039]; simp
  have hpre : aux_sym_3472 σ ⁻¹' auxDef_2651 q = aux_sym_5642 := by
    ext z
    simp only [Set.mem_preimage, aux_sym_7039, auxDef_2651, aux_sym_5642, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, h_step_14066]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (aux_sym_3472 σ) := (hT σ f aux_sym_5642 h0).2.1.2
  have h_step_5657 : aux_sym_3472 σ '' aux_sym_5642 = auxDef_2651 q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      aux_sym_3472 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [aux_sym_7039]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, h_step_6211, h_step_42297]
      field_simp
      ring
    · rfl
  have h_step_13311 : 3 ≤ (σ f).totalDegree := by
    refine aux_sym_8921.trans ?_
    calc f.totalDegree = (algHomAevalDef_8 a b (aux_sym_4519 a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, alg_hom_eq_lem_251 ha.ne', AlgHom.id_apply]
      _ ≤ (aux_sym_4519 a b f).totalDegree :=
          mvpoly_aeval_le_lem_38 _ (mvpoly_le_lem_61 a b) _
  rcases hM (σ f) h_step_13311 with h | h
  · left
    rw [← h_step_5657]
    exact (hT σ f aux_sym_5642 h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (auxDef_2651 q) h0).2.2.2.2.2.1 (by rwa [hpre])

end aux_sym_5167.AuxNs288.AuxNs3840
