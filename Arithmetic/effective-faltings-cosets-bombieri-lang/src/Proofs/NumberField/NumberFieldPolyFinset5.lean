module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private def sumDef_50 (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) : ℤ[X] :=
  ∑ i : Fin (B + 1), C ((v i : ℤ)) * X ^ (i : ℕ)

private theorem poly_le_lem_143 (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) :
    (sumDef_50 B v).natDegree ≤ B :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private theorem eq_of_poly_lem_305 {B : ℕ} {f : ℤ[X]} (hf : AuxNs4962 B f) :
    ∃ v, sumDef_50 B v = f := by
  obtain ⟨aux_sym_8921, hcoeff⟩ := hf
  refine ⟨fun i => ⟨f.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hcoeff i))⟩, ?_⟩
  rw [sumDef_50]
  conv_rhs =>
    rw [as_sum_range' f (B + 1) (Nat.lt_succ_of_le aux_sym_8921)]
    simp only [← C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (B + 1)

private theorem finset_card_eq_lem_32 (B : ℕ) :
    Fintype.card (Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) = (2 * B + 1) ^ (B + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

private theorem mem_of_number_field_poly_lem {F : Type} [Field F] [NumberField F] {x : F} {f : ℤ[X]}
    {c : ℚ} (hc : c ≠ 0) (hf : f.map (Int.castRingHom ℚ) = C c * minpoly ℚ x) :
    x ∈ (f.map (Int.castRingHom F)).roots := by
  have aux_sym_2099 : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr hc) aux_sym_2099 (by simpa using hf.symm)
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr aux_sym_706), IsRoot,
    ← algebraMap_int_eq, eval_map_algebraMap, ← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf]
  simp

theorem aux_lem_23890 : AuxNs2620 := by
  classical
  intro G G' hL hM g F _ _ hF
  have hG := hL.1
  set B := G g
  set T : Finset F := Finset.univ.biUnion fun v =>
    ((sumDef_50 B v).map (Int.castRingHom F)).roots.toFinset
  have hsub : {x : F | ht x ≤ g} ⊆ T := by
    intro x hx
    obtain ⟨f, c, hc, hfB, hf⟩ := hM g F x hF (by exact_mod_cast hx)
    obtain ⟨v, rfl⟩ := eq_of_poly_lem_305 hfB
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Multiset.mem_toFinset.mpr (mem_of_number_field_poly_lem hc hf)⟩
  have hT : T.card ≤ (2 * B + 1) ^ (B + 1) * B := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← finset_card_eq_lem_32, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (poly_le_lem_143 B v)))
  have hB : B ≤ G^[1] g := hG.aux_le_lem_6 (i := 0) le_rfl
  have h₂ : 2 ≤ G^[1] g := le_trans (Nat.le_add_left 2 g) (hG.aux_le_lem_2123 g)
  have h_step_24128 : 2 * B ≤ G^[2] g := hG.aux_sym_351 h₂ hB
  have h₁ : 1 ≤ G^[2] g := hG.up (i := 1) (by omega) (by norm_num)
  have hbase : 2 * B + 1 ≤ G^[3] g := hG.aux_sym_266 h_step_24128 h₁
  have aux_sym_4200 : B + 1 ≤ G^[3] g := hG.aux_sym_266 (hG.up hB (by norm_num)) h₁
  have aux_sym_5406 : (2 * B + 1) ^ (B + 1) ≤ G^[4] g := hG.aux_sym_32 hbase aux_sym_4200
  have hN : (2 * B + 1) ^ (B + 1) * B ≤ G' g :=
    hL.le (hG.aux_sym_351 aux_sym_5406 (hG.up hB (by norm_num))) (by norm_num)
  calc {x : F | ht x ≤ g}.encard ≤ (T : Set F).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ G' g := by exact_mod_cast hT.trans hN

end AuxNs3019.AuxNs1893
