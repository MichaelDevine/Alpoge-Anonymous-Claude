module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly28
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomIff
public import Proofs.Polynomial.PolyRingHomCoeff2
public import Proofs.Polynomial.PolyAlgHomCoeff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) {J : ℝ}
  (he : X.AuxNs63 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem aux_lem_14495 : C.PolyAlgHomStruct (C.pair l).1 (C.pair l).2 hl := by
  classical
  obtain ⟨e', aux_sym_10304, h_step_37474, aux_sym_7719, hA, hB, h_step_20624⟩ := C.aux_sym_3124 l hl
  have aux_sym_4330 := C.aux_sym_5199 he hl (C.pair l).1 aux_sym_7719 hA
  have aux_sym_8628 := C.aux_sym_5199 he hl (C.pair l).2 aux_sym_7719 hB
  set A := (C.pair l).1
  set B := (C.pair l).2
  set R := (X.place l hl).reduction
  set n := s.σ.auxDef_1669
  set aux_sym_9322 := aux_sym_1376 X.F X.x (X.place l hl).coord
  have h_step_15935 : ∀ a, algebraMap X.K X.L (e a / aux_sym_9322 ^ 4) ∈ R.W := fun a => by
    have hmem : e a ∈ valuationSubmoduleFinsetDef l e := ⟨Pi.single a 1, fun b => by
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb], by simp [Pi.single_apply]⟩
    rw [he.fld_2602 l hl] at hmem
    exact hmem.mem
  have hσ : ∀ c j, algebraMap X.K X.L (auxDef_11738 e (la c) j / aux_sym_9322 ^ 4) ∈ R.W ∧
      R.aux_sym_269 (algebraMap X.K X.L (auxDef_11738 e (la c) j / aux_sym_9322 ^ 4)) = auxDef_11738 e' (la c) j := fun c j => by
    have e1 : algebraMap X.K X.L (auxDef_11738 e (la c) j / aux_sym_9322 ^ 4) =
        sumDef_201 (fun a => algebraMap X.K X.L (e a / aux_sym_9322 ^ 4)) (la c j) := by
      simp only [auxDef_11738, sumDef_201, Finset.sum_div, map_sum, mul_div_assoc, map_mul, map_natCast]
    obtain ⟨h1, h2⟩ := AuxNs353.aux_eq_lem_15525 h_step_15935 (la c j)
    refine ⟨e1 ▸ h1, ?_⟩
    rw [e1, h2]
    exact congrArg (fun f => sumDef_201 f (la c j)) (funext fun a => (aux_sym_7719 a).symm)
  have h_step_37854 : auxDef_11738 e' (la A) 0 ≠ 0 := hA.aux_sym_356.1
  have aux_sym_10642 : R.valuationDef (algebraMap X.K X.L (auxDef_11738 e (la A) 0 / aux_sym_9322 ^ 4)) = 1 :=
    AuxNs353.aux_iff_lem_649.1 (by rw [(hσ A 0).2]; exact h_step_37854)
  have h_step_40312 : aux_sym_9322 ≠ 0 := fun h => by
    rw [h, zero_pow (by norm_num), div_zero, map_zero, map_zero] at aux_sym_10642
    exact zero_ne_one aux_sym_10642
  have h_step_28292 : ∀ j, algebraMap X.K X.L (C.auxDef_13943 A B j) =
      algebraMap X.K X.L (auxDef_11738 e (la B) j / aux_sym_9322 ^ 4) / algebraMap X.K X.L (auxDef_11738 e (la A) 0 / aux_sym_9322 ^ 4) :=
    fun j => by rw [← map_div₀, div_div_div_cancel_right₀ (pow_ne_zero 4 h_step_40312)]; rfl
  have aux_sym_8683 : ∀ j, algebraMap X.K X.L (C.auxDef_13943 A B j) ∈ R.W ∧
      R.aux_sym_269 (algebraMap X.K X.L (C.auxDef_13943 A B j)) = auxDef_11738 e' (la B) j / auxDef_11738 e' (la A) 0 :=
    fun j => by
      rw [h_step_28292, ← (hσ B j).2, ← (hσ A 0).2]
      exact AuxNs353.aux_eq_lem_11679 (hσ B j).1 aux_sym_10642
  have h_step_714 : R.valuationDef (algebraMap X.K X.L (C.auxDef_13943 A B 0)) = 1 :=
    AuxNs353.aux_iff_lem_649.1 (by rw [(aux_sym_8683 0).2]; exact div_ne_zero hB.aux_sym_356.1 h_step_37854)
  have h_step_35170 : R.valuationDef (algebraMap X.K X.L (aux_sym_1376 X.F (C.aux_sym_10431 A) (C.aux_sym_10431 B))) = 1 := by
    have ht : Transcendental X.F (C.aux_sym_10431 A) := C.aux_lem_16085 (.inl A)
    rw [alg_hom_eq_lem_232 X.aux_sym_354 X.L ht]
    refine aux_sym_4330.isPrimitive.aux_eq_lem_6774 aux_sym_8628.isPrimitive.mem ?_
    rw [aux_sym_8628.alg_hom_fld_20]
    exact hB.aux_sym_4098
  have h_step_38659 := C.aux_sym_2840 he hl
  have h_step_53182 : (C.G A).natDegree = n := h_step_38659.aux_sym_3472.natDegree_eq.trans ((C.finrank_eq_lem_73 (.inl A)).trans (mul_one _))
  have h_step_2456 : Function.Injective (mapRingHom (algebraMap R.algHomComapDef_15 X.aux_sym_354)) :=
    map_injective _ Subtype.val_injective
  obtain ⟨aux_sym_2902, h_step_5078⟩ := AuxNs353.alg_hom_eq_of_coeff_lem (R := R) aux_sym_4330.coeff_mem
  obtain ⟨aux_sym_10252, h_step_16681⟩ := AuxNs353.alg_hom_eq_of_coeff_lem (R := R) aux_sym_8628.coeff_mem
  have h_step_48112 : aux_sym_2902.map (mapRingHom R.aux_sym_10811) = aux_sym_10304 := by
    ext j i
    rw [AuxNs353.alg_hom_coeff_eq_of_poly_lem h_step_5078, aux_sym_4330.fld_335]
  have h_step_21870 : aux_sym_10252.map (mapRingHom R.aux_sym_10811) = h_step_37474 := by
    ext j i
    rw [AuxNs353.alg_hom_coeff_eq_of_poly_lem h_step_16681, aux_sym_8628.fld_335]
  have h_step_4777 : aux_sym_2902.Monic := monic_of_injective h_step_2456 (h_step_5078 ▸ h_step_38659.aux_sym_3472.monic.map _)
  have h_step_26061 : aux_sym_2902.natDegree = n := by
    rw [← natDegree_map_eq_of_injective h_step_2456, h_step_5078,
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective), h_step_53182]
  have h_step_20938 : aux_sym_10304.natDegree = n := by rw [← h_step_48112, h_step_4777.natDegree_map, h_step_26061]
  have h_step_34481 : h_step_37474.natDegree = n := by
    have e1 := hA.poly_eq_lem_2
    have e2 := hB.poly_eq_lem_2
    omega
  have aux_sym_10215 : ∀ (c : s.σ.Γ) (Gc : R.algHomComapDef_15[X][Y]) (aux_sym_4746 : (X.place l hl).aux_sym_1599[X][Y]),
      Gc.map (mapRingHom (algebraMap R.algHomComapDef_15 X.aux_sym_354)) = (C.G c).map (mapRingHom (algebraMap X.F X.aux_sym_354)) →
      C.aux_decl_898 hl c e' aux_sym_4746 → algebraMap X.K X.L (C.aux_sym_382 c) ∈ R.W ∧
        R.aux_sym_269 (algebraMap X.K X.L (C.aux_sym_382 c)) = aevalAeval (auxDef_2065 (auxDef_11738 e' (la c)))
          (auxDef_13601 (auxDef_11738 e' (la c))) (derivative (Gc.map (mapRingHom R.aux_sym_10811))) := by
    intro c Gc aux_sym_4746 h_step_32086 rc
    have hd : (derivative Gc).map (mapRingHom (algebraMap R.algHomComapDef_15 X.aux_sym_354)) =
        (derivative (C.G c)).map (mapRingHom (algebraMap X.F X.aux_sym_354)) := by
      rw [← derivative_map, h_step_32086, derivative_map]
    rw [AuxNs3311.aux_sym_382, AuxNs353.alg_hom_eq_of_poly_lem_10 hd, ← rc.alg_hom_fld_20, ← rc.alg_hom_fld_25,
      derivative_map]
    exact AuxNs353.mem_of_poly_lem_5 rc.isPrimitive.mem rc.alg_hom_fld_28 _
  obtain ⟨h_step_47421, h_step_22828⟩ := aux_sym_10215 A aux_sym_2902 aux_sym_10304 h_step_5078 aux_sym_4330
  obtain ⟨h_step_21788, h_step_35983⟩ := aux_sym_10215 B aux_sym_10252 h_step_37474 h_step_16681 aux_sym_8628
  rw [h_step_48112] at h_step_22828
  rw [h_step_21870] at h_step_35983
  have h_step_41661 : algebraMap X.K X.L (C.aux_sym_2205 A B) ∈ R.W := by
    rw [AuxNs3311.aux_sym_2205, map_mul, map_pow]
    exact mul_mem (pow_mem (aux_sym_8683 0).1 _) h_step_21788
  have aux_sym_9599 : R.aux_sym_269 (algebraMap X.K X.L (C.aux_sym_2205 A B)) =
      polyDef_216 (auxDef_11738 e' (la B)) h_step_37474 / auxDef_11738 e' (la A) 0 ^ n := by
    rw [AuxNs3311.aux_sym_2205, map_mul, map_pow, AuxNs353.aux_eq_lem_5377 (pow_mem (aux_sym_8683 0).1 _) h_step_21788,
      AuxNs353.aux_eq_lem_15916, (aux_sym_8683 0).2, h_step_35983, polyDef_216, h_step_34481, div_pow]
    ring
  have hbound := C.aux_lem_31316 A B
  obtain ⟨N, h_step_52726, h_step_33641⟩ := Frame.AuxNs19.poly_lt_lem_7 h_step_38659.aux_sym_3472 hbound.1
  rw [h_step_53182] at h_step_52726
  have h_step_33765 : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N = C.aux_sym_2205 A B * C.aux_sym_382 A := h_step_33641
  have hdisc := C.poly_coeff_lem_18 A B (N := N) ⟨h_step_52726, h_step_33765⟩
  have h_step_27826 : ∀ j i, algebraMap X.F X.L ((N.coeff j).coeff i) ∈ R.W :=
    (aux_sym_4330.aux_sym_3871.alg_hom_coeff_iff_of_poly_lem h_step_52726).1 (by rw [h_step_33765, map_mul]; exact mul_mem h_step_41661 h_step_47421)
  obtain ⟨N', hN'⟩ := AuxNs353.alg_hom_eq_of_coeff_lem (R := R) h_step_27826
  have h_step_4731 : polyDef_216 (auxDef_11738 e' (la B)) h_step_37474 / auxDef_11738 e' (la A) 0 ^ n *
      aevalAeval (auxDef_2065 (auxDef_11738 e' (la A))) (auxDef_13601 (auxDef_11738 e' (la A))) (derivative aux_sym_10304) =
      aevalAeval (auxDef_2065 (auxDef_11738 e' (la A))) (auxDef_13601 (auxDef_11738 e' (la A))) (N'.map (mapRingHom R.aux_sym_10811)) := by
    have h3 : R.aux_sym_269 (algebraMap X.K X.L (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N)) =
        aevalAeval (auxDef_2065 (auxDef_11738 e' (la A))) (auxDef_13601 (auxDef_11738 e' (la A))) (N'.map (mapRingHom R.aux_sym_10811)) := by
      rw [AuxNs353.alg_hom_eq_of_poly_lem_10 hN', (AuxNs353.mem_of_poly_lem_5 aux_sym_4330.isPrimitive.mem aux_sym_4330.alg_hom_fld_28 N').2,
        aux_sym_4330.alg_hom_fld_20, aux_sym_4330.alg_hom_fld_25]
    rw [← h3, h_step_33765, map_mul, AuxNs353.aux_eq_lem_5377 h_step_41661 h_step_47421, aux_sym_9599, h_step_22828]
  have h_step_8292 : (N'.map (mapRingHom R.aux_sym_10811)).natDegree ≤ n := by
    refine natDegree_map_le.trans ?_
    rw [← natDegree_map_eq_of_injective h_step_2456, hN',
      natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective)]
    exact natDegree_le_of_degree_le h_step_52726.le
  have h_step_6736 := h_step_38659.aux_lem_19938 hbound.1 h_step_41661
  have h_step_50363 : ∀ i, (((C.polyDef_171 A B).coeff 0).map (algebraMap X.F X.aux_sym_354)).coeff i ∈ R.algHomComapDef_15 := fun i => by
    rw [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver _).2 (Frame.coeff_lem_76 h_step_6736 0 i)
  obtain ⟨c', hc', h_step_23709⟩ := AuxNs353.alg_hom_eq_of_coeff_lem_3 (R := R) h_step_50363
  have hres : ∀ {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (P Q : S[X][Y]),
      (resultant P Q n n).map φ = resultant (P.map (mapRingHom φ)) (Q.map (mapRingHom φ)) n n := by
    intro S T _ _ φ P Q
    rw [resultant_map_map, coe_mapRingHom]
  have key : (-1) ^ n * c' * polyDef_142 n aux_sym_2902 = resultant aux_sym_2902 N' n n := by
    apply map_injective (algebraMap R.algHomComapDef_15 X.aux_sym_354) Subtype.val_injective
    rw [hres, h_step_5078, hN', ← hres, ← hdisc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, hc', ← eq_of_poly_ring_hom_lem_16,
      h_step_5078]
    rfl
  have h_step_22858 : (-1) ^ n * c'.map R.aux_sym_10811 * polyDef_142 n aux_sym_10304 = resultant aux_sym_10304 (N'.map (mapRingHom R.aux_sym_10811)) n n := by
    have h := congrArg (Polynomial.map R.aux_sym_10811) key
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, ← eq_of_poly_ring_hom_lem_16,
      h_step_48112, hres] at h
    rwa [h_step_48112] at h
  obtain ⟨hc0, h_step_41959, hcop⟩ := AuxNs5568.poly_ne_zero_of_aeval_lem hA hB h_step_20938 h_step_20624 h_step_8292 h_step_4731 h_step_22858
  have hlc : ((-1) ^ n * c'.map R.aux_sym_10811).coeff (n * n) ≠ 0 := by
    rw [← h_step_41959, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hc0
  have h_step_48970 : R.aux_sym_10811 (c'.coeff (n * n)) ≠ 0 := by
    have e1 : ((-1 : (X.place l hl).aux_sym_1599[X]) ^ n) = Polynomial.C ((-1) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [e1, coeff_C_mul, coeff_map] at hlc
    exact right_ne_zero_of_mul hlc
  have hunit := AuxNs353.aux_lem_29478 h_step_48970
  have h_step_23051 : algebraMap X.F X.aux_sym_354 (((C.polyDef_171 A B).coeff 0).coeff (n * n)) = (c'.coeff (n * n) : X.aux_sym_354) := by
    have h := congrArg (fun p => p.coeff (n * n)) hc'
    simp only [coeff_map] at h
    exact h.symm
  have h_step_7558 : (c'.coeff (n * n) : X.aux_sym_354) ≠ 0 := fun h =>
    h_step_48970 (by rw [show c'.coeff (n * n) = 0 from Subtype.ext h, map_zero])
  have h_step_43834 : ((C.polyDef_171 A B).coeff 0).coeff (n * n) ≠ 0 := fun h => h_step_7558 (by rw [← h_step_23051, h, map_zero])
  have h_step_21481 : ((C.polyDef_171 A B).coeff 0).natDegree ≤ n * n := by
    have h := hbound.poly_coeff_le_lem_28 0
    have hη : (C.aux_sym_288 (.inl A)).aux_sym_327 = n := (C.finrank_eq_lem_73 (.inl A)).trans (mul_one _)
    rwa [hη, Nat.sub_zero] at h
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : R.algHomComapDef_15, v * c'.coeff (n * n) = 1 := ⟨_, hunit.val_inv_mul⟩
  have hm : (Polynomial.C v * c').Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one (n * n) (natDegree_C_mul_le _ _ |>.trans ?_) (by rw [coeff_C_mul, aux_sym_6589])
    rw [h_step_23709]
    exact natDegree_map_le.trans h_step_21481
  refine ⟨⟨?_, natDegree_C_mul_le _ _ |>.trans h_step_21481⟩, ⟨Polynomial.C v * c', polyDef_142 n aux_sym_2902, hm, ?_, ?_, ?_⟩,
    fun j => (aux_sym_8683 j).1, h_step_714, h_step_35170⟩
  · show (Polynomial.C (((C.polyDef_171 A B).coeff 0).coeff (n * n))⁻¹ * (C.polyDef_171 A B).coeff 0).coeff (n * n) = 1
    rw [coeff_C_mul, inv_mul_cancel₀ h_step_43834]
  · refine of_poly_ring_hom_lem_24 R.aux_sym_10811 (fun a ha => AuxNs353.aux_lem_29478 ha) hm ?_
    rw [Polynomial.map_mul, map_C, ← eq_of_poly_ring_hom_lem_16, h_step_48112]
    have hu' : IsUnit (R.aux_sym_10811 v) := IsUnit.of_mul_eq_one _ (by rw [← map_mul, aux_sym_6589, map_one])
    rw [isCoprime_mul_unit_left_left (isUnit_C.2 hu')]
    exact hcop.of_mul_left_right
  · show (Polynomial.C v * c').map _ =
      (Polynomial.C (((C.polyDef_171 A B).coeff 0).coeff (n * n))⁻¹ * (C.polyDef_171 A B).coeff 0).map _
    rw [Polynomial.map_mul, map_C, hc', Polynomial.map_mul, map_C, map_inv₀, h_step_23051]
    congr 2
    refine eq_inv_of_mul_eq_one_left ?_
    exact congrArg Subtype.val aux_sym_6589
  · rw [← eq_of_poly_ring_hom_lem_16, h_step_5078, eq_of_poly_ring_hom_lem_16]

end AuxNs3311

end aux_sym_5167.aux_sym_3096
