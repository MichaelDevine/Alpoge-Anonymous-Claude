module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly28
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHomIff
public import Proofs.Derivation.DerivationPolyRingHomEq
public import Proofs.Galois.GaloisIntermediateFieldPolyEq4
public import Proofs.Polynomial.PolyRingHomAlgHom11

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.AuxNs1638 A num (C.auxDef_13943 A B 1 * C.aux_sym_382 A))
  (hden : C.AuxNs1638 A den (C.auxDef_13943 A B 0 * C.aux_sym_382 A))
include hnum hden

omit hnum hden in
private theorem aux_ne_zero_lem_638 : aux_sym_1376 X.F (C.aux_sym_10431 A) (C.aux_sym_10431 B) ≠ 0 := by
  have hA' := ((C.aux_sym_4741 A).aux_lem_11925).transcendental
  have hA := alg_hom_lem_174 X.aux_sym_354 X.L hA'
  have hB := alg_hom_lem_174 X.aux_sym_354 X.L ((C.aux_sym_4741 B).aux_lem_11925).transcendental
  intro h0
  have h1 := aux_eq_lem_9095 hA hB (algebraMap X.K X.L (C.aux_sym_10431 A))
  rw [aux_eq_lem_14274 hA, ← alg_hom_eq_lem_232 X.aux_sym_354 X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem aux_lem_9739 :
    aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) den num) =
      C.aux_sym_382 A * (C.auxDef_13943 A B 0 * C.aux_sym_382 A) ^ 2 * aux_sym_1376 X.F (C.aux_sym_10431 A) (C.aux_sym_10431 B) := by
  have hp := (C.aux_sym_4741 A).aux_lem_11925
  have hd : aux_sym_1376 X.F (C.aux_sym_10431 A) (C.aux_sym_10431 A) = 1 :=
    AuxNs353.aux_eq_lem_5508 X.aux_sym_354 X.L hp.transcendental
  have aux_sym_2511 (u : X.F[X][Y]) : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_499 (C.G A) u) =
      C.aux_sym_382 A * aux_sym_1376 X.F (C.aux_sym_10431 A) (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) u) := by
    simpa [hd] using eq_of_derivation_poly_lem_8 (aux_sym_1376 X.F (C.aux_sym_10431 A)) hp.aeval_eq_zero u
  obtain ⟨h_step_37854, hP, -⟩ := (C.aux_sym_4741 A).aux_sym_356
  obtain ⟨hB0, -, -⟩ := (C.aux_sym_4741 B).aux_sym_356
  have hq : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) num =
      C.aux_sym_10431 B * aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) den := by
    rw [hnum.eq, hden.eq]
    simp only [auxDef_13943, aux_sym_10431, auxDef_2065]
    field_simp
  simp only [aux_decl_533, map_sub, map_mul, aux_sym_2511]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem aux_ne_zero_lem_985 : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) den num) ≠ 0 := by
  obtain ⟨h_step_37854, hP, -⟩ := (C.aux_sym_4741 A).aux_sym_356
  obtain ⟨hB0, -, -⟩ := (C.aux_sym_4741 B).aux_sym_356
  rw [C.aux_lem_9739 A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.aux_ne_zero_lem_638 A B)
  simp only [auxDef_13943]
  exact div_ne_zero hB0 h_step_37854

omit hnum hden in
private theorem aeval_le_lem {P : aux_sym_360 X.aux_sym_354 X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.aux_sym_354]
  exact aeval_le_of_poly_lem_7 P ht _

omit hnum hden in
private theorem alg_hom_eq_lem_271 (P : aux_sym_360 X.aux_sym_354 X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.aux_eq_lem_12141 h0, IsScalarTower.algebraMap_apply X.F X.aux_sym_354 X.L, P.alg_hom_eq_zero_lem_20, neg_zero, WithZero.exp_zero]

private theorem aeval_lem_46 (hlc : C.coeffDef_39 A B ≠ 0) :
    (C.aux_sym_288 (.inl A)).AuxNs19 (aeval (C.aux_sym_10431 A) ((C.aux_sym_8326 A * C.aux_sym_8730 A B) ^ (s.auxDef_6500 - 1)) /
      aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) den num)) := by
  have hA : AuxNs5568 _ _ _ := C.aux_sym_4741 A
  have hB : AuxNs5568 _ _ _ := C.aux_sym_4741 B
  have h_step_47421 := (C.aux_sym_4741 A).aux_lem_11925
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.aux_sym_354).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.aux_sym_354))).natDegree = s.σ.auxDef_1669 := by
    rw [natDegree_map_eq_of_injective hinj, (C.aux_sym_4741 A).poly_eq_lem_2 hg]
    rfl
  have hn1 : 1 ≤ s.σ.auxDef_1669 := by simp only [AuxNs38.auxDef_1669]; omega
  have h_step_35628 := C.aux_ne_zero_lem_985 A B hnum hden
  set J := aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) den num) with aux_sym_5952
  have hxA : algebraMap X.K X.L (C.aux_sym_10431 A) = auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.aux_sym_2797 A) = auxDef_13601 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.aux_sym_10431 B) = auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la B) i) :=
    map_div₀ _ _ _
  have aux_sym_1515 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) q) =
      aevalAeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
        (auxDef_13601 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.aux_sym_354))) := by
    rw [AuxNs353.alg_hom_eq_of_poly_lem_7, hxA, hyA, AuxNs353.alg_hom_of_poly_lem_10]
  have aux_sym_10215 (q : X.F[X]) : algebraMap X.K X.L (aeval (C.aux_sym_10431 A) q) =
      aeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine of_alg_hom_lem_92 X.aux_sym_354 X.L h_step_47421.transcendental fun P hP => ?_
  have hx : P.1 (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i)) ≤ 1 := by
    rw [← hxA, ← aux_sym_360.aux_lem_29087]
    exact hP
  have he : s.auxDef_6500 - 1 ≠ 0 := by
    simp only [AuxNs1294.auxDef_6500]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [aux_sym_360.aux_sym_61]
  have h_step_33176 : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 h_step_35628
  have h_step_51736 : algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, aux_sym_360.aux_eq_lem_10546 P (pow_ne_zero _ h_step_51736) h_step_33176, aux_sym_360.aux_lem_108]
  have ha : 0 ≤ P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B))) := by
    rw [aux_sym_360.aux_lem_29087, aux_sym_10215]
    exact aeval_le_lem hx _
  have h_step_45966 : P.aux_sym_61 (algebraMap X.K X.L J) ≤
      (s.auxDef_6500 - 1 : ℕ) * P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B))) := by
    rcases ha.eq_or_lt with ha0 | aux_sym_4153
    · have hsplit : algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B)) =
          algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A)) *
            algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8730 A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at h_step_51736
      have hr0 := left_ne_zero_of_mul h_step_51736
      have hm0 := right_ne_zero_of_mul h_step_51736
      have h_step_48368 : 0 ≤ P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A))) := by
        rw [aux_sym_360.aux_lem_29087, aux_sym_10215]
        exact aeval_le_lem hx _
      have h_step_30578 : 0 ≤ P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8730 A B))) := by
        rw [aux_sym_360.aux_lem_29087, aux_sym_10215]
        exact aeval_le_lem hx _
      have hsum := ha0
      rw [hsplit, P.aux_lem_136 hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A))) = 1 := by
        rw [P.aux_eq_lem_12141 hr0, show P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8730 A B))) = 1 := by
        rw [P.aux_eq_lem_12141 hm0, show P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8730 A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : AuxNs6688 (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          (auxDef_13601 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.aux_sym_354))) P := by
        refine hA.aux_sym_3472.of_poly_aeval_lem_19 hx ?_
        rw [hnA, eq_of_poly_ring_hom_lem_16, aeval_map_algebraMap, ← aux_sym_10215]
        exact hr1
      have hχ : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2205 A B) (C.polyDef_171 A B) = 0 :=
        (C.aux_lem_31316 A B).1.aux_eq_zero_lem_331
      have hχ' : aevalAeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          (algebraMap X.K X.L (C.aux_sym_2205 A B))
          ((C.polyDef_171 A B).map (mapRingHom (algebraMap X.F X.aux_sym_354))) = 0 := by
        rw [AuxNs353.alg_hom_of_poly_lem_10, ← hxA, ← AuxNs353.alg_hom_eq_of_poly_lem_7, hχ, map_zero]
      have h_step_16576 := ((C.aux_sym_288 (.inl A)).poly_lem_139 (C.aux_sym_2205 A B)).map (mapRingHom (algebraMap X.F X.aux_sym_354))
      have hlm : algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8730 A B)) =
          algebraMap X.F X.L (C.coeffDef_39 A B) * algebraMap X.K X.L (aeval (C.aux_sym_10431 A) ((C.polyDef_171 A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (Polynomial.C (C.coeffDef_39 A B) * (C.polyDef_171 A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, alg_hom_eq_lem_271 P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          (((C.polyDef_171 A B).map (mapRingHom (algebraMap X.F X.aux_sym_354))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← aux_sym_10215]
        exact hm1
      have hunit := eq_of_poly_coeff_lem_10 h_step_16576 hχ' hx hconst
      rw [C.alg_hom_lem_101 A B] at hunit
      have hgB := (hA.iff_of_poly_lem_23 hB hnA hx).1 hunit
      have hW := eq_of_poly_lem_49 hA hB hgA hgB
      have h_step_19878 : algebraMap X.K X.L J = aevalAeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          (auxDef_13601 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.aux_sym_354)))) *
          ((algebraMap X.K X.L (auxDef_11738 e (la B) 0) / algebraMap X.K X.L (auxDef_11738 e (la A) 0)) *
            aevalAeval (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
              (auxDef_13601 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.aux_sym_354))))) ^ 2 *
          aux_sym_1376 X.aux_sym_354 (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la A) i))
            (auxDef_2065 fun i => algebraMap X.K X.L (auxDef_11738 e (la B) i)) := by
        rw [aux_sym_5952, C.aux_lem_9739 A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          alg_hom_eq_lem_232 X.aux_sym_354 X.L h_step_47421.transcendental, hxA, hxB, derivative_map, ← aux_sym_1515, auxDef_13943, map_div₀]
      have h_step_97 : P.aux_sym_61 (algebraMap X.K X.L J) = 0 := by
        rw [aux_sym_360.aux_sym_61, h_step_19878, hW, WithZero.log_one, neg_zero]
      rw [h_step_97, ← ha0, mul_zero]
    · have h_step_3918 : AuxNs5989 s.σ.auxDef_1669 den := by
        obtain ⟨N, hN, hT⟩ := C.aux_exists_lem_162 A B 0
        rwa [AuxNs1638.aux_lem_392 C A hden hN]
      have h_step_45970 : AuxNs5989 s.σ.auxDef_1669 num := by
        obtain ⟨N, hN, hT⟩ := C.aux_exists_lem_162 A B 1
        rwa [AuxNs1638.aux_lem_392 C A hnum hN]
      have hW := AuxNs5989.aux_decl_533 ((C.aux_sym_4741 A).aux_sym_7283 hg) h_step_3918 h_step_45970
      have h_step_19878 := aux_sym_1515 (aux_decl_533 (C.G A) den num)
      rw [← aux_sym_5952] at h_step_19878
      have hle := finrank_le_of_poly_lem_2 hA.transcendental hA.aux_mem_lem_1952
        (hW.map (algebraMap X.F X.aux_sym_354)) (h_step_19878 ▸ h_step_33176) P
      rw [← h_step_19878, ← hA.aux_sym_3472.natDegree_eq, hnA] at hle
      have hpp : ((s.auxDef_6500 - 1 : ℕ) : ℤ) = 4 * (s.σ.auxDef_1669 : ℤ) ^ 2 - 1 := by
        simp only [AuxNs1294.auxDef_6500]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.auxDef_1669 ^ 2)]
        ring
      rw [hpp]
      have h_step_14462 : (1 : ℤ) ≤ s.σ.auxDef_1669 := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.auxDef_1669 from rfl] at hle
      push_cast at hle
      have h_step_24842 : 1 ≤ P.aux_sym_61 (algebraMap X.K X.L (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A * C.aux_sym_8730 A B))) := aux_sym_4153
      have hm := mul_le_mul_of_nonneg_left h_step_24842 (show (0 : ℤ) ≤ 4 * (s.σ.auxDef_1669 : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem aeval_exists_lem (hlc : C.coeffDef_39 A B ≠ 0) :
    ∃ U, C.AuxNs1638 A U (aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A ^ s.auxDef_6500 * C.aux_sym_8730 A B ^ s.auxDef_6500) /
      aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) den num)) := by
  have h_step_47421 := (C.aux_sym_4741 A).aux_lem_11925
  have hn := (C.aux_sym_4741 A).poly_eq_lem_2 s.σ.two_le
  have hn1 : 1 ≤ s.σ.auxDef_1669 := by have := s.σ.two_le; simp only [AuxNs38.auxDef_1669]; omega
  obtain ⟨N, -, hN⟩ := Frame.AuxNs19.poly_lt_lem_7 (η := C.aux_sym_288 (.inl A)) (y := C.aux_sym_2797 A)
    (G := C.G A) h_step_47421 (C.aeval_lem_46 A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := poly_eq_lem_118 (G := C.G A) (n := s.σ.auxDef_1669) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.aux_sym_8730 A B)) %ₘ C.G A, ?_⟩
  convert C.of_poly_lem_186 A (N * V * Polynomial.C (C.aux_sym_8730 A B)) using 1
  have hUV' := congrArg (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A)) hUV
  rw [map_add, map_mul, map_mul, h_step_47421.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N = _ * C.aux_sym_382 A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.auxDef_6500 = q + 1 := ⟨s.auxDef_6500 - 1, by
    simp only [AuxNs1294.auxDef_6500]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.aux_sym_10431 A) (C.aux_sym_8326 A) = C.aux_sym_382 A * aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end AuxNs3311

end aux_sym_5167.aux_sym_3096
