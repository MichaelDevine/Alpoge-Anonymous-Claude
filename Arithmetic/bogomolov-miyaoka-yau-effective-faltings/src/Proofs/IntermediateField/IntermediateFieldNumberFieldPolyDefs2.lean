module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace38
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq4
public import Proofs.Galois.GaloisIntermediateFieldPolyEq5

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) {J : ℝ} (he : X.AuxNs63 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure aux_decl_898 (c : s.σ.Γ) (e' : Fin (aux_sym_8316 s.σ.g d) → (X.place l hl).fld_1608)
    (G : (X.place l hl).aux_sym_1599[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  fld_335 : ∀ j i, (X.place l hl).reduction.auxDef_8635
    (algebraMap X.F X.aux_sym_354 (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  aux_sym_3871 : (X.place l hl).reduction.AuxNs564 (algebraMap X.K X.L (C.aux_sym_10431 c))
    fun j : Fin s.σ.auxDef_1669 => algebraMap X.K X.L (C.aux_sym_2797 c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.AuxNs456 (algebraMap X.K X.L (C.aux_sym_10431 c))
  alg_hom_fld_28 : algebraMap X.K X.L (C.aux_sym_2797 c) ∈ (X.place l hl).reduction.W
  alg_hom_fld_20 : (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (C.aux_sym_10431 c)) = auxDef_2065 (auxDef_11738 e' (la c))
  alg_hom_fld_25 : (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (C.aux_sym_2797 c)) = auxDef_13601 (auxDef_11738 e' (la c))
  alg_hom_fld_5 : (X.place l hl).reduction.valuationDef (algebraMap X.K X.L (C.aux_sym_382 c)) = 1

include he

theorem aux_sym_5199 (c : s.σ.Γ) {e' : Fin (aux_sym_8316 s.σ.g d) → (X.place l hl).fld_1608}
    {G : (X.place l hl).aux_sym_1599[X][Y]}
    (aux_sym_7719 : ∀ a, e' a = (X.place l hl).reduction.aux_sym_269
      (algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4)))
    (hG : AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 (X.place l hl).aux_sym_1599
      ((X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (X.place l hl).coord))) (auxDef_11738 e' (la c)) G) :
    C.aux_decl_898 hl c e' G := by
  classical
  obtain rfl : e' = _ := funext aux_sym_7719
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_52168 := (X.place l hl).good.aux_lem_417
  obtain ⟨sp, aux_sym_2720⟩ := h_step_52168.aux_exists_lem_60
  have hD : aux_sym_1376 X.F X.x (X.place l hl).coord ≠ 0 := AuxNs353.AuxNs456.aux_ne_zero_lem_641 hx hz
  have h_step_6366 : ∀ a, e a ∈ X.aux_sym_4787 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_step_47537 : ∀ a, e a ∈ X.aux_decl_422 l hl 4 := fun a => by
    rw [← he.fld_2602 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_step_39866 : ∀ a, algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.AuxNs6697 X.F X.x (X.place l hl).coord 4 (e a) from h_step_47537 a).mem
  have h_step_2066 : ∀ i, auxDef_11738 e (la c) i ∈ X.aux_sym_4787 4 := fun i => by
    simp only [auxDef_11738, sumDef_201]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_step_6366 a) _
  set w : Fin 3 → X.K := fun i => auxDef_11738 e (la c) i / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4 with hw
  have h_step_22872 : ∀ i, algebraMap X.K X.L (w i) =
      sumDef_201 (fun a => algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, auxDef_11738, sumDef_201, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_step_12165 : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_step_22872]; exact (AuxNs353.aux_eq_lem_15525 h_step_39866 _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      aux_sym_2217 (((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (AuxNs353.aux_iff_lem_2018 (k := X.aux_sym_354) (L := X.L) hx
      (AuxNs353.AuxNs456.of_alg_hom_lem_211 X.F hz) (n := 4)).2 (h_step_2066 i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (w i))) =
      auxDef_11738 (fun a => (X.place l hl).reduction.aux_sym_269
        (algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [h_step_22872, (AuxNs353.aux_eq_lem_15525 h_step_39866 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • aux_sym_10661 (X.place l hl).aux_sym_1599
        ((X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, aux_sym_2720.aux_eq_lem_13484 h_step_52168 hz]
  have hc : AuxNs5568 ((((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, h_step_36023, hfr, h_step_4077, hprim, aux_sym_6589⟩ := aux_sym_2720.poly_alg_hom_eq_lem_15 X.F hsL h_step_12165 hc
  obtain ⟨-, -, hxr, hyr, -⟩ := aux_sym_2720.finrank_eq_lem_45 hsL h_step_12165 hc.toAuxStruct170
  have hx1 : w 1 / w 0 = C.aux_sym_10431 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.aux_sym_2797 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : auxDef_2065 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.aux_sym_10431 c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : auxDef_13601 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.aux_sym_2797 c) := by
    rw [← hy1, map_div₀]; rfl
  have h_step_33914 := hG₀.aux_sym_3472
  rw [hxL, hyL] at h_step_33914
  have h_step_46258 := (show AuxNs5568 _ _ _ from C.aux_sym_4741 c).aux_sym_3472
  rw [show auxDef_2065 (fun i => algebraMap X.K X.L (auxDef_11738 e (la c) i)) = algebraMap X.K X.L (C.aux_sym_10431 c) from
      (map_div₀ _ _ _).symm,
    show auxDef_13601 (fun i => algebraMap X.K X.L (auxDef_11738 e (la c) i)) = algebraMap X.K X.L (C.aux_sym_2797 c) from
      (map_div₀ _ _ _).symm] at h_step_46258
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.aux_sym_354).injective) (h_step_33914.aux_lem_392 h_step_46258)
  have aux_sym_8921 : (C.G c).natDegree = s.σ.auxDef_1669 := (C.aux_sym_4741 c).poly_eq_lem_2 s.σ.two_le
  rw [aux_sym_8921, hx1, hy1] at hfr
  rw [hx1, hy1] at aux_sym_6589
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (h_step_36023 j i).1, fun j i => (h_step_36023 j i).2, hfr, hx1 ▸ hprim, hy1 ▸ h_step_4077, hxr, hyr, aux_sym_6589⟩

private theorem poly_exists_lem_4 :
    ∃ (e' : Fin (aux_sym_8316 s.σ.g d) → (X.place l hl).fld_1608) (G : (X.place l hl).aux_sym_1599[X][Y]),
      C.aux_decl_898 hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, aux_sym_7719, hG, -, -⟩ := C.aux_sym_3124 l hl
  exact ⟨e', G, C.aux_sym_5199 he hl _ aux_sym_7719 hG⟩

theorem aux_sym_2840 : (C.aux_sym_288 (.inl (C.pair l).1)).AuxNs4021 l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.aux_sym_2797 (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.poly_exists_lem_4 he hl
  have aux_sym_7039 : AuxNs2547 (C.aux_sym_10431 (C.pair l).1) (C.aux_sym_2797 (C.pair l).1) (C.G (C.pair l).1) :=
    (C.aux_sym_4741 _).aux_lem_11925
  have aux_sym_8921 : (C.G (C.pair l).1).natDegree = s.σ.auxDef_1669 := (C.aux_sym_4741 _).poly_eq_lem_2 s.σ.two_le
  have hfd : (C.aux_sym_288 (.inl (C.pair l).1)).aux_sym_327 = s.σ.auxDef_1669 := aux_sym_7039.natDegree_eq.symm.trans aux_sym_8921
  refine ⟨aux_sym_7039, fun a ha => ?_, hr.isPrimitive.mem, hr.alg_hom_fld_28, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.auxDef_1669 :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.aux_sym_3871.alg_hom_coeff_iff_of_poly_lem hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, AuxNs353.aux_iff_lem_1694, map_inv₀]
    change ((X.place l hl).reduction.valuationDef (algebraMap X.K X.L (C.aux_sym_382 (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.alg_hom_fld_5, inv_one]

omit he in
private theorem of_poly_lem_231 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.AuxNs19 y) (P : F[X][Y]) : η.AuxNs19 (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem aux_mem_lem_779 :
    C.auxDef_12983 (.inl (C.pair l).1) ∈ (C.aux_sym_288 (.inl (C.pair l).1)).aux_decl_438 l := by
  obtain ⟨e', G, hr⟩ := C.poly_exists_lem_4 he hl
  have hg := C.aux_sym_2840 he hl
  refine hg.aux_lem_19938 (IsIntegral.pow (of_poly_lem_231 (Frame.aux_lem_7314 hg.aux_mem_lem_2516)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, AuxNs353.aux_iff_lem_1694]
  exact hr.alg_hom_fld_5.le

theorem aux_eq_lem_15319 (hT : AuxStruct81) (k : ℕ) : (C.aux_sym_2690 hT).aux_decl_65 (X.aux_sym_4787 k) k l = X.aux_decl_422 l hl k := by
  obtain ⟨e', G, hr⟩ := C.poly_exists_lem_4 he hl
  have hc : (C.aux_sym_2690 hT).fld_2796 l = {.inl (C.pair l).1} := by simp [aux_sym_2690, hl]
  have hd := (C.aux_ne_zero_lem_1107 (.inl (C.pair l).1)).2
  have ha : aux_sym_1376 X.F (C.aux_sym_10431 (C.pair l).1) X.x = (aux_sym_1376 X.F X.x (C.aux_sym_10431 (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have aux_sym_6589 : (X.place l hl).reduction.valuationDef
      (algebraMap X.K X.L (C.aux_sym_382 (C.pair l).1 ^ (s.σ.auxDef_1669 * k))) = 1 := by
    rw [map_pow, map_pow, hr.alg_hom_fld_5, one_pow]
  ext u
  have hμ : (C.aux_sym_288 (.inl (C.pair l).1)).triv k u =
      u / aux_sym_1376 X.F X.x (C.aux_sym_10431 (C.pair l).1) ^ k * C.aux_sym_382 (C.pair l).1 ^ (s.σ.auxDef_1669 * k) := by
    change u * (C.auxDef_12983 (.inl (C.pair l).1) * aux_sym_1376 X.F (C.aux_sym_10431 (C.pair l).1) X.x) ^ k = _
    rw [ha, auxDef_12983, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [AuxNs6782.iff_of_poly_lem_22 hc (C.aux_sym_2840 he hl) (C.aux_lem_24653 hT k)]
  change u ∈ X.aux_sym_4787 k ∧ algebraMap X.K X.L ((C.aux_sym_288 (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.AuxNs6697 X.F X.x (X.place l hl).coord k u
  rw [AuxNs353.iff_of_alg_hom_lem_7 X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, AuxNs353.aux_iff_lem_1694, map_mul, map_mul, aux_sym_6589, mul_one,
    ← AuxNs353.aux_iff_lem_1694]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end AuxNs3311

end aux_sym_5167.aux_sym_3096
