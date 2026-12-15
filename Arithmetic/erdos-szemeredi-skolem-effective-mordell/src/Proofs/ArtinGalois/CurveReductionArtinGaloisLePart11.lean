module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.ArtinGalois.CurveReductionSuppCoeffNat
import all Proofs.ArtinGalois.CurveReductionSuppCoeffNat

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs Arithmetic2.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {A : Type} [CommRing A] {u : CoreArithmeticNs1012 s A} {P : CoreArithmeticNs244 A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

private theorem artin_galois_le_lem_2862 {l : ℕ} {Q : A[X][Y]} (hQ : (coreArithmeticDef_2662 A).CombinatoricsGraphNs350.size Q ≤ G^[l] b) :
    IsSuppCoeffNatDegLePred Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (coreArithmeticDef_2662 A).witt_subspace_eq_of_mvpoly_poly_lem.nat_deg_abs_le_lem_2 hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (coreArithmeticDef_2662 A).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hQ k
    rwa [nat_deg_le_lem_46] at this
  exact hG.log_le_lem_14 (i := l + 1) (hG.up h1 (by omega)) h2

theorem CoreArithmeticNs244.ArtinGaloisNs2492.prime_exists_lem_20 (h : P.ArtinGaloisNs2492 u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (hu : u.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) (hP : P.CoreArithmeticNs3446 (coreArithmeticDef_2662 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : CoreArithmeticStruct508 s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ wittSubmoduleWittDef_2 p (P.core_arithmetic_le_lem_12 u c e) (k * p), ∀ (x : ArtinGaloisNs1010 p A) (C : ArtinGaloisNs1914 u x),
        C.artinGaloisDef_550 j j' m = r x := by
  classical
  set N : CoreArithmeticStruct508 s.σ.g → A[X][Y] := fun j => u.coreArithmeticDef_472 c (s.basis j) %ₘ u.mvpolyPolyDef_636 c with hN
  have hE := hu.core_arithmetic_le_lem_858 hG hs c
  have h_tot_deg_le_hyp_6 : ∀ j, IsSuppCoeffNatDegLePred (N j) ≤ G^[i + 20] b := fun j =>
    artin_galois_le_lem_2862 hG ((coreArithmeticDef_2662 A).witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (hu.core_arithmetic_le_lem_1674 hG hs c (s.basis j)) hE)
  have h_tot_deg_le_hyp_34 : IsSuppCoeffNatDegLePred (u.mvpolyPolyDef_636 c) ≤ G^[i + 20] b := hG.up (artin_galois_le_lem_2862 hG hE) (by omega)
  have hnum : IsSuppCoeffNatDegLePred P.num ≤ G^[i + 20] b := hG.up (artin_galois_le_lem_2862 hG hP.num) (by omega)
  have hden : IsSuppCoeffNatDegLePred P.den ≤ G^[i + 20] b := hG.up (artin_galois_le_lem_2862 hG hP.den) (by omega)
  have hpc : IsSuppCoeffNatDegLePred P.prop_fld_1980 ≤ G^[i + 20] b := hG.up (artin_galois_le_lem_2862 hG hP.prop_fld_1980) (by omega)
  have hwc : IsSuppCoeffNatDegLePred P.prop_fld_684 ≤ G^[i + 20] b :=
    hG.up (artin_galois_le_lem_2862 hG hP.prop_fld_684) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [nat_deg_le_lem_46] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [nat_deg_le_lem_46] at this
    exact hG.up this (by omega)
  have hpn : (P.coeffDef_66 ^ e).natDegree ≤ G^[i + 20] b := by
    have := (coreArithmeticDef_2662 A).witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (hP.core_arithmetic_le_lem_282 hG) (hG.up he (by omega))
    rw [nat_deg_le_lem_46] at this
    exact hG.up this (by omega)
  have core_arithmetic_eq_lem_3242 : 1 ≤ G^[i + 20] b := hG.matrix_linear_le_lem_14
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.combinatorics_graph_le_lem_26 le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.tensor_liouville_le_lem_8 h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.tensor_liouville_le_lem_8 (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.tensor_liouville_le_lem_8 (i := i + 23) (hG.combinatorics_graph_le_lem_30 (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.combinatorics_graph_le_lem_26 h4) (by omega)
  generalize G^[i + 20] b = d at h_tot_deg_le_hyp_6 h_tot_deg_le_hyp_34 hnum hden hpc hwc hn ha hpn core_arithmetic_eq_lem_3242 hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.core_arithmetic_le_lem_12 u c e with h_step_hyp_32496
  by_cases coeff_ne_zero_of_val_lem : IsEmpty (ArtinGaloisNs1010 p A)
  · exact ⟨0, zero_mem _, fun x => coeff_ne_zero_of_val_lem.elim x⟩
  have : Nonempty (ArtinGaloisNs1010 p A) := not_isEmpty_iff.1 coeff_ne_zero_of_val_lem
  obtain ⟨g, hg0, hg1, hgt⟩ := artin_galois_eq_of_prime_lem_132 p A
  set Φ := wittSubspaceDef_948 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, coeffDef_48 Q ⊆ coeffDef_48 (u.mvpolyPolyDef_636 c) ∪ coeffDef_48 P.num ∪ coeffDef_48 P.den ∪
      coeffDef_48 P.prop_fld_1980 ∪ coeffDef_48 P.prop_fld_684 ∪ mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.a ∪
        mvpolyPolyDef_422 (P.coeffDef_66 ^ e) ∪ ⋃ i, coeffDef_48 (u.coreArithmeticDef_472 c (s.basis i) %ₘ u.mvpolyPolyDef_636 c) → coeffDef_48 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have val_fld_588 : ∀ {q : A[X]}, mvpolyPolyDef_422 q ⊆ coeffDef_48 (u.mvpolyPolyDef_636 c) ∪ coeffDef_48 P.num ∪ coeffDef_48 P.den ∪
      coeffDef_48 P.prop_fld_1980 ∪ coeffDef_48 P.prop_fld_684 ∪ mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.a ∪
        mvpolyPolyDef_422 (P.coeffDef_66 ^ e) ∪ ⋃ i, coeffDef_48 (u.coreArithmeticDef_472 c (s.basis i) %ₘ u.mvpolyPolyDef_636 c) → mvpolyPolyDef_422 q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have h_diff_hyp : ∀ a ∈ Z, IsWittSubspaceLtPred p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, submodule_iff_lem_26]
    exact submodule_le_lem_70 subset_rfl (by omega) (submodule_mem_lem_422 ha)
  have hZc : ∀ a ∈ Z, (wittSubspaceDef_76.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact h_diff_hyp a ha
  have h_eq_hyp_1896 : ∀ a ∈ Z, g a ∈ (Φ.primeDef_188 p).F d 0 := fun a ha => by
    refine CoreArithmeticNs3732.core_arithmetic_iff_lem_900.2 ⟨by rw [hg0]; exact h_diff_hyp a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, submodule_iff_lem_26]
    exact submodule_le_lem_70 subset_rfl (by nlinarith) (submodule_mem_lem_48 ha)
  set D := P.artinGaloisDef_136 u c e g with h_step_hyp_8568
  have h_measurable_hyp_90 : D.G.Monic := (WittSubspaceNs8.nat_deg_eq_lem_10 u.core c).map _
  have hm' : D.m.Monic := (h.detDef_34.coeff_le_lem_2.pow e).map _
  have hD : D.CoreArithmeticNs1288 Φ d := by
    refine ⟨artin_galois_prop_lem_1608 h_eq_hyp_1896 (hZ2 ?_) (by omega), artin_galois_prop_lem_1608 h_eq_hyp_1896 (hZ2 ?_) (by omega),
      artin_galois_prop_lem_1608 h_eq_hyp_1896 (hZ2 ?_) (by omega), artin_galois_prop_of_nat_deg_lem_6 hZc (val_fld_588 ?_) (by omega),
      artin_galois_prop_of_nat_deg_lem_6 hZc (val_fld_588 ?_) (by omega), artin_galois_prop_of_nat_deg_lem_6 hZc (val_fld_588 ?_) (by omega),
      artin_galois_prop_lem_1608 hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have h_le_hyp_4398 : ∀ i, Φ.CoreArithmeticNs1288 d ((N i).map (mapRingHom (IsWittSubspaceLtPred p))) := fun i =>
    artin_galois_prop_lem_1608 h_diff_hyp (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (h_tot_deg_le_hyp_6 i)
  have hPb : Φ.CoreArithmeticNs1288 d (P.prop_fld_1980.map (mapRingHom (IsWittSubspaceLtPred p))) :=
    artin_galois_prop_lem_1608 h_diff_hyp (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.artinGaloisDef_170 u c j j' m (p + 1)).map (mapRingHom (IsWittSubspaceLtPred p)) with h_step_hyp_21066
  have hB : B ∈ (Φ.CombinatoricsGraphNs350 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem (h_le_hyp_4398 j).core_arithmetic_mem_lem_1286 m)
      (h_le_hyp_4398 j').core_arithmetic_mem_lem_1286) ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem hPb.core_arithmetic_mem_lem_1286 (p + 1))
    rw [h_step_hyp_21066, CoreArithmeticNs244.artinGaloisDef_170, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := CoreArithmeticNs312.core_arithmetic_mem_lem_138 hD h_measurable_hyp_90 hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_le_hyp_7962 : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have h_le_hyp_14694 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_le_hyp_7962).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value_2 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.witt_subspace_mem_of_witt_lem_2 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, submodule_iff_lem_26] at hr'
  refine ⟨D.value_2 B (p + 1), submodule_le_lem_70 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.artin_galois_eq_lem_6520 he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : ArtinGaloisNs1010 p A => MatrixLinearNs370.AlgClosureLoc6 p) x with matrix_linear_eq_of_mvpoly_poly_lem_12
  have hz : ev.comp (wittSubspaceDef_76.comp g) = wittSubspaceDef_76.comp x.matrixMvpolyPolyDef := by
    rw [x.witt_prime_exists_lem]
    refine RingHom.ext fun a => ?_
    simp [matrix_linear_eq_of_mvpoly_poly_lem_12, hg0, ArtinGaloisNs1010.combinatoricsGraphDef_30, WittVector.constantCoeff_apply]
  have hgx : (IsTensorLiouvilleEqPred8 ev).comp g = x.matrixMvpolyPolyDef := hgt x
  have h_coeff_ne_zero_hyp_14 : D.IsTensorLiouvilleEqPred8 ev = P.artinGaloisDef_136 u c e x.matrixMvpolyPolyDef := by
    simp only [h_step_hyp_8568, CoreArithmeticNs312.IsTensorLiouvilleEqPred8, CoreArithmeticNs244.artinGaloisDef_136, coreArithmeticDef_1288, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_ne_zero_hyp_872 : B.map (mapRingHom ev) = (P.artinGaloisDef_170 u c j j' m (p + 1)).map (mapRingHom x.combinatoricsGraphDef_30) := by
    rw [h_step_hyp_21066, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value_2 B (p + 1))
  rw [CoreArithmeticNs312.sum_eq_lem_1944 D h_measurable_hyp_90 hm' ev B (p + 1), h_coeff_ne_zero_hyp_14, h_ne_zero_hyp_872]

end Arithmetic2.CurveReduction
