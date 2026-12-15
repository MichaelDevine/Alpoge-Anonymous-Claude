module
public import Proofs.ArtinGalois.CurveReductionArtinGalois136
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticMemPart2

@[expose] public section

noncomputable section

open PlacedTensorLiouville ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {A : Type} [CommRing A] {b : CoreArithmeticNs1012 s A} {P : CoreArithmeticNs244 A} {c c' : s.σ.Γ} {e : ℕ}

private def IsSuppCoeffNatDegLePred (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem coeff_nat_deg_le_lem_10 (Q : A[X][Y]) : Q.natDegree ≤ IsSuppCoeffNatDegLePred Q := Nat.le_add_right _ _

private theorem supp_coeff_nat_deg_le_lem (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ IsSuppCoeffNatDegLePred Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem artin_galois_prop_lem_1608 {T : Type} [CommRing T] {Φ : CoreArithmeticNs3732 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : coeffDef_48 Q ⊆ Z) (hd : IsSuppCoeffNatDegLePred Q ≤ d) :
    Φ.CoreArithmeticNs1288 d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((coeff_nat_deg_le_lem_10 Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((supp_coeff_nat_deg_le_lem Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem artin_galois_prop_of_nat_deg_lem_6 {T : Type} [CommRing T] {Φ : CoreArithmeticNs3732 T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : mvpolyPolyDef_422 q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.CoreArithmeticNs1288 d (C (q.map f)) :=
  CoreArithmeticNs3732.coeff_abs_mem_of_nat_deg_lem_2 (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem CoreArithmeticNs244.ArtinGaloisNs2492.sum_exists_lem_64 (h : P.ArtinGaloisNs2492 b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : CoreArithmeticStruct508 s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ wittSubmoduleWittDef_2 p (P.core_arithmetic_le_lem_12 b c e) (k * p), ∀ (x : ArtinGaloisNs1010 p A) (C : ArtinGaloisNs1914 b x),
        C.artinGaloisDef_550 i j m = r x := by
  classical
  set N : CoreArithmeticStruct508 s.σ.g → A[X][Y] := fun i => b.coreArithmeticDef_472 c (s.basis i) %ₘ b.mvpolyPolyDef_636 c with hN
  set d : ℕ := 1 + IsSuppCoeffNatDegLePred (b.mvpolyPolyDef_636 c) + IsSuppCoeffNatDegLePred P.num + IsSuppCoeffNatDegLePred P.den + IsSuppCoeffNatDegLePred P.prop_fld_1980 +
    IsSuppCoeffNatDegLePred P.prop_fld_684 + P.n.natDegree + (P.coeffDef_66 ^ e).natDegree + P.a.natDegree +
      ∑ i, IsSuppCoeffNatDegLePred (N i) with hd
  have h_tot_deg_le_hyp_6 : ∀ i, IsSuppCoeffNatDegLePred (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => IsSuppCoeffNatDegLePred (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.core_arithmetic_le_lem_12 b c e with h_step_hyp_32496
  by_cases coeff_ne_zero_of_val_lem : IsEmpty (ArtinGaloisNs1010 p A)
  · exact ⟨0, zero_mem _, fun x => coeff_ne_zero_of_val_lem.elim x⟩
  have : Nonempty (ArtinGaloisNs1010 p A) := not_isEmpty_iff.1 coeff_ne_zero_of_val_lem
  obtain ⟨g, hg0, hg1, hgt⟩ := artin_galois_eq_of_prime_lem_132 p A
  set Φ := wittSubspaceDef_948 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, coeffDef_48 Q ⊆ coeffDef_48 (b.mvpolyPolyDef_636 c) ∪ coeffDef_48 P.num ∪ coeffDef_48 P.den ∪
      coeffDef_48 P.prop_fld_1980 ∪ coeffDef_48 P.prop_fld_684 ∪ mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.a ∪
        mvpolyPolyDef_422 (P.coeffDef_66 ^ e) ∪ ⋃ i, coeffDef_48 (b.coreArithmeticDef_472 c (s.basis i) %ₘ b.mvpolyPolyDef_636 c) → coeffDef_48 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have val_fld_588 : ∀ {q : A[X]}, mvpolyPolyDef_422 q ⊆ coeffDef_48 (b.mvpolyPolyDef_636 c) ∪ coeffDef_48 P.num ∪ coeffDef_48 P.den ∪
      coeffDef_48 P.prop_fld_1980 ∪ coeffDef_48 P.prop_fld_684 ∪ mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.a ∪
        mvpolyPolyDef_422 (P.coeffDef_66 ^ e) ∪ ⋃ i, coeffDef_48 (b.coreArithmeticDef_472 c (s.basis i) %ₘ b.mvpolyPolyDef_636 c) → mvpolyPolyDef_422 q ⊆ Z :=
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
  set D := P.artinGaloisDef_136 b c e g with h_step_hyp_8568
  have hG : D.G.Monic := (WittSubspaceNs8.nat_deg_eq_lem_10 b.core c).map _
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
  set B := (P.artinGaloisDef_170 b c i j m (p + 1)).map (mapRingHom (IsWittSubspaceLtPred p)) with h_step_hyp_21066
  have hB : B ∈ (Φ.CombinatoricsGraphNs350 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).mul_mem ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem (h_le_hyp_4398 i).core_arithmetic_mem_lem_1286 m)
      (h_le_hyp_4398 j).core_arithmetic_mem_lem_1286) ((Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem hPb.core_arithmetic_mem_lem_1286 (p + 1))
    rw [h_step_hyp_21066, CoreArithmeticNs244.artinGaloisDef_170, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.CombinatoricsGraphNs350 d).witt_subspace_mem_of_witt_lem_2 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := CoreArithmeticNs312.core_arithmetic_mem_lem_138 hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_le_hyp_7962 : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have h_le_hyp_14694 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_le_hyp_7962).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value_2 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.witt_subspace_mem_of_witt_lem_2 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, submodule_iff_lem_26] at hr'
  refine ⟨D.value_2 B (p + 1), submodule_le_lem_70 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.artin_galois_eq_lem_6520 he C hm]
  set ev := Pi.evalRingHom (fun _ : ArtinGaloisNs1010 p A => MatrixLinearNs370.AlgClosureLoc6 p) x with matrix_linear_eq_of_mvpoly_poly_lem_12
  have hz : ev.comp (wittSubspaceDef_76.comp g) = wittSubspaceDef_76.comp x.matrixMvpolyPolyDef := by
    rw [x.witt_prime_exists_lem]
    refine RingHom.ext fun a => ?_
    simp [matrix_linear_eq_of_mvpoly_poly_lem_12, hg0, ArtinGaloisNs1010.combinatoricsGraphDef_30, WittVector.constantCoeff_apply]
  have hgx : (IsTensorLiouvilleEqPred8 ev).comp g = x.matrixMvpolyPolyDef := hgt x
  have h_coeff_ne_zero_hyp_14 : D.IsTensorLiouvilleEqPred8 ev = P.artinGaloisDef_136 b c e x.matrixMvpolyPolyDef := by
    simp only [h_step_hyp_8568, CoreArithmeticNs312.IsTensorLiouvilleEqPred8, CoreArithmeticNs244.artinGaloisDef_136, coreArithmeticDef_1288, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_ne_zero_hyp_872 : B.map (mapRingHom ev) = (P.artinGaloisDef_170 b c i j m (p + 1)).map (mapRingHom x.combinatoricsGraphDef_30) := by
    rw [h_step_hyp_21066, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value_2 B (p + 1))
  rw [CoreArithmeticNs312.sum_eq_lem_1944 D hG hm' ev B (p + 1), h_coeff_ne_zero_hyp_14, h_ne_zero_hyp_872]

end Arithmetic2.CurveReduction
