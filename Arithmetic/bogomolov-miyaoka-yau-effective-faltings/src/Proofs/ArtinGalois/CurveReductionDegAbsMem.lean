module
public import Proofs.CombinatoricsGraph.CurveReductionCoeffNatDeg

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {A : CoreArithmeticNs1746 k L} {n : ℕ}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem deg_abs_mem_lem {w : L} (hw : w ∈ matrixDef_200 A) (j : ℕ) : w ^ j ∈ matrixDef_200 ((j : ℤ) • A) := by
  induction j with
  | zero => simp [artin_galois_iff_lem_392]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact artin_galois_mem_lem_690 ih hw

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem deg_mem_lem_4 {io : Type} {e : io → L} (he : ∀ a, e a ∈ matrixDef_200 A) (d : io →₀ ℕ) :
    d.prod (fun a j => e a ^ j) ∈ matrixDef_200 ((d.degree : ℤ) • A) := by
  refine Finsupp.induction d (by simp [artin_galois_iff_lem_392]) fun a b f _ _ ih => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), map_add,
    Nat.cast_add, add_smul, Finsupp.degree_single]
  simpa using artin_galois_mem_lem_690 (deg_abs_mem_lem (he a) b) ih

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem artin_galois_le_lem_1326 {io : Type} {e : io → L} (he : ∀ a, e a ∈ matrixDef_200 A) (m : ℕ) :
    submoduleAbsDef_6 k e m ≤ matrixDef_200 ((m : ℤ) • A) := by
  rw [submoduleAbsDef_6, MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  change MvPolynomial.aeval e (MvPolynomial.monomial d 1) ∈ matrixDef_200 _
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← (hd : d.degree = m)]
  exact deg_mem_lem_4 he d

private theorem ArtinGaloisNs2528.nat_deg_eq_lem_168 {s : Fin 3 → L} {G : k[X][Y]}
    (h : ArtinGaloisNs2528 A s G) (hn : 1 ≤ G.natDegree) {m : ℕ} {w : L} (hw : w ∈ matrixDef_200 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], ArtinGaloisNs2758 (m + G.natDegree) q ∧
      w * derivNatDegDef s G = coeffNatDegSumDef_20 (m + G.natDegree) q (s 0) (s 1) (s 2) := by
  obtain ⟨q, -, hq, he⟩ := h.deriv_deg_nat_deg_lt_lem hw
  have h0 := h.toIsChart.matrix_linear_ne_zero_lem_18.1
  have hq' := hq.mono (Nat.sub_le (m + G.natDegree) 1)
  refine ⟨q, hq', ?_⟩
  rw [h.deriv_nat_deg_eq_lem_4, mul_left_comm, he, hq.coeff_nat_deg_mem_of_poly_lem_4 h0, hq'.coeff_nat_deg_mem_of_poly_lem_4 h0, ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel (by omega)]

private theorem artin_galois_exists_of_deg_lem_6 {s s' : Fin 3 → L} {G G' : k[X][Y]}
    (h : ArtinGaloisNs2528 A s G) (h' : ArtinGaloisNs2528 A s' G') (hA : A.degree = n)
    (hg : 2 * genus k L + 1 ≤ n)
    (hcov : ∀ P, ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G P ∨ ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P)
    {j m : ℕ} (hm : 2 * j * n + 1 ≤ m) {w : L} (hw : w ∈ matrixDef_200 ((m : ℤ) • A)) :
    ∃ al ∈ matrixDef_200 (((m - j * n : ℕ) : ℤ) • A), ∃ h_step_hyp_47316 ∈ matrixDef_200 (((m - j * n : ℕ) : ℤ) • A),
      w = derivNatDegDef s G ^ j * al + derivNatDegDef s' G' ^ j * h_step_hyp_47316 := by
  have deriv_coeff_nat_deg_le_lem_6 {t : Fin 3 → L} {F : k[X][Y]} (ht : ArtinGaloisNs2528 A t F) :
      F.natDegree = n ∧ derivNatDegDef t F ^ j ∈ matrixDef_200 (((j * n : ℕ) : ℤ) • A) ∧
        ∀ P, ArtinGaloisNs3078 (artinGaloisDef_278 t) (artinGaloisDef_1564 t) F P →
          ArtinGaloisNs998 (((j * n : ℕ) : ℤ) • A) (derivNatDegDef t F ^ j) P := by
    have hF : F.natDegree = n := by have := ht.coeff_nat_deg_eq_lem; omega
    refine ⟨hF, ?_, fun P hP => ?_⟩
    · have := deg_abs_mem_lem ht.nat_deg_mem_lem_4 j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
    · have := ((ht.nat_deg_iff_lem_16 P).2 hP).pow j
      rwa [smul_smul, hF, ← Nat.cast_mul] at this
  obtain ⟨-, hH, h_step_hyp_45232⟩ := deriv_coeff_nat_deg_le_lem_6 h
  obtain ⟨-, h_lt_hyp_1960, h_step_hyp_58600⟩ := deriv_coeff_nat_deg_le_lem_6 h'
  have hg' : (2 * genus k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hm' : (2 * j * n + 1 : ℤ) ≤ m := by exact_mod_cast hm
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k L : ℤ) - 1 ≤
      ((m : ℤ) • A - ((j * n : ℕ) : ℤ) • A - ((j * n : ℕ) : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    push_cast
    nlinarith
  have hD : (m : ℤ) • A - ((j * n : ℕ) : ℤ) • A = ((m - j * n : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub (by nlinarith)]
  obtain ⟨_, ⟨al, matrix_linear_ne_zero_lem_686, rfl⟩, _, ⟨h_step_hyp_47316, h_le_hyp_5280, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((artin_galois_eq_of_deg_lem_14 hH h_lt_hyp_1960 (pow_ne_zero _ h.deriv_nat_deg_ne_zero_lem)
      (pow_ne_zero _ h'.deriv_nat_deg_ne_zero_lem) (fun P => (hcov P).imp (h_step_hyp_45232 P) (h_step_hyp_58600 P)) IsPolyCoeffNatDegLePred6).le hw)
  rw [hD] at matrix_linear_ne_zero_lem_686 h_le_hyp_5280
  exact ⟨al, matrix_linear_ne_zero_lem_686, h_step_hyp_47316, h_le_hyp_5280, rfl⟩

theorem artin_galois_eq_of_deg_lem {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : ArtinGaloisNs2528 A s G)
    (h' : ArtinGaloisNs2528 A s' G') (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (hcov : ∀ P, ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G P ∨ ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P) {m : ℕ}
    (hm : 4 * n + 1 ≤ m) {w : L} (hw : w ∈ matrixDef_200 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], ArtinGaloisNs2758 (m - n) q ∧ ArtinGaloisNs2758 (m - n) q' ∧
      w = coeffNatDegSumDef_20 (m - n) q (s 0) (s 1) (s 2) * derivNatDegDef s G +
        coeffNatDegSumDef_20 (m - n) q' (s' 0) (s' 1) (s' 2) * derivNatDegDef s' G' := by
  obtain ⟨al, matrix_linear_ne_zero_lem_686, h_step_hyp_47316, h_le_hyp_5280, rfl⟩ := artin_galois_exists_of_deg_lem_6 h h' hA hg hcov (j := 2) (by omega) hw
  have hN : G.natDegree = n := by have := h.coeff_nat_deg_eq_lem; omega
  have hN' : G'.natDegree = n := by have := h'.coeff_nat_deg_eq_lem; omega
  obtain ⟨q, hq, he⟩ := h.nat_deg_eq_lem_168 (by omega) matrix_linear_ne_zero_lem_686
  obtain ⟨q', hq', matrix_linear_eq_zero_lem_1192⟩ := h'.nat_deg_eq_lem_168 (by omega) h_le_hyp_5280
  rw [hN, show m - 2 * n + n = m - n by omega] at hq he
  rw [hN', show m - 2 * n + n = m - n by omega] at hq' matrix_linear_eq_zero_lem_1192
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← matrix_linear_eq_zero_lem_1192]
  ring

theorem artin_galois_eq_of_deg_lem_16 {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : ArtinGaloisNs2528 A s G)
    (h' : ArtinGaloisNs2528 A s' G') (hA : A.degree = n) (hg : 2 * genus k L + 1 ≤ n)
    (hcov : ∀ P, ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G P ∨ ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P) {m : ℕ}
    (hm : 2 * n + 1 ≤ m) {w : L} (hw : w ∈ matrixDef_200 ((m : ℤ) • A)) :
    ∃ q q' : k[X][Y], ArtinGaloisNs2758 m q ∧ ArtinGaloisNs2758 m q' ∧
      w = coeffNatDegSumDef_20 m q (s 0) (s 1) (s 2) + coeffNatDegSumDef_20 m q' (s' 0) (s' 1) (s' 2) := by
  obtain ⟨al, matrix_linear_ne_zero_lem_686, h_step_hyp_47316, h_le_hyp_5280, rfl⟩ := artin_galois_exists_of_deg_lem_6 h h' hA hg hcov (j := 1) (by omega) hw
  have hN : G.natDegree = n := by have := h.coeff_nat_deg_eq_lem; omega
  have hN' : G'.natDegree = n := by have := h'.coeff_nat_deg_eq_lem; omega
  obtain ⟨q, hq, he⟩ := h.nat_deg_eq_lem_168 (by omega) matrix_linear_ne_zero_lem_686
  obtain ⟨q', hq', matrix_linear_eq_zero_lem_1192⟩ := h'.nat_deg_eq_lem_168 (by omega) h_le_hyp_5280
  rw [hN, show m - 1 * n + n = m by omega] at hq he
  rw [hN', show m - 1 * n + n = m by omega] at hq' matrix_linear_eq_zero_lem_1192
  refine ⟨q, q', hq, hq', ?_⟩
  rw [← he, ← matrix_linear_eq_zero_lem_1192]
  ring

theorem artin_galois_eq_of_submodule_deg_lem {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus k L + 1 ≤ n) (hc : ArtinGaloisNs1268 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = matrixDef_200 A) {m : ℕ} (hm : 2 * n + 1 ≤ m) :
    submoduleAbsDef_6 k e m = matrixDef_200 ((m : ℤ) • A) := by
  have matrix_linear_eq_zero_lem_1192 : ∀ a, e a ∈ matrixDef_200 A := fun a => by
    rw [← he]
    exact Submodule.subset_span ⟨a, rfl⟩
  refine le_antisymm (artin_galois_le_lem_1326 matrix_linear_eq_zero_lem_1192 m) fun w hw => ?_
  obtain ⟨la, la', G, G', h, h', -, -, hcov⟩ := combinatorics_graph_exists_of_submodule_deg_lem_2 (e := e) hA hg hc le_rfl he
  obtain ⟨q, q', -, -, rfl⟩ := artin_galois_eq_of_deg_lem_16 h h' hA hg hcov hm hw
  have hmem (la : Fin 3 → io → Fin (8 * n ^ 4 + 1)) (i : Fin 3) :
      artinGaloisDef_1340 e la i ∈ submoduleAbsDef_6 k e 1 := by
    rw [mvpoly_poly_submodule_mem_lem_16]
    exact submodule_mem_lem_32 e (la i)
  exact add_mem (artin_galois_mem_lem_886 (hmem la 0) (hmem la 1) (hmem la 2) m q)
    (artin_galois_mem_lem_886 (hmem la' 0) (hmem la' 1) (hmem la' 2) m q')

theorem artin_galois_exists_of_submodule_deg_lem {io : Type} [Fintype io] {e : io → L} (hA : A.degree = n)
    (hg : 2 * genus k L + 1 ≤ n) (hc : ArtinGaloisNs1268 k (8 * n ^ 4))
    (he : Submodule.span k (Set.range e) = matrixDef_200 A) {u v N : ℕ} {U V : L}
    (hU : U ∈ matrixDef_200 ((u : ℤ) • A)) (hV : V ∈ matrixDef_200 ((v : ℤ) • A)) (h_le_hyp_6554 : U ≠ 0) (hV0 : V ≠ 0)
    (h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 ((u : ℤ) • A) U P ∨ ArtinGaloisNs998 ((v : ℤ) • A) V P)
    (hN : u + v + 2 * n + 1 ≤ N) {w : L} (hw : w ∈ matrixDef_200 ((N : ℤ) • A)) :
    ∃ b ∈ submoduleAbsDef_6 k e (N - u), ∃ b' ∈ submoduleAbsDef_6 k e (N - v), w = b * U + b' * V := by
  have hg' : (2 * genus k L + 1 : ℤ) ≤ n := by exact_mod_cast hg
  have hN' : (u + v + 2 * n + 1 : ℤ) ≤ N := by exact_mod_cast hN
  have IsPolyCoeffNatDegLePred6 : 2 * (genus k L : ℤ) - 1 ≤ ((N : ℤ) • A - (u : ℤ) • A - (v : ℤ) • A).degree := by
    simp only [map_sub, map_zsmul, hA, smul_eq_mul]
    nlinarith
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨b', hb', rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 ((artin_galois_eq_of_deg_lem_14 hU hV h_le_hyp_6554 hV0 h_supp_mem_hyp_54 IsPolyCoeffNatDegLePred6).le hw)
  have hsub (t : ℕ) (ht : t ≤ N) : (N : ℤ) • A - (t : ℤ) • A = ((N - t : ℕ) : ℤ) • A := by
    rw [← sub_smul, Nat.cast_sub ht]
  rw [hsub u (by omega)] at hb
  rw [hsub v (by omega)] at hb'
  refine ⟨b, ?_, b', ?_, by simp only [LinearMap.mulLeft_apply]; ring⟩
  · rwa [artin_galois_eq_of_submodule_deg_lem hA hg hc he (by omega)]
  · rwa [artin_galois_eq_of_submodule_deg_lem hA hg hc he (by omega)]

end Arithmetic2.CurveReduction
