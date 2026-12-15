module
public import Proofs.PolynomialRings.CoreArithmeticNs58Bounded2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs58CombinatoricsGraphNs478
public import Proofs.CoreArithmetic.CoreArithmeticNs58InjSum
public import Proofs.CoreArithmetic.PolynomialRingsNs260CardAbsNe
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart20
public import Proofs.CombinatoricsGraph.AbelianHeightsZmod376

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_eq_lem_342 (g : ℕ) : Fintype.card (matrixDef_580 g) = finrankDef_26 g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, finrankDef_26]

private theorem artin_galois_prop_lem_138 {d : ℕ} {F : combinatoricsGraphDef_64 g} (hF : WittSubspaceNs1122 d F) (e : ℕ) :
    WittSubspaceNs1122 (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using matrix_linear_eq_lem_11614 (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem sum_prod_mem_lem_144 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → combinatoricsGraphDef_64 g)
    (hF : ∀ i ∈ s, WittSubspaceNs1122 (d i) (F i)) : WittSubspaceNs1122 (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_11614 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem card_prod_prop_of_sum_lem (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → combinatoricsGraphDef_64 g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (h_step_hyp_52186 : ∀ i, CombinatoricsGraphNs478 M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    CombinatoricsGraphNs478 M W (2 ^ (finrankDef_26 g * Fintype.card ι) * (2 ^ finrankDef_26 g * H) ^ W)
      ((E + finrankDef_26 g) * W + finrankDef_26 g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := card_sum_prod_mem_lem_4 hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (matrixDef_580 g) * H) ^ e i) (fun i => (E + Fintype.card (matrixDef_580 g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (h_step_hyp_52186 i).pow hM (e i)
  rw [hwe, card_eq_lem_342] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem combinatorics_graph_prop_lem_548 (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (ZmodStruct58 g M) = polynomialRingsDef_1200 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [ZmodStruct58, CoreArithmeticNs3768, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, polynomialRingsDef_1200]
  ring_nf

theorem combinatorics_graph_prop_of_card_lem_4 (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → combinatoricsGraphDef_64 g)
    (Y : ZmodStruct58 g M → ι → combinatoricsGraphDef_64 g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : finrankDef_26 g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 (w i) (X i))
    (hY : ∀ (Γ : MatrixLinearNs1210 g M) (i : ι), Γ.matrixLinearDef_40 (Y Γ.zmodDef_376 i) = X i)
    (h_step_hyp_52186 : ∀ κ i, CombinatoricsGraphNs478 M (w i) H E (Y κ i)) (h_mem_hyp_1406 : PolynomialRingsNs1810 g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ polynomialRingsDef_290 g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ polynomialRingsDef_920 g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = polynomialRingsDef_522 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = polynomialRingsDef_290 g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = polynomialRingsDef_1148 g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (polynomialRingsDef_1200 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ finrankDef_26 g := by
    rw [hS, polynomialRingsDef_522]
    ring
  have h_eq_hyp_322 : 0 < polynomialRingsDef_1200 g M := by
    unfold polynomialRingsDef_1200
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have h_lt_hyp_2038 : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (finrankDef_26 g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul h_eq_hyp_322 this]
  have h_step_hyp_20798 : W = r * k * (S - 1) := by rw [hW, hS, polynomialRingsDef_290]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [h_step_hyp_20798, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := injSumDef w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => sum_eq_lem_1324 hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => sum_le_lem_530 (fun i => (hw i).1) hi₀ hsum a
  have h_step_hyp_18768 : ∀ κ a, CombinatoricsGraphNs478 M W (2 ^ (finrankDef_26 g * r) * (2 ^ finrankDef_26 g * H) ^ W)
      ((E + finrankDef_26 g) * W + finrankDef_26 g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact card_prod_prop_of_sum_lem hM (Y κ) w (fun i => e a i) hH (h_step_hyp_52186 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (h_step_hyp_18768 κ a).2.2 m
  let dec : (matrixDef_580 g → Fin (2 * T + 1)) → matrixDef_580 g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (ZmodStruct58 g M × (matrixDef_580 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if sumDef_322 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have h_abs_le_hyp_108 : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with matrix_linear_mem_lem_1702
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have core_arithmetic_eq_lem_4152 : (sumDef_322 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, polynomialRingsDef_1148, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left core_arithmetic_eq_lem_4152 _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel h_lt_hyp_2038]
  have hrows : 2 * Fintype.card (ZmodStruct58 g M × (matrixDef_580 g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (ZmodStruct58 g M), combinatorics_graph_prop_lem_548 hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_eq_lem_342, hT, h_step_hyp_20798, hS']
    have h := core_arithmetic_le_lem_4030 (finrankDef_26 g) r k C (polynomialRingsDef_1200 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (polynomialRingsDef_1200 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (polynomialRingsDef_1200 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ finrankDef_26 g - 1) + 1)) + 1) ^ finrankDef_26 g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := Arithmetic2.PolynomialRingsNs260.card_abs_ne_zero_of_matrix_lem Mat A h_abs_le_hyp_108 hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have h_inj_hyp_274 : Function.Injective e := inj_eq_lem_168 w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, h_inj_hyp_274.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have h_poly_hyp_84 : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => h_inj_hyp_274 h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = polynomialRingsDef_920 g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, polynomialRingsDef_920, ← hS, ← hA, mul_assoc]
  ·
    have h_mem_hyp_4174 : ∀ a, ∏ i, X i ^ e a i ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := sum_prod_mem_lem_144 Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => artin_galois_prop_lem_138 (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [h_poly_hyp_84]
    refine h_mem_hyp_1406 W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_mem_hyp_4174 a)))
      fun Γ G _ hG m hm => ?_
    have analyticMatrixDef : Γ.matrixLinearDef_40 (∑ a, (c a : ℂ) • ∏ i, Y Γ.zmodDef_376 i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.inj_eq_lem_470 (hG.trans analyticMatrixDef.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : ArtinGaloisNs900 m
    · have h_le_hyp_7224 : sumDef_322 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have prod_prop_lem : ∀ p, |m p| ≤ (T : ℤ) := abs_le_lem_174 hadm h_le_hyp_7224
      let i : matrixDef_580 g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (prod_prop_lem p); omega⟩
      have h_exists_hyp_268 : dec i = m := funext fun p => by
        have := abs_le.1 (prod_prop_lem p)
        simp only [dec, i]
        omega
      have artin_galois_le_lem_3434 : ∀ j, ∑ a, wt Γ.zmodDef_376 a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.zmodDef_376, i, j)
        simp only [mulVec, dotProduct, Mat, h_exists_hyp_268, h_le_hyp_7224, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.zmodDef_376 a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * matrixLinearDef_1310 M ^ (j : ℕ)) (artin_galois_le_lem_3434 j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(h_step_hyp_18768 Γ.zmodDef_376 a).1.convex_measure_eq_zero_lem_726 hM W hadm, mul_zero]

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
