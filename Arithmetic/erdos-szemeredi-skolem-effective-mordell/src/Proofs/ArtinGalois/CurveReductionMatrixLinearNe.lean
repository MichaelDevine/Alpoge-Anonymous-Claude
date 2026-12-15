module
public import Proofs.ArtinGalois.CurveReductionDerivDegNat
public import Proofs.ArtinGalois.CurveReductionDegEq80

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {A : CoreArithmeticNs1746 k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem IsChart.matrix_linear_ne_zero_lem_18 (h : IsChart A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [artinGaloisDef_278, e, isAlgebraic_zero]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_eq_lem_844 (D : CoreArithmeticNs1746 k L) (P : CoreArithmeticNs226 k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_eq_lem_8826 {D : CoreArithmeticNs1746 k L} {s₀ : L} {P : CoreArithmeticNs226 k L} (h : ArtinGaloisNs998 D s₀ P) :
    P.nat_deg_exists_lem s₀ = -D P := by
  rw [CoreArithmeticNs226.nat_deg_exists_lem, h, WithZero.log_exp]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_prop_lem_228 {D : CoreArithmeticNs1746 k L} {s₀ : L} {P : CoreArithmeticNs226 k L} (hs : s₀ ≠ 0)
    (h : P.nat_deg_exists_lem s₀ = -D P) : ArtinGaloisNs998 D s₀ P := by
  rw [ArtinGaloisNs998, P.sum_eq_zero_lem_206 hs, h, neg_neg]

private theorem artin_galois_eq_lem_3482 {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    val_iff_lem_160 k (s₁ / s₀ ^ m) = val_iff_lem_160 k s₁ - (m : ℤ) • val_iff_lem_160 k s₀ := by
  rw [div_eq_mul_inv, witt_subspace_ne_zero_lem_262 h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    artin_galois_iff_lem_230, neg_smul, sub_eq_add_neg]

theorem artin_galois_eq_lem_2500 {s₀ s₁ : L} (h₀ : s₀ ∈ matrixDef_200 A) (h₁ : s₁ ∈ matrixDef_200 A) (h_nonempty_hyp_30 : s₀ ≠ 0) (h_eq_hyp_6080 : s₁ ≠ 0)
    (h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 A s₀ P ∨ ArtinGaloisNs998 A s₁ P) : (val_iff_lem_160 k (s₁ / s₀))⁻ = val_iff_lem_160 k s₀ + A := by
  ext P
  have e := artin_galois_eq_lem_3482 (k := k) h_nonempty_hyp_30 h_eq_hyp_6080 1
  rw [pow_one] at e
  have a := (artin_galois_iff_lem_798 h_nonempty_hyp_30).1 h₀ P
  have b := (artin_galois_iff_lem_798 h_eq_hyp_6080).1 h₁ P
  rw [artin_galois_eq_lem_844, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, supp_eq_lem_4,
    supp_eq_lem_4]
  rcases h_supp_mem_hyp_54 P with c | c <;> have := artin_galois_eq_lem_8826 c <;> simp <;> omega

theorem IsChart.combinatorics_graph_eq_lem_4602 (h : IsChart A s) : (val_iff_lem_160 k (artinGaloisDef_278 s))⁻ = val_iff_lem_160 k (s 0) + A :=
  artin_galois_eq_lem_2500 (h.mem 0) (h.mem 1) h.matrix_linear_ne_zero_lem_18.1 h.matrix_linear_ne_zero_lem_18.2 h.free

theorem IsChart.finrank_matrix_eq_lem (h : IsChart A s) : (finrank k⟮artinGaloisDef_278 s⟯ L : ℤ) = A.degree := by
  rw [← finrank_deg_eq_lem_2 h.transcendental, h.combinatorics_graph_eq_lem_4602, map_add, deriv_deg_le_of_mvpoly_poly_lem, zero_add]

theorem IsChart.artin_galois_iff_lem_610 (h : IsChart A s) (P : CoreArithmeticNs226 k L) :
    P.1 (artinGaloisDef_278 s) ≤ 1 ↔ ArtinGaloisNs998 A (s 0) P := by
  have e := congrArg (· P) h.combinatorics_graph_eq_lem_4602
  simp only [artin_galois_eq_lem_844, Finsupp.add_apply, supp_eq_lem_4] at e
  rw [← CoreArithmeticNs226.val_eq_zero_lem_16]
  constructor
  · intro hx
    exact artin_galois_prop_lem_228 h.matrix_linear_ne_zero_lem_18.1 (by omega)
  · intro hx
    have := artin_galois_eq_lem_8826 hx
    omega

theorem IsChart.matrix_linear_iff_lem_174 (h : IsChart A s) (m : ℕ) (w : L) :
    w ∈ matrixDef_200 ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ matrixDef_200 ((m : ℤ) • (val_iff_lem_160 k (artinGaloisDef_278 s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [artin_galois_iff_lem_658 hw, artin_galois_iff_lem_658 (div_ne_zero hw (pow_ne_zero _ h.matrix_linear_ne_zero_lem_18.1)),
    artin_galois_eq_lem_3482 h.matrix_linear_ne_zero_lem_18.1 hw, h.combinatorics_graph_eq_lem_4602, smul_add]
  abel_nf

theorem IsChart.deg_exists_lem_8 (h : IsChart A s) : artinGaloisDef_1564 s ∈ matrixDef_200 (val_iff_lem_160 k (artinGaloisDef_278 s))⁻ := by
  simpa [artinGaloisDef_1564] using (h.matrix_linear_iff_lem_174 1 (s 2)).1 (by simpa using h.mem 2)

theorem IsChart.artin_galois_exists_of_deg_lem_8 (h : IsChart A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, ArtinGaloisNs2528 A s G := by
  have hsep : IsDerivCoeffExistsPred2 k (artinGaloisDef_278 s) := artin_galois_prop_of_finrank_lem_14 h.transcendental
    h.artin_galois_eq_lem_5068 (by rwa [← Int.cast_natCast, h.finrank_matrix_eq_lem])
  obtain ⟨G, hG, hd⟩ := nat_deg_prop_lem_12 hsep h.artin_galois_eq_lem_5068 h.deg_exists_lem_8
  exact ⟨G, h, hG, hd, hsep⟩

theorem ArtinGaloisNs2528.coeff_nat_deg_eq_lem (h : ArtinGaloisNs2528 A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.CombinatoricsGraphNs350.natDegree_eq, h.finrank_matrix_eq_lem]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs2528.deriv_nat_deg_ne_zero_lem (h : ArtinGaloisNs2528 A s G) : derivNatDegDef s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.matrix_linear_ne_zero_lem_18.1) (h.CombinatoricsGraphNs350.deriv_iff_lem_8.2 h.IsMvpolyPolyExistsPred114)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs2528.deriv_nat_deg_eq_lem_4 (h : ArtinGaloisNs2528 A s G) :
    derivNatDegDef s G = s 0 * coeffNatDegSumDef_20 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.nat_deg_fld_2.mvpoly_poly_deriv_mem_lem.coeff_nat_deg_mem_of_poly_lem_4 h.matrix_linear_ne_zero_lem_18.1, derivNatDegDef, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.CombinatoricsGraphNs350.nat_deg_lt_lem]
  rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem abs_mem_lem_72 {u : L} (hu : u ∈ matrixDef_200 A) (i : ℕ) : u ^ i ∈ matrixDef_200 ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using artin_galois_iff_lem_392.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using artin_galois_mem_lem_690 ih hu

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem artin_galois_mem_lem_774 {w u v : L} (hw : w ∈ matrixDef_200 A) (hu : u ∈ matrixDef_200 A) (core_arithmetic_eq_lem_15176 : v ∈ matrixDef_200 A) (d : ℕ)
    (q : k[X][Y]) : coeffNatDegSumDef_20 d q w u v ∈ matrixDef_200 ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ artin_galois_mem_lem_690 (artin_galois_mem_lem_690 (abs_mem_lem_72 hu i) (abs_mem_lem_72 core_arithmetic_eq_lem_15176 j)) (abs_mem_lem_72 hw _)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs2528.nat_deg_mem_lem_4 (h : ArtinGaloisNs2528 A s G) :
    derivNatDegDef s G ∈ matrixDef_200 ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.CombinatoricsGraphNs350.nat_deg_lt_lem
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.deriv_nat_deg_eq_lem_4, ← e]
  exact artin_galois_mem_lem_690 (h.mem 0) (artin_galois_mem_lem_774 (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem ArtinGaloisNs2528.nat_deg_iff_lem_16 (h : ArtinGaloisNs2528 A s G) (P : CoreArithmeticNs226 k L) :
    ArtinGaloisNs998 ((G.natDegree : ℤ) • A) (derivNatDegDef s G) P ↔ ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G)
  have hn := h.CombinatoricsGraphNs350.nat_deg_lt_lem
  have h0 := h.matrix_linear_ne_zero_lem_18.1
  have hg : gy ≠ 0 := h.CombinatoricsGraphNs350.deriv_iff_lem_8.2 h.IsMvpolyPolyExistsPred114
  have h_step_hyp_59874 : s 0 ^ (n - 1) * gy ∈ matrixDef_200 (((n - 1 : ℕ) : ℤ) • A) := by
    have := artin_galois_mem_lem_774 (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.nat_deg_fld_2.mvpoly_poly_deriv_mem_lem.coeff_nat_deg_mem_of_poly_lem_4 h0] at this
  have b₀ := (artin_galois_iff_lem_798 h0).1 (h.mem 0) P
  have b₁ := (artin_galois_iff_lem_798 (mul_ne_zero (pow_ne_zero _ h0) hg)).1 h_step_hyp_59874 P
  have o₁ : P.nat_deg_exists_lem (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.nat_deg_exists_lem (s 0) + P.nat_deg_exists_lem gy := by
    rw [P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
  have o : P.nat_deg_exists_lem (derivNatDegDef s G) = (n : ℤ) * P.nat_deg_exists_lem (s 0) + P.nat_deg_exists_lem gy := by
    rw [derivNatDegDef, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
  have hgy : P.1 gy = 1 ↔ P.nat_deg_exists_lem gy = 0 := by
    rw [P.sum_eq_zero_lem_206 hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [ArtinGaloisNs3078, h.artin_galois_iff_lem_610, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := artin_galois_eq_lem_8826 hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.nat_deg_exists_lem (s 0) = -A P := by nlinarith
    refine ⟨artin_galois_prop_lem_228 h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine artin_galois_prop_lem_228 (h.deriv_nat_deg_ne_zero_lem) ?_
    rw [o, artin_galois_eq_lem_8826 hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem ArtinGaloisNs2528.deriv_deg_nat_deg_lt_lem (h : ArtinGaloisNs2528 A s G) {m : ℕ} {w : L}
    (hw : w ∈ matrixDef_200 ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ ArtinGaloisNs2758 (m + G.natDegree - 1) q ∧
      w * coeffNatDegSumDef_20 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        coeffNatDegSumDef_20 (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.matrix_linear_ne_zero_lem_18.1
  obtain ⟨q, hq, hd, e⟩ := h.CombinatoricsGraphNs350.deriv_deg_nat_deg_lt_lem_2 h.nat_deg_fld_2 h.IsMvpolyPolyExistsPred114
    ((h.matrix_linear_iff_lem_174 m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.nat_deg_fld_2.mvpoly_poly_deriv_mem_lem.coeff_nat_deg_mem_of_poly_lem_4 h0, hd.coeff_nat_deg_mem_of_poly_lem_4 h0, ← artinGaloisDef_278, ← artinGaloisDef_1564, ← e,
    Nat.add_sub_assoc h.CombinatoricsGraphNs350.nat_deg_lt_lem, pow_add]
  field_simp

end Arithmetic2.CurveReduction
