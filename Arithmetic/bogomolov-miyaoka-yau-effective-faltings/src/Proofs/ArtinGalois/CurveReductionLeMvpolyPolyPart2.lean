module
public import Proofs.ArtinGalois.CurveReductionDerivNatDeg
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart25
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart6

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem val_le_of_mvpoly_poly_lem_16 (P : CoreArithmeticNs226 k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem artin_galois_mem_of_mvpoly_poly_lem_72 (P : CoreArithmeticNs226 k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566]), P.mvpoly_poly_eq_lem_994 (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.matrix_linear_eq_lem_3936 hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.matrix_linear_prop_lem_644 h.1 hx, h.2]⟩

private theorem artin_galois_eq_lem_2926 (P : CoreArithmeticNs226 k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.artin_galois_iff_lem_356 hf).2 c))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem deg_le_lem_6 {D : CoreArithmeticNs1746 k L} (h : 0 ≤ D) (P : CoreArithmeticNs226 k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem nat_deg_eq_lem_130 (x : L) (hπ : 0 < π.natDegree) :
    (val_iff_lem_160 k (aeval x π))⁻ = (π.natDegree : ℤ) • (val_iff_lem_160 k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, supp_eq_lem_4]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.val_eq_zero_lem_16 _).2
      ((val_le_of_mvpoly_poly_lem_16 P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.val_eq_zero_lem_16 x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (val_le_of_mvpoly_poly_lem_16 P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.nat_deg_exists_lem (aeval x π) = π.natDegree * P.nat_deg_exists_lem x := by
      rw [← P.artin_galois_eq_zero_lem_668, zpow_natCast]
      simp only [CoreArithmeticNs226.nat_deg_exists_lem, hlead, map_pow]
    have hneg : P.nat_deg_exists_lem x < 0 := not_le.1 fun c => (not_le.2 h) ((P.val_eq_zero_lem_16 x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem finrank_nat_deg_eq_lem (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (nat_deg_eq_lem_130 x hπ)
  rw [finrank_deg_eq_lem_2 ht, map_zsmul, finrank_deg_eq_lem_2 hx, smul_eq_mul] at this
  exact_mod_cast this

theorem finrank_le_lem_216 {t : L} (ht : Transcendental k t) (P : CoreArithmeticNs226 k L) (a : k) :
    P.nat_deg_exists_lem (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [artin_galois_iff_lem_116] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← finrank_deg_eq_lem_6 hs]
  refine le_trans ?_ (deg_le_lem_6 (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, supp_eq_lem_4]
  exact le_max_left _ _

theorem ArtinGaloisNs1122.deriv_eq_of_nat_deg_lem (h : ArtinGaloisNs1122 x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (derivDef_84 G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : CoreArithmeticNs226 k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    ArtinGaloisNs3078 x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.nat_deg_exists_lem (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.ev (aeval x π) = π.eval b := (artin_galois_mem_of_mvpoly_poly_lem_72 P hx π).2
  have mvpoly_poly_submodule_exists_lem_6 : (derivDef_84 G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (matrix_linear_eq_of_mvpoly_poly_lem_12.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    artin_galois_eq_lem_2926 P (artin_galois_mem_of_mvpoly_poly_lem_72 P hx q).1 (by rw [(artin_galois_mem_of_mvpoly_poly_lem_72 P hx q).2]; exact hq)
  have h_step_hyp_58940 := h.artin_galois_prop_of_nat_deg_lem_24 hx (one _ mvpoly_poly_submodule_exists_lem_6.1)
  refine ⟨h_step_hyp_58940, one _ mvpoly_poly_submodule_exists_lem_6.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have combinatoricsGraphDef_132 : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [combinatoricsGraphDef_132]; exact mvpoly_poly_submodule_exists_lem_6.2)
  have hx1 : P.nat_deg_exists_lem (x - algebraMap k L b) = 1 :=
    h_step_hyp_58940.artin_galois_eq_lem_3420 h.monic h.aeval_eq_zero h.artin_galois_eq_lem_5068
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, CoreArithmeticNs226.nat_deg_exists_lem] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hfac, P.artin_galois_ne_zero_lem_4 hx0 hu0, hx1, CoreArithmeticNs226.nat_deg_exists_lem, hu1]
  simp

omit [IsAlgClosed k] in
theorem ArtinGaloisNs1122.artin_galois_eq_of_nat_deg_lem_22 {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : ArtinGaloisNs1122 x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : ArtinGaloisNs2758 n G₀) {B : F[X]}
    (hB : B = natDegDef_2 (2 * n ^ 2) (derivDef_84 n G₀)) :
    derivDef_84 n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (absDef_494 (2 * n ^ 2) B).Monic ∧
      (absDef_494 (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (derivDef_84 n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((absDef_494 (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((absDef_494 (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (absDef_94 (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := separable_exists_lem_6 h.transcendental
  have h_step_hyp_55716 : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : IsDerivCoeffExistsPred2 k x := artin_galois_prop_of_finrank_lem_14 h.transcendental h.artin_galois_eq_lem_5068
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : derivDef_84 n G₀ ≠ 0 := by
    have h0 := h.nat_deg_ne_zero_lem_16 hsep
    rw [h_step_hyp_55716, artin_galois_eq_lem_2936] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have IsPolyCoeffNatDegLePred6 : (derivDef_84 n G₀).natDegree ≤ 2 * n ^ 2 := nat_deg_le_of_coeff_lem_16 fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨val_fld_3706, h_step_hyp_16512, hdvd⟩ := nat_deg_dvd_lem_4 hN IsPolyCoeffNatDegLePred6
  rw [← hB] at val_fld_3706 h_step_hyp_16512 hdvd
  obtain ⟨h_step_hyp_1450, h_eq_hyp_4996⟩ := nat_deg_eq_lem_182 val_fld_3706 h_step_hyp_16512
  refine ⟨hN, val_fld_3706, h_step_hyp_16512, h_step_hyp_1450, h_eq_hyp_4996, fun b hb => ?_⟩
  have h_nat_deg_eq_hyp_36 : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, h_step_hyp_16512]
  obtain ⟨i, hi⟩ := artin_galois_exists_of_deriv_nat_deg_lem (val_fld_3706.map _) h_nat_deg_eq_hyp_36 b (by
    rcases hb with hb | hb
    · rw [artin_galois_eq_lem_2936] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [artin_galois_eq_of_nat_deg_lem_6 val_fld_3706 h_step_hyp_16512]
      exact Or.inr hb)
  exact ⟨i, by rw [← artin_galois_eq_of_nat_deg_lem_6 val_fld_3706 h_step_hyp_16512, hi, artin_galois_eq_of_nat_deg_lem_2 val_fld_3706 h_step_hyp_16512]⟩

end Arithmetic2.CurveReduction
