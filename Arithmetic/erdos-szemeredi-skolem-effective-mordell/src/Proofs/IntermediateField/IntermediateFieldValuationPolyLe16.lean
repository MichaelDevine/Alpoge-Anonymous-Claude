module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq41
public import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq3
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq17

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aeval_le_lem_3 (P : aux_sym_360 k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem aeval_lem_50 (P : aux_sym_360 k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20]), P.aux_sym_4299 (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.aux_sym_3258 hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.aux_sym_3137 h.1 hx, h.2]⟩

private theorem aux_eq_lem_4845 (P : aux_sym_360 k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.aux_iff_lem_914 hf).2 c))

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_le_lem_438 {D : aux_sym_4569 k L} (h : 0 ≤ D) (P : aux_sym_360 k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem poly_aeval_eq_lem_24 (x : L) (hπ : 0 < π.natDegree) :
    (aux_sym_3308 k (aeval x π))⁻ = (π.natDegree : ℤ) • (aux_sym_3308 k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_1001]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.aux_lem_29087 _).2
      ((aeval_le_lem_3 P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.aux_lem_29087 x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (aeval_le_lem_3 P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.aux_sym_61 (aeval x π) = π.natDegree * P.aux_sym_61 x := by
      rw [← P.aux_eq_lem_11419, zpow_natCast]
      simp only [aux_sym_360.aux_sym_61, hlead, map_pow]
    have hneg : P.aux_sym_61 x < 0 := not_le.1 fun c => (not_le.2 h) ((P.aux_lem_29087 x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem poly_finrank_eq_lem_3 (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (poly_aeval_eq_lem_24 x hπ)
  rw [finrank_eq_lem_58 ht, map_zsmul, finrank_eq_lem_58 hx, smul_eq_mul] at this
  exact_mod_cast this

theorem finrank_alg_hom_le_lem_2 {t : L} (ht : Transcendental k t) (P : aux_sym_360 k L) (a : k) :
    P.aux_sym_61 (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [alg_hom_iff_lem_7] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← finrank_eq_lem_89 hs]
  refine le_trans ?_ (aux_le_lem_438 (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, aux_eq_lem_1001]
  exact le_max_left _ _

theorem AuxNs2547.alg_hom_aeval_eq_of_poly_lem_3 (h : AuxNs2547 x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (polyDef_142 G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : aux_sym_360 k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    AuxNs6688 x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.aux_sym_61 (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have aux_sym_398 : P.ev (aeval x π) = π.eval b := (aeval_lem_50 P hx π).2
  have aux_sym_2720 : (polyDef_142 G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (aux_sym_398.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    aux_eq_lem_4845 P (aeval_lem_50 P hx q).1 (by rw [(aeval_lem_50 P hx q).2]; exact hq)
  have h_step_52168 := h.of_poly_aeval_lem_19 hx (one _ aux_sym_2720.1)
  refine ⟨h_step_52168, one _ aux_sym_2720.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have aux_sym_1520 : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [aux_sym_1520]; exact aux_sym_2720.2)
  have hx1 : P.aux_sym_61 (x - algebraMap k L b) = 1 :=
    h_step_52168.alg_hom_eq_of_poly_lem_5 h.monic h.aeval_eq_zero h.aux_sym_5582
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [aux_sym_398, hfac, P.aux_lem_136 hx0 hu0, hx1, aux_sym_360.aux_sym_61, hu1]
  simp

omit [IsAlgClosed k] in
theorem AuxNs2547.poly_alg_hom_ne_zero_lem_18 {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : AuxNs2547 x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : AuxNs5989 n G₀) {B : F[X]}
    (hB : B = polyDef_12 (2 * n ^ 2) (polyDef_142 n G₀)) :
    polyDef_142 n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (polyDef_189 (2 * n ^ 2) B).Monic ∧
      (polyDef_189 (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (polyDef_142 n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((polyDef_189 (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((polyDef_189 (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (polyEvalDef_6 (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := aux_lem_9664 h.transcendental
  have h_step_49339 : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : auxDef_12956 k x := of_finrank_lem_13 h.transcendental h.aux_sym_5582
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : polyDef_142 n G₀ ≠ 0 := by
    have h0 := h.poly_ne_zero_lem_13 hsep
    rw [h_step_49339, eq_of_poly_ring_hom_lem_16] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have aux_sym_8921 : (polyDef_142 n G₀).natDegree ≤ 2 * n ^ 2 := poly_le_of_coeff_lem_12 fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨aux_sym_6184, h_step_14542, hdvd⟩ := poly_eq_lem_60 hN aux_sym_8921
  rw [← hB] at aux_sym_6184 h_step_14542 hdvd
  obtain ⟨h_step_1237, h_step_28935⟩ := poly_eq_lem_176 aux_sym_6184 h_step_14542
  refine ⟨hN, aux_sym_6184, h_step_14542, h_step_1237, h_step_28935, fun b hb => ?_⟩
  have h_step_51951 : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, h_step_14542]
  obtain ⟨i, hi⟩ := eval_eq_of_poly_lem_30 (aux_sym_6184.map _) h_step_51951 b (by
    rcases hb with hb | hb
    · rw [eq_of_poly_ring_hom_lem_16] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [eq_of_poly_ring_hom_lem_19 aux_sym_6184 h_step_14542]
      exact Or.inr hb)
  exact ⟨i, by rw [← eq_of_poly_ring_hom_lem_19 aux_sym_6184 h_step_14542, hi, eq_of_poly_ring_hom_lem_6 aux_sym_6184 h_step_14542]⟩

end aux_sym_5167.aux_sym_3096
