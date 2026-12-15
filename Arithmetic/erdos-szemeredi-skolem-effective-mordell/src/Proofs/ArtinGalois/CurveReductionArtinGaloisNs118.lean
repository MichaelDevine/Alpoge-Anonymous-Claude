module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart2
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]

structure ArtinGaloisNs118 (ξ s : K) (π : k[X]) (d : ℕ) {r : ℕ} (a : Fin r → k) : Prop where
  matrix_linear_le_lem_1288 : 2 ≤ genus k K
  IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 k ξ
  ne_zero : s ≠ 0
  combinatorics_graph_eq_lem_4602 : (val_iff_lem_160 k ξ)⁻ = val_iff_lem_160 k s + ((4 : ℕ) : ℤ) • submoduleSuppDef k ξ
  discr_log_prime_le_lem : ∀ P : CoreArithmeticNs226 k K, -1 ≤ P.nat_deg_exists_lem ξ
  monic : π.Monic
  natDegree_eq : π.natDegree = d
  pos : 0 < d
  injective : Function.Injective a
  branch : ∀ P : CoreArithmeticNs226 k K, P.1 ξ ≤ 1 → (∀ i, P.ev (aeval ξ π) ≠ a i) →
    P.nat_deg_exists_lem (aeval ξ π - algebraMap k K (P.ev (aeval ξ π))) = 1

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem sum_prod_ne_zero_lem_12 (P : CoreArithmeticNs226 k K) {ι : Type} (u : Finset ι) (f : ι → K) :
    (∀ i ∈ u, f i ≠ 0) → P.nat_deg_exists_lem (∏ i ∈ u, f i) = ∑ i ∈ u, P.nat_deg_exists_lem (f i) := by
  classical
  refine Finset.induction_on u (fun _ => by simp [CoreArithmeticNs226.nat_deg_exists_lem]) ?_
  intro j u hj ih hf
  have hj0 := hf j (Finset.mem_insert_self j u)
  have hu : ∀ i ∈ u, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, P.artin_galois_ne_zero_lem_4 hj0 (Finset.prod_ne_zero_iff.2 hu), ih hu]

private theorem artin_galois_eq_lem_1014 (f : K) (P : CoreArithmeticNs226 k K) : (val_iff_lem_160 k f)⁻ P = max (-P.nat_deg_exists_lem f) 0 := by
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, supp_eq_lem_4]

private theorem artin_galois_eq_lem_1388 (f : K) (P : CoreArithmeticNs226 k K) : (val_iff_lem_160 k f)⁺ P = max (P.nat_deg_exists_lem f) 0 := by
  simp only [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply, supp_eq_lem_4]

omit [CoreArithmeticNs2252 k K] in
private theorem artin_galois_prop_lem_2110 {t : K} (ht : Transcendental k t) (b : k) :
    Transcendental k (t - algebraMap k K b) := by
  rw [artin_galois_iff_lem_116] at ht ⊢
  rintro ⟨c, hc⟩
  exact ht ⟨c + b, by rw [map_add, hc, sub_add_cancel]⟩

private theorem nat_deg_eq_lem_200 {x : K} {π : k[X]}
    (hπ : 0 < π.natDegree) (P : CoreArithmeticNs226 k K) (hP : P.nat_deg_exists_lem x = -1) (b : k) :
    P.nat_deg_exists_lem (aeval x π - algebraMap k K b) = -π.natDegree := by
  have e := congrArg (fun D : CoreArithmeticNs1746 k K => D P) (nat_deg_eq_lem_130 (π := π - C b) x (by rwa [natDegree_sub_C]))
  simp only [artin_galois_eq_lem_1014, Finsupp.smul_apply, smul_eq_mul, map_sub, aeval_C, natDegree_sub_C, hP] at e
  have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
  rw [neg_neg, max_eq_left zero_le_one, mul_one] at e
  omega

variable [CharZero k] {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem ArtinGaloisNs118.poly_deriv_ne_zero_of_mvpoly_lem (h : ArtinGaloisNs118 ξ s π d a) : aeval ξ (derivative π) ≠ 0 := by
  have hd : derivative π ≠ 0 := fun e => by
    have := Polynomial.derivative_eq_zero.1 e
    have := h.pos
    rw [h.natDegree_eq] at *
    omega
  exact fun e => h.IsMvpolyPolyExistsPred114.1 ⟨_, hd, e⟩

theorem ArtinGaloisNs118.artin_galois_ne_zero_of_deriv_prod_lem (h : ArtinGaloisNs118 ξ s π d a) (hm : r * d ≤ m) (hw : w + 1 = 4 * m)
    (hη : η * aeval ξ (derivative π) = (∏ i, (aeval ξ π - algebraMap k K (a i))) * s ^ m) :
    η ≠ 0 ∧ η ∈ submoduleDef_316 k ξ w ∧ ∀ (P : CoreArithmeticNs226 k K) (i : Fin r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
      P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P = 1 := by
  have hξ := h.IsMvpolyPolyExistsPred114
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  set t := aeval ξ π with h_step_hyp_29808
  have matrix_linear_mem_lem_1702 : Transcendental k t := (finrank_nat_deg_eq_lem hξ.1 hπ).1
  have hdt : matrixLinearDef_196 k ξ t = aeval ξ (derivative π) := by
    rw [h_step_hyp_29808, Derivation.map_aeval, artin_galois_eq_lem_9070 hξ, smul_eq_mul, mul_one]
  have primeSpectrumIdealPrimeDef : IsDerivCoeffExistsPred2 k t := (artin_galois_iff_lem_552 hξ).2 (hdt ▸ h.poly_deriv_ne_zero_of_mvpoly_lem)
  have hsub : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    artin_galois_iff_lem_116.1 matrix_linear_mem_lem_1702 ⟨c, (sub_eq_zero.1 e).symm⟩
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (t - algebraMap k K (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hsub _
  have h_lt_hyp_1032 : η ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hη
    exact mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 (pow_ne_zero _ h.ne_zero) hη.symm
  have key : ∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P =
      ∑ i, P.nat_deg_exists_lem (t - algebraMap k K (a i)) + m * max (-P.nat_deg_exists_lem ξ) 0 - artinGaloisDef_216 k t P := by
    intro P
    have e1 := congrArg P.nat_deg_exists_lem hη
    rw [P.artin_galois_ne_zero_lem_4 h_lt_hyp_1032 h.poly_deriv_ne_zero_of_mvpoly_lem, P.artin_galois_ne_zero_lem_4 mvpoly_poly_tot_deg_le_lem_206 (pow_ne_zero _ h.ne_zero),
      sum_prod_ne_zero_lem_12 P _ _ fun i _ => hsub _, ← zpow_natCast, P.artin_galois_eq_zero_lem_668] at e1
    have e2 := congrArg (fun D : CoreArithmeticNs1746 k K => D P) (artin_galois_eq_lem_1198 hξ primeSpectrumIdealPrimeDef)
    simp only [Finsupp.add_apply, supp_eq_lem_4, artin_galois_ne_zero_lem_34 primeSpectrumIdealPrimeDef, hdt] at e2
    have matrix_linear_eq_lem_9940 := congrArg (fun D : CoreArithmeticNs1746 k K => D P) h.combinatorics_graph_eq_lem_4602
    simp only [artin_galois_eq_lem_1014, Finsupp.add_apply, Finsupp.smul_apply, supp_eq_lem_4, smul_eq_mul] at matrix_linear_eq_lem_9940
    have hw' : (w : ℤ) + 1 = 4 * m := by exact_mod_cast hw
    linear_combination e1 + e2 - (m : ℤ) * matrix_linear_eq_lem_9940 + submoduleSuppDef k ξ P * hw'
  have main : ∀ P : CoreArithmeticNs226 k K, 0 ≤ P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P ∧
      ∀ i, P.1 (t - algebraMap k K (a i)) < 1 → P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P = 1 := by
    intro P
    rw [key P]
    rcases le_or_gt (P.1 ξ) 1 with hx1 | hx1
    · have hN : max (-P.nat_deg_exists_lem ξ) 0 = 0 := by
        have := (P.val_eq_zero_lem_16 ξ).2 hx1
        omega
      have core_arithmetic_eq_lem_1284 : P.1 t ≤ 1 := artin_galois_exists_lem_860 P hx1 π
      set c := P.ev t with h_step_hyp_13634
      have hc := P.schemes_curves_le_lem_178 core_arithmetic_eq_lem_1284
      have he := (P.val_lt_lem_2 (hsub c)).2 hc
      have hD : artinGaloisDef_216 k t P = P.nat_deg_exists_lem (t - algebraMap k K c) - 1 := by
        have := (artin_galois_ne_zero_lem_544 P (hsub c) (by exact_mod_cast he.ne')).2
        rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this
      have hreg : ∀ i, 0 ≤ P.nat_deg_exists_lem (t - algebraMap k K (a i)) := fun i =>
        (P.val_eq_zero_lem_16 _).2 ((P.1.map_sub _ _).trans (max_le core_arithmetic_eq_lem_1284 (abs_le_lem_1042 P _)))
      have hat : ∀ j, c = a j →
          ∑ i, P.nat_deg_exists_lem (t - algebraMap k K (a i)) = P.nat_deg_exists_lem (t - algebraMap k K c) := by
        intro j hj
        rw [Finset.sum_eq_single j, hj]
        · intro i _ hij
          have coeff_ne_zero_of_val_lem : a j - a i ≠ 0 := sub_ne_zero.2 fun e => hij (h.injective e).symm
          have e : t - algebraMap k K (a i) = algebraMap k K (a j - a i) + (t - algebraMap k K c) := by
            rw [hj, map_sub]
            ring
          have core_arithmetic_eq_lem_15176 : P.1 (t - algebraMap k K (a i)) = 1 := by
            rw [e, P.1.map_add_eq_of_lt_left (by rw [P.2.2 _ coeff_ne_zero_of_val_lem]; exact hc), P.2.2 _ coeff_ne_zero_of_val_lem]
          simp [CoreArithmeticNs226.nat_deg_exists_lem, core_arithmetic_eq_lem_15176]
        · simp
      refine ⟨?_, fun i hi => ?_⟩
      · by_cases hc' : ∃ j, c = a j
        · obtain ⟨j, hj⟩ := hc'
          rw [hat j hj, hN, hD]
          omega
        · simp only [not_exists] at hc'
          have h1 := h.branch P hx1 hc'
          rw [hD, h1, hN]
          simpa using Finset.sum_nonneg fun i _ => hreg i
      · rw [hat i (P.mvpoly_poly_eq_lem_994 hi), hN, hD]
        omega
    · have hneg : P.nat_deg_exists_lem ξ < 0 := by
        by_contra hc
        exact (not_le.2 hx1) ((P.val_eq_zero_lem_16 ξ).1 (not_lt.1 hc))
      have hx := h.discr_log_prime_le_lem P
      have hxe : P.nat_deg_exists_lem ξ = -1 := by omega
      have hp : ∀ b : k, P.nat_deg_exists_lem (t - algebraMap k K b) = -d := fun b => by
        rw [nat_deg_eq_lem_200 hπ P hxe b, h.natDegree_eq]
      have hD : artinGaloisDef_216 k t P = -d - 1 := by
        have matrix_linear_exists_lem_1318 : t ≠ 0 := by simpa using hsub 0
        have h_exists_hyp_350 : P.nat_deg_exists_lem t = -d := by simpa using hp 0
        have := (artin_galois_ne_zero_lem_544 P matrix_linear_exists_lem_1318 (by rw [h_exists_hyp_350]; push_cast; exact neg_ne_zero.2 (Nat.cast_ne_zero.2 h.pos.ne'))).2
        rw [artinGaloisDef_216, this, h_exists_hyp_350]
      have hm' : (r : ℤ) * d ≤ m := by exact_mod_cast hm
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, hxe]
      refine ⟨by norm_num; nlinarith, fun i hi => ?_⟩
      have := (P.val_lt_lem_2 (hsub _)).2 hi
      rw [hp] at this
      omega
  refine ⟨h_lt_hyp_1032, ?_, fun P i hi => (main P).2 i hi⟩
  rw [submoduleDef_316, artin_galois_iff_lem_798 h_lt_hyp_1032]
  intro P
  have := (main P).1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  linarith

omit [CharZero k] in
theorem ArtinGaloisNs118.abs_le_lem_6 (h : ArtinGaloisNs118 ξ s π d a) (b : k) :
    aeval ξ π - algebraMap k K b ≠ 0 ∧
      (val_iff_lem_160 k (aeval ξ π - algebraMap k K b))⁺.degree = ((8 * genus k K - 8) * d : ℕ) ∧
      (∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem (aeval ξ π - algebraMap k K b) ≤ ((8 * genus k K - 8) * d : ℕ)) ∧
      Finite {P : CoreArithmeticNs226 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ∧
      Nat.card {P : CoreArithmeticNs226 k K // P.1 (aeval ξ π - algebraMap k K b) < 1} ≤ (8 * genus k K - 8) * d := by
  have hξ := h.IsMvpolyPolyExistsPred114
  have hπ : 0 < π.natDegree := h.natDegree_eq ▸ h.pos
  obtain ⟨matrix_linear_mem_lem_1702, hfin⟩ := finrank_nat_deg_eq_lem hξ.1 hπ
  have hs := artin_galois_prop_lem_2110 matrix_linear_mem_lem_1702 b
  have core_arithmetic_eq_zero_lem_46 : aeval ξ π - algebraMap k K b ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have IsPolyCoeffNatDegLePred6 : (finrank k⟮ξ⟯ K : ℤ) = 8 * genus k K - 8 := by
    rw [← finrank_deg_eq_lem_2 hξ.1, h.combinatorics_graph_eq_lem_4602, map_add, deriv_deg_le_of_mvpoly_poly_lem, zero_add, map_zsmul, (deg_eq_lem_46 hξ).1, smul_eq_mul]
    push_cast
    ring
  have hg := h.matrix_linear_le_lem_1288
  have hrank : finrank k⟮aeval ξ π⟯ K = (8 * genus k K - 8) * d := by
    have : finrank k⟮ξ⟯ K = 8 * genus k K - 8 := by omega
    rw [hfin, h.natDegree_eq, this, mul_comm]
  have h_finrank_hyp_60 : finrank k⟮aeval ξ π - algebraMap k K b⟯ K = (8 * genus k K - 8) * d := by
    have e : k⟮aeval ξ π - algebraMap k K b⟯ = k⟮aeval ξ π⟯ := by
      rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
    rw [e, hrank]
  set f := aeval ξ π - algebraMap k K b with h_step_hyp_3754
  have hsupp : {P : CoreArithmeticNs226 k K | P.1 f < 1} ⊆ ((val_iff_lem_160 k f)⁺.support : Set (CoreArithmeticNs226 k K)) := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, artin_galois_eq_lem_1388]
    have := (P.val_lt_lem_2 core_arithmetic_eq_zero_lem_46).2 hP
    omega
  have hcard : ((val_iff_lem_160 k f)⁺.support.card : ℤ) ≤ (val_iff_lem_160 k f)⁺.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := Finsupp.mem_support_iff.1 hP
    rw [artin_galois_eq_lem_1388] at this ⊢
    push_cast
    omega
  refine ⟨core_arithmetic_eq_zero_lem_46, by rw [finrank_deg_eq_lem_6 hs, h_finrank_hyp_60], fun P => hrank ▸ finrank_le_lem_216 matrix_linear_mem_lem_1702 P b,
    ((val_iff_lem_160 k f)⁺.support.finite_toSet.subset hsupp).to_subtype, ?_⟩
  have hmono : Nat.card {P : CoreArithmeticNs226 k K // P.1 f < 1} ≤ (val_iff_lem_160 k f)⁺.support.card := by
    have := Nat.card_mono (val_iff_lem_160 k f)⁺.support.finite_toSet hsupp
    rw [Nat.card_coe_set_eq (s := ((val_iff_lem_160 k f)⁺.support : Set (CoreArithmeticNs226 k K))), Set.ncard_coe_finset] at this
    exact this
  have hd : (val_iff_lem_160 k f)⁺.degree = (((8 * genus k K - 8) * d : ℕ) : ℤ) := by rw [finrank_deg_eq_lem_6 hs, h_finrank_hyp_60]
  have : ((val_iff_lem_160 k f)⁺.support.card : ℤ) ≤ (((8 * genus k K - 8) * d : ℕ) : ℤ) := hd ▸ hcard
  exact hmono.trans (by exact_mod_cast this)

end Arithmetic2.CurveReduction
