import Proofs.ArtinGalois.ArtinGaloisNs2942DerivExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
open ArtinGaloisNs1868.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem coeff_mem_lem_92 {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem coeff_sum_prod_mem_lem_2 {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mem_lem_92 (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem poly_deriv_coeff_mem_lem {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem deriv_coeff_mem_lem_6 {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L]

theorem artin_galois_prop_of_discr_coeff_lem (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q) (hν : ν.ConvexMeasureAlgebraNs) (d : Derivation K L L) (C : CoreArithmeticNs1746 K L)
    (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (k : ℕ) (η : L) (hη : IsDerivMvpolyPolyNeZeroPred W d k (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ tendsto_eq_lem_112 W.toSubring f) (h_step_hyp_6494 : ∀ n, D.coeff n ∈ W)
    (h_step_hyp_36800 : W.valuation D.leadingCoeff = 1)
    (h_step_hyp_25818 : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : ComplexAnalyticNs64 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.IsCoeffNeZeroPred4 W ⊤ ∧
      c.CoreArithmeticNs3170 W.toSubring Q ∧ IsMatrixLinearNeZeroPred60 (c.ring W.toSubring) (η / c.log_eq_lem_2 Q d ^ k) := by
  classical
  have hf := ν.tr
  have := separable_exists_lem_6 hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have coeff_ne_zero_of_val_lem := hc.2.1
  have h_eq_hyp_1426 := hc.2.2.2.1
  have h_eq_hyp_3754 := hc.2.2.2.2.1
  have h_step_hyp_40382 := hb.2.2.1
  clear hc hb
  obtain ⟨G, h_measurable_hyp_90, h_eq_hyp_3202, h_step_hyp_19572⟩ := coeff_mem_lem_232 h W hW hf hz
  have hQ := absDef_24 h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at h_step_hyp_36800
  have h_mem_hyp_3224 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_hyp_36800, inv_one])
  obtain ⟨p, h_step_hyp_13888⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have matrix_linear_eq_lem_7668 : p.Monic := by
    rw [h_step_hyp_13888]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [h_step_hyp_13888]
    refine coeff_mem_lem_92 (coeff_mem_lem_92 (fun n => ?_) fun n => h_step_hyp_6494 n)
      (coeff_sum_prod_mem_lem_2 _ _ fun j _ => poly_deriv_coeff_mem_lem (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [h_mem_hyp_3224, W.zero_mem]
  let c : ComplexAnalyticNs64 K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := poly_coeff_mem_lem_6 c p
  have h_ne_zero_hyp_456 : aeval f p ≠ 0 := fun e => hf ⟨p, matrix_linear_eq_lem_7668.ne_zero, e⟩
  have h_step_hyp_60968 : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [h_step_hyp_13888, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => h_ne_zero_hyp_456 (by rw [h_step_hyp_60968, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => h_ne_zero_hyp_456 (by rw [h_step_hyp_60968, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have h_step_hyp_23130 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact witt_subspace_mem_lem_370 (by simp)
  have h_mem_hyp_990 : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [h_step_hyp_60968]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (core_arithmetic_iff_lem_466 (hR h_mem_hyp_3224)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (witt_subspace_mem_lem_370 (Set.mem_insert _ _)) (core_arithmetic_iff_lem_466 (hR (hQ j).2)))) (h_step_hyp_23130 R)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i : ℕ, B.gen ^ i ∈ tendsto_eq_lem_112 W.toSubring f := fun i => Subring.pow_mem _ hz i
  have h_norm_le_hyp_174 : ∀ y, y ∈ tendsto_eq_lem_112 W.toSubring f → y ∈ tendsto_eq_lem_112 (⊤ : Subring K) f := fun y hy => ((h_eq_hyp_3754 y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => h_step_hyp_25818 ▸ h_mem_hyp_990 R hR
  have h_step_hyp_33934 : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    artin_galois_mem_of_discr_lem B R c rfl rfl (hdisc R hR) (fun i j => matrix_linear_eq_lem_1564 hR le_rfl
      (artin_galois_prop_of_mvpoly_poly_lem_4 h W hW hf (Subring.mul_mem _ (deriv_coeff_nat_deg_le_lem_6 _) (deriv_coeff_nat_deg_le_lem_6 _)))) hy
  have h_mem_hyp_3788 : ∀ y ∈ tendsto_eq_lem_112 W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    h_step_hyp_33934 _ le_rfl y fun i => artin_galois_prop_of_mvpoly_poly_lem_4 h W hW hf (Subring.mul_mem _ hy (deriv_coeff_nat_deg_le_lem_6 _))
  have h_mem_hyp_3744 : ∀ y ∈ tendsto_eq_lem_112 (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    h_step_hyp_33934 _ le_top y fun i => artin_galois_mem_lem_974 h hf (Subring.mul_mem _ hy (h_norm_le_hyp_174 _ (deriv_coeff_nat_deg_le_lem_6 _)))
  have h_step_hyp_33376 : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [matrix_linear_eq_lem_226, ← Polynomial.derivative_map, h_step_hyp_19572, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => h_step_hyp_33934 R hR _ fun i => by
      rw [h_step_hyp_33376, deriv_eq_lem_50 B i]
      split_ifs
      · simp
      · simp
  have h_mem_hyp_730 : c.val (derivative G) ∈ c.ring W.toSubring := artin_galois_mem_lem_720 c (deriv_coeff_mem_lem_6 h_eq_hyp_3202)
  have h_eq_hyp_5572 : c.val (derivative G) ≠ 0 := by
    rw [h_step_hyp_33376]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : c.val c.G = 0 := by
    change c.val G = 0
    rw [matrix_linear_eq_lem_226]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [h_step_hyp_19572, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, aeval f p ∈ V.V := fun V hV => ((h_step_hyp_40382 V).2.2.2 f hV).2 p |>.2 hpW
  have zmodDef_48 : ∀ x : L, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) →
      (∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (CoreArithmeticNs226 K L), ∀ P : CoreArithmeticNs226 K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(convex_measure_lt_lem_4 h_ne_zero_hyp_456).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : CoreArithmeticNs226 K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.nat_deg_exists_lem x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ tendsto_eq_lem_112 W.toSubring f := by
      refine (h_eq_hyp_3754 _).2 ⟨(h_eq_hyp_1426 _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (artin_galois_exists_lem_860 P hP p) hP1
        have h1 : 0 < P.nat_deg_exists_lem (aeval f p) := (P.val_lt_lem_2 h_ne_zero_hyp_456).2 hpP
        have h2 : (-P.nat_deg_exists_lem x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.nat_deg_exists_lem x).toNat) (hS P hP1)
        rw [← P.val_eq_zero_lem_16, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ h_ne_zero_hyp_456) hx0, ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
        have h3 : ((-P.nat_deg_exists_lem x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.nat_deg_exists_lem x ≤ ((-P.nat_deg_exists_lem x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ h_ne_zero_hyp_456, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (h_mem_hyp_3788 _ hy) (Subring.pow_mem _ (h_step_hyp_23130 _) _)
  have hreg : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine ideal_eventually_lem.2 ⟨fun a _ => abs_le_lem_1042 P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (h_eq_hyp_1426 _).1 (h_norm_le_hyp_174 _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have h_ne_zero_hyp_1934 : d f ≠ 0 := schemes_curves_ne_zero_lem_158 hd hf
  have h_step_hyp_22480 : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := artin_galois_exists_lem_684 h hf P hP
    have h_deg_hyp_22 := artin_galois_mem_of_deriv_lem_4 c d h_ne_zero_hyp_1934 witt_subspace_prop_of_mvpoly_poly_lem_138 h_eq_hyp_5572 (hg'inv ⊤ le_top) w (h_mem_hyp_3744 w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ h_ne_zero_hyp_1934).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ h_deg_hyp_22)
    have h2 := (schemes_curves_ne_zero_lem_194 hd P hw1).2
    exact le_antisymm (schemes_curves_le_lem_428 d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [h_step_hyp_60968, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).schemes_curves_le_lem_178 (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (abs_le_lem_1042 _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (abs_le_lem_1042 _ _) (artin_galois_exists_lem_860 _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨matrix_linear_eq_zero_lem_172, hV0⟩ := coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_1768 : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 matrix_linear_eq_zero_lem_172 hV0
  have h_lt_hyp_1032 : η ≠ 0 := fun e => h_ne_zero_hyp_1768 (by rw [e, zero_div])
  have h_mem_hyp_1440 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have h_step_hyp_48740 : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.nat_deg_exists_lem η = k * P.nat_deg_exists_lem (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have artin_galois_eq_lem_6832 : P.nat_deg_exists_lem (d f) = P.nat_deg_exists_lem (d P.u) := by simp [CoreArithmeticNs226.nat_deg_exists_lem, h_step_hyp_22480 P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_hyp_1934)]
    have h_step_hyp_43854 : P.nat_deg_exists_lem (η / d f ^ k) = 0 := by
      have := congrArg P.nat_deg_exists_lem e
      rw [P.artin_galois_ne_zero_lem_4 h_ne_zero_hyp_1768 (zpow_ne_zero _ h_ne_zero_hyp_1934), P.artin_galois_eq_zero_lem_668, artin_galois_eq_lem_6832, ho] at this
      linarith
    rw [P.sum_eq_zero_lem_206 h_ne_zero_hyp_1768, h_step_hyp_43854, neg_zero, WithZero.exp_zero]
  have h_mem_hyp_2770 : η / d f ^ k ∈ c.ring W.toSubring := zmodDef_48 _ (fun V hV => (h_mem_hyp_1440 V hV).1)
    fun P hP hP1 => (h_step_hyp_48740 P hP hP1).le
  have h_mem_hyp_250 : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := zmodDef_48 _ (fun V hV => (h_mem_hyp_1440 V hV).2)
    fun P hP hP1 => by rw [map_inv₀, h_step_hyp_48740 P hP hP1, inv_one]
  have diff_on_diff_exists_lem_8 : c.log_eq_lem_2 Q d = d f / c.val (derivative G) := by
    simp [ComplexAnalyticNs64.log_eq_lem_2, ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, c]
  have e : η / c.log_eq_lem_2 Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [diff_on_diff_exists_lem_8, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have IsPolyCoeffNatDegLePred6 : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, h_step_hyp_19572, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, matrix_linear_eq_lem_7668, rfl, ⟨hz, fun y hy => h_mem_hyp_3788 y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, h_measurable_hyp_90, IsPolyCoeffNatDegLePred6, witt_subspace_prop_of_mvpoly_poly_lem_138, htop, fun i j => ⟨h_eq_hyp_3202 i j, ?_⟩, hh ▸ h_ne_zero_hyp_456,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), h_eq_hyp_5572, h_mem_hyp_730, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero h_ne_zero_hyp_1768 (pow_ne_zero _ h_eq_hyp_5572), Subring.mul_mem _ h_mem_hyp_2770 (Subring.pow_mem _ h_mem_hyp_730 _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ h_mem_hyp_250 (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2942
