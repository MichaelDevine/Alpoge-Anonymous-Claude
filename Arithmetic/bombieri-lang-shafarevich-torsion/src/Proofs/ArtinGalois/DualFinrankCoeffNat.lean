module
public import Proofs.ArtinGalois.LiftArtinGaloisMem
public import Proofs.SchemesCurves.LiftMatrixDetEq
public import Proofs.MatrixLinear.LiftMatrixLinearIff
public import Proofs.ArtinGalois.LiftFinrankCoeffNat

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem finrank_coeff_nat_deg_eq_zero_lem_2 {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem artin_galois_prop_of_finrank_deriv_lem {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (IsPolyCoeffNatDegLePred6 : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y P = 0) (matrix_linear_eq_lem_10524 : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (diff_deriv_eq_lem_12 : v (aeval y (derivative P)) = 1) : ConvexMeasureNs2102 E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have artin_galois_exists_of_submodule_matrix_lem : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y witt_subspace_prop_of_mvpoly_poly_lem_138) ?_
    rw [IsPolyCoeffNatDegLePred6, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst artin_galois_exists_of_submodule_matrix_lem
  exact ⟨hint, hy, matrix_linear_eq_lem_10524, diff_deriv_eq_lem_12⟩

theorem artin_galois_eq_lem_9730 {E F : Type} [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] [Algebra E F]
    [IsScalarTower ArtinGaloisStruct462 E F] {s : ArtinGaloisDefsNs6} {u : Valuation E ℝ≥0} (hu : CoreArithmeticNs1794 s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : ArtinGaloisStruct462) : w (algebraMap ArtinGaloisStruct462 F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem artin_galois_eq_lem_5802 {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem artin_galois_eq_lem_2908 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    sum_eq_lem_32 L (-φ) x = -sum_eq_lem_32 L φ x := by
  simp [sum_eq_lem_32, neg_smul]

theorem abelian_heights_eq_lem_336 (hM : SchemesCurvesNs386) {E F : Type} [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] [Algebra E F]
    [IsScalarTower ArtinGaloisStruct462 E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T) :
    sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F φ) (algebraMap E F ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap ArtinGaloisStruct462 E) = (algebraMap ArtinGaloisStruct462 F).comp (RingHom.id ArtinGaloisStruct462) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F c).symm
  have h0 : ∑ j, sum_eq_lem_32 ArtinGaloisStruct462 (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [artin_galois_eq_lem_2908, h, add_neg_cancel]
  have h1 := (hM ArtinGaloisStruct462 E ArtinGaloisStruct462 F (RingHom.id ArtinGaloisStruct462) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [artin_galois_eq_lem_2908, add_neg_eq_zero] at h1
  exact h1

theorem artin_galois_prop_lem_2698 (hM : SchemesCurvesNs386) (hV : CoreArithmeticNs3038) (hP : ArtinGaloisCoreNs4) (hF : ArtinGaloisNs1052) {E F : Type}
    [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] [Algebra E F] [IsScalarTower ArtinGaloisStruct462 E F]
    [FiniteDimensional E F] {s : ArtinGaloisDefsNs6} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : CoreArithmeticNs1794 s v') (hT : IsFrame v' T) (hω : sum_eq_lem_32 ArtinGaloisStruct462 φ x = sum_eq_lem_32 ArtinGaloisStruct462 ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → ConvexMeasureNs2102 E v y) :
    ∃ v : Valuation F ℝ≥0, IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext core_arithmetic_eq_lem_15176
  have he := hy v hc
  have matrix_linear_eq_lem_8968 := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, matrix_linear_eq_lem_8968, algebraMap E F ∘ T, algebraMap E F ψ, hfr, abelian_heights_eq_lem_336 hM hω, core_arithmetic_eq_lem_15176 ψ⟩

theorem artin_galois_ne_zero_lem_490 {E : Type} [Field E] [Algebra ArtinGaloisStruct462 E] {s : ArtinGaloisDefsNs6} {v : Valuation E ℝ≥0}
    (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1794 s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : ArtinGaloisStruct462, k ≠ 0 ∧ v (f * (algebraMap ArtinGaloisStruct462 E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, zmodDef_48⟩ := core_arithmetic_eq_lem_15176.level {f}
  obtain ⟨m, hm⟩ := zmodDef_48 f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, core_arithmetic_exists_lem_758, ?_⟩
  rw [map_mul, map_inv₀, map_pow, core_arithmetic_eq_lem_15176.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem artin_galois_eq_lem_3292 {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem artin_galois_ne_zero_lem_470 (hC : ArtinGaloisNs320) (s : ArtinGaloisDefsNs6) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem artin_galois_prop_lem_1632 (hK : ArtinGaloisNs2676) (hW : IsFinrankLePred2) (hN : IsArtinGaloisExistsPred500) (hE : ArtinGaloisNs1454) :
    ArtinGaloisNs1700 := by
  unfold ArtinGaloisNs1700 Lift IsArtinGaloisPropPred102
  intro hB hM hV hC hP hF hX hS hD h_step_hyp_56518 h_step_hyp_20798 E F _ _ _ _ _ _ s l g φ x σ t hl IsPolyCoeffNatDegLePred6 hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (IsPolyCoeffNatDegLePred6 ▸ hl.pos)
  obtain ⟨v, t₀, hn, h_ne_hyp_304⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t₀ ∧ t < t₀ := by
    simp only [artinGaloisDef_1520, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have core_arithmetic_eq_lem_15176 := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le h_ne_hyp_304
  obtain ⟨ζ, z₀, hζ, hz₀, h_step_hyp_16462, ⟨f₀, hf₀⟩, h_step_hyp_52370⟩ := hK E F l σ hl IsPolyCoeffNatDegLePred6 hσ
  have h_ne_zero_hyp_516 : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, core_arithmetic_exists_lem_758, hf1⟩ := artin_galois_ne_zero_lem_490 core_arithmetic_eq_lem_15176 h_ne_zero_hyp_516 hl.pos
  obtain ⟨h_step_hyp_25610, hgen⟩ := artin_galois_eq_lem_3292 (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap ArtinGaloisStruct462 E)).2 core_arithmetic_exists_lem_758)) h_step_hyp_16462 h_step_hyp_52370
  set z := z₀ * algebraMap E F (algebraMap ArtinGaloisStruct462 E k)⁻¹ with h_step_hyp_5108
  set f := f₀ * (algebraMap ArtinGaloisStruct462 E k ^ l)⁻¹ with h_step_hyp_24744
  have hzf : z ^ l = algebraMap E F f := by
    rw [h_step_hyp_5108, h_step_hyp_24744, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases combinatorics_graph_ne_zero_lem_98 : l = s.p
  swap
  ·
    have val_fld_1682 : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 combinatorics_graph_ne_zero_lem_98
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → ConvexMeasureNs2102 E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, artin_galois_eq_lem_5802 hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap ArtinGaloisStruct462 F), artin_galois_eq_lem_9730 core_arithmetic_eq_lem_15176 hw, val_fld_1682]
      refine artin_galois_prop_of_finrank_deriv_lem (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, IsPolyCoeffNatDegLePred6])
        (IsPolyCoeffNatDegLePred6 ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [artin_galois_eq_lem_5802 hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := artin_galois_prop_lem_2698 hM hV hP hF core_arithmetic_eq_lem_15176 hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact h_ne_hyp_304.le
    · rw [one_pow]; exact finrank_coeff_nat_deg_eq_zero_lem_2 s.v l
  ·
    subst combinatorics_graph_ne_zero_lem_98
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have h_lt_hyp_1558 : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have h_lt_hyp_838 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd h_lt_hyp_1558 (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := artin_galois_ne_zero_lem_470 hC s ((div_lt_one ht₀).2 h_ne_hyp_304) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right h_lt_hyp_838 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ h_lt_hyp_1558)
    have h_le_hyp_12520 : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, h_step_hyp_26740, h_mem_hyp_3830⟩ := hD E s v g T f ζ R core_arithmetic_eq_lem_15176 hT.IsMvpolyPolyExistsPred114 hf1 hζ hR
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at h_step_hyp_26740
    obtain ⟨h_step_hyp_48434, h_step_hyp_10980⟩ := artin_galois_eq_lem_3292 (σ := σ) (inv_ne_zero infPlaceFinPlaceDiscrDef) h_step_hyp_25610 hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have h_step_hyp_49336 : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, h_step_hyp_26740, one_pow, div_one]
    rcases h_mem_hyp_3830 with h_eq_hyp_3334 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have h_ne_zero_hyp_1598 : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ h_ne_hyp_304))
      obtain ⟨v', T', k', hv', hT', h_step_hyp_25444, hψ', hk', h_step_hyp_47996⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT h_ne_zero_hyp_1598 h_eq_hyp_3334 hR1 hc0 hc1
      obtain ⟨-, h_step_hyp_46256⟩ := artin_galois_eq_lem_3292 (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap ArtinGaloisStruct462 E)).2 hk')) h_step_hyp_48434 h_step_hyp_10980
      have h_eq_hyp_4970 : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap ArtinGaloisStruct462 E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap ArtinGaloisStruct462 E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          ConvexMeasureNs2102 E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap ArtinGaloisStruct462 E k')⁻¹ - 1) /
            algebraMap ArtinGaloisStruct462 F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ IsPolyCoeffNatDegLePred6 (artin_galois_eq_lem_9730 hv' hw) hζ h_step_hyp_46256 h_eq_hyp_4970 ?_
        rw [← map_one (algebraMap E F), ← map_sub, artin_galois_eq_lem_5802 hw]
        exact h_step_hyp_47996.trans h_le_hyp_12520
      obtain ⟨w, hw⟩ := artin_galois_prop_lem_2698 hM hV hP hF hv' hT' (hω.trans h_step_hyp_25444) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact h_lt_hyp_1558.le
    ·
      obtain ⟨w, hw, h_step_hyp_43952⟩ := hW hB hM hC hV hX h_step_hyp_56518 h_step_hyp_20798 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' IsPolyCoeffNatDegLePred6 hT hω hζ
        h1 h2 hu hnp h_step_hyp_49336 hfu hz₂ h_step_hyp_48434
      have h_poly_hyp_90 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one h_poly_hyp_90).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right h_ne_hyp_304.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ h_poly_hyp_90).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ h_poly_hyp_90]
        exact h_step_hyp_43952 y

end Lift

public theorem artin_galois_eq_lem_1790 : ArtinGaloisNs1700 :=
  Lift.artin_galois_prop_lem_1632 Lift.artin_galois_eq_lem_4560 Lift.schemes_curves_ne_zero_lem_192 Lift.matrix_linear_eq_lem_4450 Lift.artin_galois_lt_lem_334

end Arithmetic2.AbelianHeights.Dual
