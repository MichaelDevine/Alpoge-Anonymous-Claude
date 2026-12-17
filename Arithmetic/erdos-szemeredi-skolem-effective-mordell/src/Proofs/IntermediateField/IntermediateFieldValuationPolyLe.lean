module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq
public import Proofs.Valuation.ValuationDerivationKaehlerEq2
public import Proofs.Valuation.ValuationDerivationMatrixIff
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem aux_sym_10893 {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem of_valuation_poly_lem_4 {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (aux_sym_8921 : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (aux_sym_5102 : aeval y P = 0) (aux_sym_8282 : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (aux_sym_2511 : v (aeval y (derivative P)) = 1) : AuxNs6535 E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have aux_sym_2099 : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y aux_sym_5102) ?_
    rw [aux_sym_8921, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst aux_sym_2099
  exact ⟨hint, hy, aux_sym_8282, aux_sym_2511⟩

theorem alg_hom_eq_of_valuation_nnreal_lem_6 {E F : Type} [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] [Algebra E F]
    [IsScalarTower aux_sym_7787 E F] {s : aux_sym_3292} {u : Valuation E ℝ≥0} (hu : AuxNs3083 s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : aux_sym_7787) : w (algebraMap aux_sym_7787 F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply aux_sym_7787 E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem alg_hom_eq_of_valuation_nnreal_lem_3 {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem aux_eq_lem_4813 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    aux_sym_198 L (-φ) x = -aux_sym_198 L φ x := by
  simp [aux_sym_198, neg_smul]

theorem aux_lem_3786 (hM : AuxNs2730) {E F : Type} [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] [Algebra E F]
    [IsScalarTower aux_sym_7787 E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T) :
    aux_sym_198 aux_sym_7787 (algebraMap E F φ) (algebraMap E F ∘ x) = aux_sym_198 aux_sym_7787 (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap aux_sym_7787 E) = (algebraMap aux_sym_7787 F).comp (RingHom.id aux_sym_7787) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply aux_sym_7787 E F c).symm
  have h0 : ∑ j, aux_sym_198 aux_sym_7787 (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [aux_eq_lem_4813, h, add_neg_cancel]
  have h1 := (hM aux_sym_7787 E aux_sym_7787 F (RingHom.id aux_sym_7787) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [aux_eq_lem_4813, add_neg_eq_zero] at h1
  exact h1

theorem valuation_alg_hom_exists_of_comap_lem (hM : AuxNs2730) (hV : AuxNs5178) (hP : AuxNs2618) (hF : AuxNs2402) {E F : Type}
    [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] [Algebra E F] [IsScalarTower aux_sym_7787 E F]
    [FiniteDimensional E F] {s : aux_sym_3292} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : AuxNs3083 s v') (hT : AuxNs564 v' T) (hω : aux_sym_198 aux_sym_7787 φ x = aux_sym_198 aux_sym_7787 ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → AuxNs6535 E v y) :
    ∃ v : Valuation F ℝ≥0, valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, aux_sym_6589⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext aux_sym_6589
  have he := hy v hc
  have aux_sym_7039 := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, aux_sym_7039, algebraMap E F ∘ T, algebraMap E F ψ, hfr, aux_lem_3786 hM hω, aux_sym_6589 ψ⟩

theorem alg_hom_ne_zero_of_valuation_nnreal_lem_3 {E : Type} [Field E] [Algebra aux_sym_7787 E] {s : aux_sym_3292} {v : Valuation E ℝ≥0}
    (aux_sym_6589 : AuxNs3083 s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : aux_sym_7787, k ≠ 0 ∧ v (f * (algebraMap aux_sym_7787 E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, aux_sym_1515⟩ := aux_sym_6589.level {f}
  obtain ⟨m, hm⟩ := aux_sym_1515 f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, aux_sym_6142, ?_⟩
  rw [map_mul, map_inv₀, map_pow, aux_sym_6589.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem alg_hom_eq_lem_125 {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem ne_zero_of_nnreal_lem_3 (hC : AuxNs930) (s : aux_sym_3292) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : aux_sym_7787, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem aux_lem_16734 (hK : AuxNs5832) (hW : valuationFinrankAlgHomDef) (hN : valuationAlgHomNnrealDef_26) (hE : AuxNs3285) :
    AuxNs3760 := by
  unfold AuxNs3760 Lift auxDef_7897
  intro hB hM hV hC hP hF hX hS hD h_step_50015 h_step_18403 E F _ _ _ _ _ _ s l g φ x σ t hl aux_sym_8921 hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (aux_sym_8921 ▸ hl.pos)
  obtain ⟨v, t₀, hn, h_step_36891⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t₀ ∧ t < t₀ := by
    simp only [valuationEnnrealNnrealDef, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have aux_sym_6589 := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le h_step_36891
  obtain ⟨ζ, z₀, hζ, hz₀, h_step_14501, ⟨f₀, hf₀⟩, h_step_46349⟩ := hK E F l σ hl aux_sym_8921 hσ
  have h_step_14990 : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, aux_sym_6142, hf1⟩ := alg_hom_ne_zero_of_valuation_nnreal_lem_3 aux_sym_6589 h_step_14990 hl.pos
  obtain ⟨h_step_22632, hgen⟩ := alg_hom_eq_lem_125 (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap aux_sym_7787 E)).2 aux_sym_6142)) h_step_14501 h_step_46349
  set z := z₀ * algebraMap E F (algebraMap aux_sym_7787 E k)⁻¹ with h_step_4499
  set f := f₀ * (algebraMap aux_sym_7787 E k ^ l)⁻¹ with h_step_21895
  have hzf : z ^ l = algebraMap E F f := by
    rw [h_step_4499, h_step_21895, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases aux_sym_2101 : l = s.p
  swap
  ·
    have aux_sym_2961 : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 aux_sym_2101
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → AuxNs6535 E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, alg_hom_eq_of_valuation_nnreal_lem_3 hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap aux_sym_7787 F), alg_hom_eq_of_valuation_nnreal_lem_6 aux_sym_6589 hw, aux_sym_2961]
      refine of_valuation_poly_lem_4 (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, aux_sym_8921])
        (aux_sym_8921 ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [alg_hom_eq_of_valuation_nnreal_lem_3 hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := valuation_alg_hom_exists_of_comap_lem hM hV hP hF aux_sym_6589 hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact h_step_36891.le
    · rw [one_pow]; exact aux_sym_10893 s.v l
  ·
    subst aux_sym_2101
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have h_step_37938 : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have h_step_20981 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd h_step_37938 (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := ne_zero_of_nnreal_lem_3 hC s ((div_lt_one ht₀).2 h_step_36891) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right h_step_20981 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ h_step_37938)
    have h_step_44942 : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, h_step_23650, h_step_49023⟩ := hD E s v g T f ζ R aux_sym_6589 hT.aux_sym_4098 hf1 hζ hR
    have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at h_step_23650
    obtain ⟨h_step_42852, h_step_9645⟩ := alg_hom_eq_lem_125 (σ := σ) (inv_ne_zero aux_sym_8602) h_step_22632 hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have h_step_43662 : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, h_step_23650, one_pow, div_one]
    rcases h_step_49023 with h_step_18966 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have h_step_43690 : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ h_step_36891))
      obtain ⟨v', T', k', hv', hT', h_step_22505, hψ', hk', h_step_42453⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT h_step_43690 h_step_18966 hR1 hc0 hc1
      obtain ⟨-, h_step_40845⟩ := alg_hom_eq_lem_125 (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap aux_sym_7787 E)).2 hk')) h_step_42852 h_step_9645
      have h_step_28786 : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap aux_sym_7787 E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap aux_sym_7787 E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          AuxNs6535 E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap aux_sym_7787 E k')⁻¹ - 1) /
            algebraMap aux_sym_7787 F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ aux_sym_8921 (alg_hom_eq_of_valuation_nnreal_lem_6 hv' hw) hζ h_step_40845 h_step_28786 ?_
        rw [← map_one (algebraMap E F), ← map_sub, alg_hom_eq_of_valuation_nnreal_lem_3 hw]
        exact h_step_42453.trans h_step_44942
      obtain ⟨w, hw⟩ := valuation_alg_hom_exists_of_comap_lem hM hV hP hF hv' hT' (hω.trans h_step_22505) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact h_step_37938.le
    ·
      obtain ⟨w, hw, h_step_38827⟩ := hW hB hM hC hV hX h_step_50015 h_step_18403 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' aux_sym_8921 hT hω hζ
        h1 h2 hu hnp h_step_43662 hfu hz₂ h_step_42852
      have h_step_51377 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one h_step_51377).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right h_step_36891.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ h_step_51377).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ h_step_51377]
        exact h_step_38827 y

end Lift

public theorem aux_sym_2086 : AuxNs3760 :=
  Lift.aux_lem_16734 Lift.aux_lem_14763 Lift.aux_lem_32786 Lift.aux_lem_10637 Lift.aux_lem_12574

end aux_sym_5167.aux_sym_6953.Dual
