import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.Prime.PrimeCoprimeFinsetEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs2877

open NumberField IsDedekindDomain

noncomputable section

section AuxNs2209

variable {F : Type} [Field F] [NumberField F]

theorem finrank_ideal_le_of_finset_lem_4 (m : ℕ) (hm : 0 < m) (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ v' _ aux_sym_8036
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne v.isMaximal v'.isMaximal
        (fun h => aux_sym_8036 (HeightOneSpectrum.ext h))
    · intro v aux_sym_6589
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact hs v aux_sym_6589
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h2
  have h3 := Nat.le_of_dvd (pow_pos hm _) h2
  have hpos : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v _
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  rw [← Real.log_prod hpos, ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun v aux_sym_6589 => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos v aux_sym_6589).symm)
  · exact_mod_cast h3

theorem place_ideal_lem_2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ((FinitePlace.mk v) x)⁻¹ =
      ((-(WithZero.log (v.valuation F x)) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have aux_sym_6589 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589]
  have : (WithZero.unzero aux_sym_6589).toAdd = WithZero.log (v.valuation F x) := by
    revert aux_sym_6589
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this]
  push_cast
  rw [Real.log_inv, Real.log_zpow]
  ring

end AuxNs2209

section Cyclic

theorem card_eq_lem_181 {G : Type*} [AddCommGroup G] (g : G) (N : ℕ) (hg : addOrderOf g = N)
    (hN : 0 < N) (H : AddSubgroup G) (hH : H ≤ AddSubgroup.zmultiples g) :
    H = AddSubgroup.zmultiples ((N / Nat.card H) • g) := by
  have hcg : Nat.card (AddSubgroup.zmultiples g) = N := by rw [Nat.card_zmultiples, hg]
  have : Finite (AddSubgroup.zmultiples g) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hH)
  have hdvd : Nat.card H ∣ N := hcg ▸ AddSubgroup.card_dvd_of_le hH
  obtain ⟨k, hk⟩ := hdvd
  have hα : 0 < Nat.card H := Nat.card_pos
  have h_step_17142 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have h_step_35146 : N / Nat.card H = k := by rw [hk, Nat.mul_div_cancel_left _ hα]
  rw [h_step_35146]
  have hcard : Nat.card (AddSubgroup.zmultiples (k • g)) = Nat.card H := by
    rw [Nat.card_zmultiples, addOrderOf_nsmul' g h_step_17142.ne', hg, hk,
      Nat.gcd_eq_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ h_step_17142]
  have : Finite (AddSubgroup.zmultiples (k • g)) := Nat.finite_of_card_ne_zero (by omega)
  refine AddSubgroup.eq_of_le_of_card_ge (H := H) ?_ hcard.le
  intro x hx
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hH hx)
  have h0 : (Nat.card H) • (j • g) = 0 := by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨j • g, hx⟩)
    exact congrArg Subtype.val this
  have h1 : ((Nat.card H : ℤ) * j) • g = 0 := by
    rw [mul_zsmul, natCast_zsmul]; exact h0
  have h2 : ((Nat.card H : ℤ) * (k : ℤ)) ∣ (Nat.card H : ℤ) * j := by
    have := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr h1
    rw [hg, hk] at this
    exact_mod_cast this
  have h3 : (k : ℤ) ∣ j := (mul_dvd_mul_iff_left (by exact_mod_cast hα.ne')).mp h2
  obtain ⟨t, rfl⟩ := h3
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, by rw [mul_comm, mul_zsmul, natCast_zsmul]⟩

end Cyclic

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F.AuxNs2877
open aux_sym_8266

open NumberField IsDedekindDomain

noncomputable section

theorem ideal_log_le_lem_6 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem lt_of_number_field_lem_8 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (t : F)
    (h : v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1) :
    v.valuation F t < 1 ∨ v.valuation F (1 - t) < 1 ∨ v.valuation F t⁻¹ < 1 := by
  rcases lt_trichotomy (v.valuation F t) 1 with h1 | h1 | h1
  · exact Or.inl h1
  · right; left
    have h2 : v.valuation F (1 - t) ≠ 1 := by
      rcases h with h | h
      · exact absurd h1 h
      · exact h
    have h3 : v.valuation F (1 - t) ≤ 1 := by
      have := (v.valuation F).map_sub 1 t
      rw [map_one, h1, max_self] at this
      exact this
    exact lt_of_le_of_ne h3 h2
  · right; right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1

theorem finrank_log_le_of_number_field_lem_35 (F : Type) [Field F] [NumberField F] (t : F) (m : ℕ) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hB1 : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F (1 - t) < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hC : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t⁻¹ < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B) :
    numberFieldFinrankLogDef_59 F t ≤ Real.log m + 3 * B / (Module.finrank ℚ F : ℝ) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_27957 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  unfold numberFieldFinrankLogDef_59 numberFieldIdealProdDef_2
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
    if v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1
    with hf
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset) (by simp)]
    set s := hfin.toFinset with hs
    have h_step_21078 : ∀ v ∈ s, v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 := by
      intro v aux_sym_6589
      rw [hs, Set.Finite.mem_toFinset, Function.mem_mulSupport] at aux_sym_6589
      by_contra hcon
      exact aux_sym_6589 (by rw [hf]; simp only [hcon, if_false])
    have aux_sym_8200 : ∏ v ∈ s, f v = ∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.prod_congr rfl (fun v aux_sym_6589 => by rw [hf]; simp only [h_step_21078 v aux_sym_6589, if_true])
    have aux_sym_8036 : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      intro v _
      exact_mod_cast
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
    rw [aux_sym_8200, Real.log_prod aux_sym_8036]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => (m : 𝓞 F) ∈ v.asIdeal)]
    set s2 := s.filter (fun v => ¬ (m : 𝓞 F) ∈ v.asIdeal) with aux_sym_4074
    have h1 := finrank_ideal_le_of_finset_lem_4 m hm (s.filter (fun v => (m : 𝓞 F) ∈ v.asIdeal))
      (fun v aux_sym_6589 => (Finset.mem_filter.mp aux_sym_6589).2)
    have hsA := hA (s2.filter (fun v => v.valuation F t < 1))
      (fun v aux_sym_6589 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp aux_sym_6589).1).2, (Finset.mem_filter.mp aux_sym_6589).2⟩)
    have hsB := hB1 (s2.filter (fun v => v.valuation F (1 - t) < 1))
      (fun v aux_sym_6589 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp aux_sym_6589).1).2, (Finset.mem_filter.mp aux_sym_6589).2⟩)
    have hsC := hC (s2.filter (fun v => v.valuation F t⁻¹ < 1))
      (fun v aux_sym_6589 => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp aux_sym_6589).1).2, (Finset.mem_filter.mp aux_sym_6589).2⟩)
    rw [Finset.sum_filter] at hsA hsB hsC
    have h2 : ∑ v ∈ s2, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ s2, ((if v.valuation F t < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F (1 - t) < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F t⁻¹ < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v aux_sym_6589
      have hb := lt_of_number_field_lem_8 v t (h_step_21078 v (Finset.mem_filter.mp aux_sym_6589).1)
      have h0 := ideal_log_le_lem_6 v
      rcases hb with h | h | h
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    rw [div_le_iff₀ hd]
    have : (Real.log m + 3 * B / (Module.finrank ℚ F : ℝ)) * (Module.finrank ℚ F : ℝ) =
        (Module.finrank ℚ F : ℝ) * Real.log m + 3 * B := by
      field_simp
    rw [this]
    linarith
  · rw [finprod_of_infinite_mulSupport hfin, Real.log_one, zero_div]
    have : 0 ≤ 3 * B / (Module.finrank ℚ F : ℝ) := by positivity
    linarith

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F.AuxNs2877

open aux_sym_8266 aux_sym_8266.F NumberField IsDedekindDomain

noncomputable section

section Frames

variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem aux_ne_zero_lem_496 [CharZero K] (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem aux_eq_lem_11195 [CharZero K] (fr : Frame W) : fr.auxDef_1484.lam = 1 - fr.lam := by
  have h1 := aux_ne_zero_lem_496 fr
  have h_step_48525 : fr.e 0 - fr.e 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have he : fr.auxDef_1484.e = ![fr.e 1, fr.e 0, fr.e 2] := by
    funext i
    fin_cases i <;> simp [Frame.auxDef_1484, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem aux_eq_lem_475 [CharZero K] (fr : Frame W) : fr.auxDef_4195.lam = fr.lam⁻¹ := by
  have he : fr.auxDef_4195.e = ![fr.e 0, fr.e 2, fr.e 1] := by
    funext i
    fin_cases i <;> simp [Frame.auxDef_4195, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp

variable [NumberField K]

theorem aux_sym_3040 (fr : Frame W) : fr.auxDef_1484.aux_sym_5451 = 1 - fr.aux_sym_5451 :=
  Subtype.ext (by simp [Frame.aux_sym_5451, aux_eq_lem_11195])

theorem aux_sym_8769 (fr : Frame W) : fr.auxDef_4195.aux_sym_5451 = fr.aux_sym_5451⁻¹ :=
  Subtype.ext (by simp [Frame.aux_sym_5451, aux_eq_lem_475])

theorem aux_eq_lem_4127 (fr : Frame W) : aux_decl_372 fr.aux_sym_5451 = aux_decl_372 fr.lam :=
  (aux_sym_8266.G.ring_hom_eq_lem_32 (aux_sym_7328 W) (AlgebraicClosure K) (algebraMap (aux_sym_7328 W) (AlgebraicClosure K))
    fr.aux_sym_5451).symm

end Frames

theorem log_le_of_number_field_lem_27 {F : Type} [Field F] [NumberField F] (x : F) :
    aux_decl_372 (1 - x) ≤ aux_decl_372 x + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) x
  rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank, aux_sym_8266.G.number_field_finrank_eq_lem,
    aux_sym_8266.G.number_field_finrank_eq_lem] at h
  nlinarith

theorem eq_of_number_field_lem_58 {F : Type} [Field F] [NumberField F] (x : F) : aux_decl_372 x⁻¹ = aux_decl_372 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_inv x
  rw [aux_sym_8266.G.number_field_finrank_eq_lem, aux_sym_8266.G.number_field_finrank_eq_lem] at h
  exact mul_left_cancel₀ hd.ne' h

theorem of_weierstrass_number_field_lem_12
    (h_step_39021 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : aux_sym_3628 W), AuxNs1802 W N T → ∀ (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (aux_sym_7328 W)))),
        (∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (aux_sym_7328 W)) ∉ v.asIdeal ∧ v.valuation (aux_sym_7328 W) fr.aux_sym_5451 < 1) →
          ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (aux_sym_7328 W) : ℝ) *
              (2 * aux_decl_372 fr.lam + 20 * Real.log (2 * N))) :
    weierstrassNumberFieldLogDef := by
  intro K _ _ W _ N T hS fr
  have hN : 0 < N := hS.1
  have hd : (0 : ℝ) < Module.finrank ℚ (aux_sym_7328 W) := by exact_mod_cast Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_3331 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_step_15430 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ aux_decl_372 fr.lam := by
    rw [← aux_eq_lem_4127, aux_decl_372]
    unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
    split_ifs with h
    · apply Real.log_nonneg
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · simp
  have h_step_11388 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set B : ℝ := 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (aux_sym_7328 W) : ℝ) *
    (2 * fr.H + 20 * Real.log (2 * N)) with h_step_18648
  have h_step_14151 : ∀ x : ℝ, x ≤ 2 * fr.H →
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * (x + 20 * Real.log (2 * N)) ≤ B := by
    intro x hx
    rw [h_step_18648]
    apply mul_le_mul_of_nonneg_left (by linarith)
    positivity
  have hB0 : 0 ≤ B := by
    rw [h_step_18648]; unfold Frame.H; positivity
  have key := finrank_log_le_of_number_field_lem_35 (aux_sym_7328 W) fr.aux_sym_5451 (2 * N) (by omega) B hB0 ?_ ?_ ?_
  · have : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * N) := by push_cast; rfl
    rw [this] at key
    refine le_trans key (le_of_eq ?_)
    rw [h_step_18648]
    field_simp
    ring
  · intro s hs
    refine le_trans (h_step_39021 K W N T hS fr s hs) (h_step_14151 _ ?_)
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (aux_sym_7328 W)) ∉ v.asIdeal ∧
        v.valuation (aux_sym_7328 W) fr.auxDef_1484.aux_sym_5451 < 1 := by
      intro v aux_sym_6589; rw [aux_sym_3040]; exact hs v aux_sym_6589
    refine le_trans (h_step_39021 K W N T hS fr.auxDef_1484 s hs') (h_step_14151 _ ?_)
    have h1 : aux_decl_372 fr.auxDef_1484.lam ≤ aux_decl_372 fr.lam + Real.log 2 := by
      rw [← aux_eq_lem_4127, ← aux_eq_lem_4127, aux_sym_3040]; exact log_le_of_number_field_lem_27 _
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (aux_sym_7328 W)) ∉ v.asIdeal ∧
        v.valuation (aux_sym_7328 W) fr.auxDef_4195.aux_sym_5451 < 1 := by
      intro v aux_sym_6589; rw [aux_sym_8769]; exact hs v aux_sym_6589
    refine le_trans (h_step_39021 K W N T hS fr.auxDef_4195 s hs') (h_step_14151 _ ?_)
    have h1 : aux_decl_372 fr.auxDef_4195.lam = aux_decl_372 fr.lam := by
      rw [← aux_eq_lem_4127, ← aux_eq_lem_4127, aux_sym_8769]; exact eq_of_number_field_lem_58 _
    unfold Frame.H; linarith

end

end aux_sym_8266.F.AuxNs2877

namespace aux_sym_8266.F.AuxNs2877

open aux_sym_8266 aux_sym_8266.F NumberField IsDedekindDomain

noncomputable section

section h_step_11404

variable {F : Type} [Field F] [NumberField F]

theorem place_eq_lem_8 (v : HeightOneSpectrum (𝓞 F)) (x : F) : Core.numberFieldDef_19 v x = (FinitePlace.mk v) x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]

theorem aux_lt_lem_344 (v : HeightOneSpectrum (𝓞 F)) {x : F} (h : v.valuation F x < 1) :
    Core.numberFieldDef_19 v x < 1 := by
  have h1 := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) h
  rw [map_one] at h1
  show (NumberField.HeightOneSpectrum.adicAbv F v) x < 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem aux_eq_lem_14622 (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (h : (m : 𝓞 F) ∉ v.asIdeal) :
    Core.numberFieldDef_19 v (m : F) = 1 := by
  have h1 : v.valuation F (m : F) = 1 := by
    have : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by simp
    rw [this, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  show (NumberField.HeightOneSpectrum.adicAbv F v) (m : F) = 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def, h1, map_one]
  rfl

theorem le_of_finset_lem_104 (s : Finset (HeightOneSpectrum (𝓞 F))) (γ : F) (hγ : γ ≠ 0) (c : ℝ)
    (hc : 0 < c) (h : ∀ v ∈ s, Core.numberFieldDef_19 v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c)) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (1 / c) * ((Module.finrank ℚ F : ℝ) * aux_decl_372 γ) := by
  have aux_sym_2202 : ∀ v ∈ s, c * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    intro v aux_sym_6589
    have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.pos_of_ne_zero this
    have hpos : 0 < (FinitePlace.mk v) γ := FinitePlace.pos_iff.mpr hγ
    have h1 := h v aux_sym_6589
    rw [place_eq_lem_8] at h1
    rw [Real.log_inv]
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_rpow hN] at h2
    linarith
  have hsum : c * ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ v ∈ s, Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum aux_sym_2202
  have h_step_13798 : Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
    fun a b hab => FinitePlace.mk_eq_iff.mp hab
  have hG := aux_sym_8266.G.aux_lem_27733 F (s.map ⟨FinitePlace.mk, h_step_13798⟩) γ
  rw [Finset.sum_map] at hG
  simp only [Function.Embedding.coeFn_mk] at hG
  rw [aux_sym_8266.G.number_field_finrank_eq_lem] at hG
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

theorem ideal_log_le_of_finset_lem_6 (s : Finset (HeightOneSpectrum (𝓞 F))) (D : Finset ℕ)
    (P : HeightOneSpectrum (𝓞 F) → ℕ → Prop) [∀ v a, Decidable (P v a)]
    (hP : ∀ v ∈ s, ∃ a ∈ D, P v a) (X : ℝ)
    (hX : ∀ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ D.card * X := by
  have h1 : ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v aux_sym_6589
    obtain ⟨a, ha, hPa⟩ := hP v aux_sym_6589
    have hnn : ∀ b ∈ D, 0 ≤ (if P v b then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
      intro b _; split_ifs
      · exact ideal_log_le_lem_6 v
      · exact le_refl 0
    have := Finset.single_le_sum hnn ha
    simp only [hPa, if_true] at this
    exact this
  have h2 : ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ _a ∈ D, X := Finset.sum_le_sum hX
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end h_step_11404

theorem card_le_lem_267 (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hu : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have aux_sym_10106 : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hG : (N.divisors.card : ℝ) ^ 3 ≤ 64 * N := by exact_mod_cast aux_sym_8266.G.aux_lem_1056 N
  rw [← aux_sym_10106] at hG
  have : (N.divisors.card : ℝ) ^ 3 ≤ (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by
    calc (N.divisors.card : ℝ) ^ 3 ≤ 64 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := hG
      _ = (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this

theorem finrank_ideal_le_of_weierstrass_lem
    (h_step_5589 : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : aux_sym_3628 W), AuxNs1802 W N T → ∀ fr : Frame W, ∀ v : HeightOneSpectrum (𝓞 (aux_sym_7328 W)),
        Core.numberFieldDef_19 v (2 * (N : aux_sym_7328 W)) = 1 → Core.numberFieldDef_19 v fr.aux_sym_5451 < 1 →
        ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α) ∈ aux_sym_7328 W,
          V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α) ≠ 0 ∧
          Core.numberFieldDef_19 v (⟨V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α), hγ⟩ : aux_sym_7328 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            aux_decl_372 (V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α)) ≤ 2 * aux_decl_372 fr.lam + 20 * Real.log (2 * N))
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : aux_sym_3628 W) (hS : AuxNs1802 W N T) (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (aux_sym_7328 W))))
    (hs : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (aux_sym_7328 W)) ∉ v.asIdeal ∧ v.valuation (aux_sym_7328 W) fr.aux_sym_5451 < 1) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (aux_sym_7328 W) : ℝ) *
        (2 * aux_decl_372 fr.lam + 20 * Real.log (2 * N)) := by
  classical
  have hN : 0 < N := hS.1
  set u : ℝ := (N : ℝ) ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have aux_sym_10106 : u ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hsq : Real.sqrt N = u ^ 3 := by
    rw [← aux_sym_10106, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hneg : (N : ℝ) ^ (-(1 / 6 : ℝ)) = u⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hd : (0 : ℝ) < Module.finrank ℚ (aux_sym_7328 W) := by exact_mod_cast Module.finrank_pos
  set Y : ℝ := 2 * aux_decl_372 fr.lam + 20 * Real.log (2 * N) with hY
  set X : ℝ := (1 / (u ^ 3 / 2)) * ((Module.finrank ℚ (aux_sym_7328 W) : ℝ) * Y) with hX
  let P : HeightOneSpectrum (𝓞 (aux_sym_7328 W)) → ℕ → Prop := fun v α =>
    α ∣ N ∧ ∃ hγ : V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α) ∈ aux_sym_7328 W,
          V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α) ≠ 0 ∧
          Core.numberFieldDef_19 v (⟨V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α), hγ⟩ : aux_sym_7328 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            aux_decl_372 (V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T α)) ≤ 2 * aux_decl_372 fr.lam + 20 * Real.log (2 * N)
  have hP : ∀ v ∈ s, ∃ a ∈ N.divisors, P v a := by
    intro v aux_sym_6589
    have h_step_16116 : Core.numberFieldDef_19 v (2 * (N : aux_sym_7328 W)) = 1 := by
      have := aux_eq_lem_14622 v (2 * N) (hs v aux_sym_6589).1
      push_cast at this
      exact this
    obtain ⟨α, h_step_55383, h_step_12352⟩ := h_step_5589 K W N T hS fr v h_step_16116 (aux_lt_lem_344 v (hs v aux_sym_6589).2)
    exact ⟨α, Nat.mem_divisors.mpr ⟨h_step_55383, hN.ne'⟩, h_step_55383, h_step_12352⟩
  have h_step_42629 : ∀ a ∈ N.divisors,
      ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X := by
    intro a _
    by_cases aux_sym_8036 : (s.filter (fun v => P v a)).Nonempty
    · obtain ⟨v0, aux_sym_10642⟩ := aux_sym_8036
      obtain ⟨_, hγ, h_step_29846, _, hh⟩ := (Finset.mem_filter.mp aux_sym_10642).2
      have h_step_36558 : (⟨V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T a), hγ⟩ : aux_sym_7328 W) ≠ 0 := by
        intro h; apply h_step_29846; exact congrArg Subtype.val h
      have hfb := le_of_finset_lem_104 (s.filter (fun v => P v a)) ⟨V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T a), hγ⟩ h_step_36558
        (u ^ 3 / 2) (by positivity) (by
          intro v aux_sym_6589
          obtain ⟨_, hγ', _, hb, _⟩ := (Finset.mem_filter.mp aux_sym_6589).2
          rw [← hsq]; exact hb)
      have hh' : aux_decl_372 (⟨V.aux_sym_9676 fr.lam (fr.aux_sym_10149 N T a), hγ⟩ : aux_sym_7328 W) ≤ Y := by
        rw [← aux_sym_8266.G.ring_hom_eq_lem_32 (aux_sym_7328 W) (AlgebraicClosure K) (algebraMap (aux_sym_7328 W) (AlgebraicClosure K))]
        exact hh
      refine le_trans hfb ?_
      rw [hX]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hh' hd.le
    · rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      rw [aux_sym_8036, Finset.sum_empty, hX]
      have h_step_33655 : 0 ≤ Y := by
        have hh : 0 ≤ aux_decl_372 fr.lam := by
          rw [← aux_eq_lem_4127, aux_decl_372]
          unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
          split_ifs with h
          · apply Real.log_nonneg
            exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
          · simp
        have : 0 ≤ Real.log (2 * N) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                              linarith)
        rw [hY]; positivity
      positivity
  have hg := ideal_log_le_of_finset_lem_6 s N.divisors P hP X h_step_42629
  have ht := card_le_lem_267 N hN
  rw [← hu] at ht
  refine le_trans hg ?_
  have h_step_54353 : 0 ≤ X := by
    have := h_step_42629 1 (Nat.mem_divisors.mpr ⟨one_dvd N, hN.ne'⟩)
    exact le_trans (Finset.sum_nonneg (fun v _ => ideal_log_le_lem_6 v)) this
  calc (N.divisors.card : ℝ) * X ≤ 4 * u ^ 2 * X := mul_le_mul_of_nonneg_right ht h_step_54353
    _ = 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * Y := by
      rw [hneg, hX]
      field_simp
      ring

end

end aux_sym_8266.F.AuxNs2877
