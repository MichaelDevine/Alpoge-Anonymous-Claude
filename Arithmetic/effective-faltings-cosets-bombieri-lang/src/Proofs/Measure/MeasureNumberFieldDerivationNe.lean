module
public import Proofs.Measure.MeasureNumberFieldDerivation

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs3730
open NumberField Filter AuxNs289 AuxNs370 Function

theorem aux_ne_lem_254 (product : logSumDef_6) {x : ℚ} (hx : x ≠ 0) : {w | aux_sym_5179 w x ≠ 1}.Finite := by
  refine (product x hx).1.subset fun w hw h => hw ?_
  have hpos : 0 < aux_sym_5179 w x := by
    rcases w with _ | q
    · exact abs_pos.mpr (by exact_mod_cast hx)
    · have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have h0 : padicNorm (q : ℕ) x ≠ 0 := fun h0 => hx (padicNorm.zero_of_padicNorm_eq_zero h0)
      have h1 : (0 : ℚ) < padicNorm (q : ℕ) x := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm h0)
      show (0 : ℝ) < ((padicNorm (q : ℕ) x : ℚ) : ℝ)
      exact_mod_cast h1
  exact Real.eq_one_of_pos_of_log_eq_zero hpos h

theorem eventually_ne_zero_lem_11 (𝒮 : AuxNs1802) {y : 𝒮.𝔸.L} (hy : y ≠ 0) : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i y ≠ 0 := by
  filter_upwards [𝒮.𝔸.val_mul y y⁻¹, 𝒮.𝔸.val_one] with i h1 h2 h0
  rw [mul_inv_cancel₀ hy, h2, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem aux_ne_zero_lem_170 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : aux_sym_7846 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  exact h (Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk])

theorem aux_lem_4070 {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮) : X.AuxNs670 X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hg) (X.T j)
  rw [map_sum, Finset.sum_apply] at h
  simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h

theorem log_option_mem_of_finset_lem (E : Finset Nat.Primes) :
    support (fun w : Option Nat.Primes => w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) ⊆
      ↑(E.map (Function.Embedding.some)) := by
  rintro (_ | q) hw
  · simp at hw
  · by_cases hq : q ∈ E
    · simp [hq]
    · simp [hq] at hw

theorem log_option_mem_of_finset_lem_2 (E : Finset Nat.Primes) :
    (∑ᶠ w : Option Nat.Primes, w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) =
      ∑ q ∈ E, Real.log (q : ℕ) := by
  rw [finsum_eq_sum_of_support_subset _ (log_option_mem_of_finset_lem E), Finset.sum_map]
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

theorem sum_le_of_option_lem_2 {A B c g e p : Option Nat.Primes → ℝ} (h : ∀ w, A w + c w ≤ B w + g w + e w + p w)
    (hA : (support A).Finite) (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤ ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have h_step_30459 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have h_step_31712 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have h_step_44184 : (support fun w => B w + g w + e w + p w).Finite := (h_step_31712.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib h_step_31712 hp]
  exact finsum_le_finsum h_step_30459 h_step_44184 h

open Classical in
theorem aux_lem_2725 : AuxNs4075 := by
  intro _ volume product aux_sym_6266 gate quotient 𝒮 X Φ r v hΦ aux_sym_6589 ⟨b, t, h_step_42392, ht, hvt⟩
  obtain ⟨D, hD⟩ := (aux_sym_6266 𝒮 X).2 b t ht
  obtain ⟨Δ, 𝒯, P, C, hΔ, h_step_12787, hloc⟩ := quotient 𝒮 X Φ b r t D v hΦ h_step_42392 ht hD aux_sym_6589 hvt
  obtain ⟨aux_sym_4261, hCD⟩ := volume 𝒮 X Φ X.s X.D hΦ (aux_lem_4070 X)
  obtain ⟨aux_sym_8690, h_step_31245⟩ := volume 𝒮 X Φ r v hΦ aux_sym_6589
  set Y : Finset X.K := insert Δ (𝒯.biUnion fun τ => insert (aux_sym_7846 D τ) (Finset.univ.image τ)) with h_step_47949
  have hY : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, y ≠ 0 → 𝒮.𝔸.val i (X.ι y) ≠ 0 := by
    refine (eventually_all_finset Y).2 fun y _ => ?_
    by_cases hy : y = 0
    · exact Eventually.of_forall fun _ h => (h hy).elim
    · exact (eventually_ne_zero_lem_11 𝒮 ((map_ne_zero X.ι).2 hy)).mono fun _ hi _ => hi
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = ∑ᶠ w : Option Nat.Primes, if w ∈ P then C else 0 := ⟨_, rfl⟩
  have key : ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, (∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 X.D) i w)) ≤
      (∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w)) + (𝒮.η + ε) * 𝒮.J i + K0 := by
    intro ε hε
    filter_upwards [hloc, gate 𝒮 X b t D ht hD 𝒯 h_step_12787 ε hε, hY, hCD, h_step_31245, 𝒮.mass] with i hi hg h_step_23325 h_step_44711 h_step_41242 hm
    choose τ h1 h2 h3 using hi
    have hgi := hg τ fun w => ⟨h1 w, h2 w⟩
    have h_step_43902 : 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := h_step_23325 Δ (Finset.mem_insert_self _ _) hΔ
    have hsum := sum_le_of_option_lem_2 h3 h_step_44711.2.1 h_step_41242.2.1 (product _ h_step_43902).1 ?hg
      ((Finset.finite_toSet _).subset (log_option_mem_of_finset_lem _))
      ((Finset.finite_toSet P).subset fun w hw => Finset.mem_coe.2 (by by_contra h; exact hw (by simp [h])))
    case hg =>
      have one : ∀ w, ∀ y ∈ Y, y ≠ 0 → w ∉ (⋃ y ∈ (↑(Y.filter (· ≠ 0)) : Set X.K),
          {w | aux_sym_5179 w (𝒮.𝔸.val i (X.ι y)) ≠ 1}) → aux_sym_5179 w (𝒮.𝔸.val i (X.ι y)) = 1 := by
        intro w y hy hy0 hw
        by_contra h
        exact hw (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, hy0⟩)) h)
      refine (Set.Finite.biUnion (Y.filter (· ≠ 0)).finite_toSet fun y hy =>
        aux_ne_lem_254 product (h_step_23325 y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2)).subset ?_
      intro w hw
      by_contra hF
      apply hw
      have hL : aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 D (τ w)))) = 1 :=
        one w _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨τ w, h1 w, Finset.mem_insert_self _ _⟩)) (h2 w) hF
      have hk : ∀ k, aux_sym_5179 w (𝒮.𝔸.val i (X.ι (τ w k))) = 1 := fun k =>
        one w _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨τ w, h1 w,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩))
          (aux_ne_zero_lem_170 (h2 w) k) hF
      rcases w with _ | q
      · simp [hL]
      · simp [hL, hk]
    rw [(product _ h_step_43902).2.1, log_option_mem_of_finset_lem_2, ← hK0] at hsum
    linarith
  have hJ1 : ∀ᶠ i in 𝒮.U, 1 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 1
  have bound : ∀ (C' : ℝ) (S : ℕ → ℝ), (∀ᶠ i in 𝒮.U, |S i| ≤ C' * 𝒮.J i) →
      ∀ᶠ i in 𝒮.U, -C' ≤ S i / 𝒮.J i ∧ S i / 𝒮.J i ≤ C' := by
    intro C' S hS
    filter_upwards [hS, hJ1] with i hi hj
    have hpos : 0 < 𝒮.J i := by linarith
    have : |S i / 𝒮.J i| ≤ C' := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hi
    exact abs_le.1 this
  have aux_sym_879 := bound aux_sym_4261 _ (hCD.mono fun _ h => h.2.2)
  have bv := bound aux_sym_8690 _ (h_step_31245.mono fun _ h => h.2.2)
  rw [AuxNs1544.aux_sym_5624, AuxNs1544.aux_sym_10069, AuxNs1544.aux_sym_10069]
  set a : ℕ → ℝ := fun i => (∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 X.D) i w)) / 𝒮.J i with ha
  set c : ℕ → ℝ := fun i => (∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w)) / 𝒮.J i with hc
  have hvb : IsBoundedUnder (· ≤ ·) (𝒮.U : Filter ℕ) c := isBoundedUnder_of_eventually_le (bv.mono fun _ h => h.2)
  have hvc : IsCoboundedUnder (· ≤ ·) (𝒮.U : Filter ℕ) c :=
    isCoboundedUnder_le_of_eventually_le _ (bv.mono fun _ h => h.1)
  have hac : IsCoboundedUnder (· ≤ ·) (𝒮.U : Filter ℕ) a :=
    isCoboundedUnder_le_of_eventually_le _ (aux_sym_879.mono fun _ h => h.1)
  have step : ∀ ε > (0 : ℝ), limsup a 𝒮.U ≤ limsup c 𝒮.U + (𝒮.η + 2 * ε) := by
    intro ε hε
    rw [← limsup_add_const _ c _ hvb hvc]
    refine limsup_le_limsup ?_ hac (isBoundedUnder_of_eventually_le ((bv.mono fun _ h => h.2).mono
      fun _ h => add_le_add h le_rfl))
    filter_upwards [key ε hε, hJ1, 𝒮.tendsto.eventually_ge_atTop (K0 / ε)] with i hi hj hk
    have hpos : 0 < 𝒮.J i := by linarith
    have hK : K0 ≤ ε * 𝒮.J i := by
      rw [div_le_iff₀ hε] at hk
      linarith
    simp only [ha, hc]
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  by_contra aux_sym_8036
  replace aux_sym_8036 := not_le.1 aux_sym_8036
  have := step ((limsup a 𝒮.U - limsup c 𝒮.U - 𝒮.η) / 4) (by linarith)
  linarith

end aux_sym_5167.V.aux_sym_6479.AuxNs3730
