import Proofs.NumberField.NumberFieldPlaceMvpoly142

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module

namespace AuxNs3408

theorem finset_sum_eq_zero_lem_5 {A B : Type} (below : B → A) (t : A → Finset B)
    (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra aux_sym_8036
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 aux_sym_8036, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ aux_sym_8036 => hg.mem_toFinset.2 aux_sym_8036]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]

theorem log_lem_31 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])

end AuxNs3408

open AuxNs3408 in
theorem aux_lem_3286 : AuxNs3408 := by
  intro h_step_25143 hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, h_step_23817⟩, hinf⟩ := h_step_25143 k L (algebraMap k L)
  choose t ht aux_sym_8921 using h_step_23817
  have h_step_40333 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have h_step_29554 : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have aux_sym_5417 := log_lem_31 hM
  obtain ⟨S, hS0, h_step_53826⟩ := finset_sum_eq_zero_lem_5 below t ht (fun W => β W + Real.log (W M))
      ((hβ.union aux_sym_5417).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C aux_sym_9176 =>
                     ⟨fun w h_step_6662 => ?_, fun w hw => ?_⟩⟩
  · have h_step_47938 : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have h_step_42457 : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L,
            (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, h_step_47938, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L,
            (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [h_step_42457, ← Finset.mul_sum, h_step_53826, finsum_add_distrib hβ aux_sym_5417, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 aux_sym_9176
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : AuxNs144 (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C aux_sym_9176).1 w W hU h_step_6662
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤
        -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast aux_sym_8921 w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ h_step_29554.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 aux_sym_9176
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) =
        w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by
          rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C aux_sym_9176).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have h_step_30850 : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos h_step_29554 (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd,
              mul_div_cancel_right₀ _ hw0.ne']

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module IsDedekindDomain aux_sym_5167.aux_sym_10058

namespace AuxNs5035

theorem iff_of_number_field_place_lem_4 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K}
    (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have aux_sym_6589 : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp aux_sym_6589, WithZero.exp_zero,
      ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem aux_sym_95 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : numberFieldPlaceAlgHomDef_3 k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (iff_of_number_field_place_lem_4 w aux_sym_5293).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (iff_of_number_field_place_lem_4 P ((map_ne_zero _).2 aux_sym_5293)).1 hlt
  rw [hPe] at h
  exact h

theorem aux_sym_4864 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem aux_lem_20938 (hR : AuxNs2122) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : numberFieldPlaceAlgHomDef_3 k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have aux_sym_5417 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * numberFieldFinrankLogDef_102 F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have h_step_12338 : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (aux_sym_4864 P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ h_step_12338
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * numberFieldFinrankLogDef_102 F) / Real.log 2)
  rw [div_le_iff₀ aux_sym_5417] at hc
  push_cast at hle
  nlinarith

end AuxNs5035

open AuxNs5035 in
theorem aux_lem_28858 : AuxNs5035 := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union
      (aux_lem_20938 hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, numberFieldPlaceIdealDef_7] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with aux_sym_1538 hc
  · right
    have aux_sym_8036 : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have h_step_9762 := aux_sym_95 he P
    have : e P ≠ 1 := fun h => aux_sym_8036 (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact aux_sym_1538

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One

namespace AuxNs2148

private lemma sum_eq_of_number_field_mvpoly_lem_2 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k)
    (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * auxDef_7086 t (v b) f := by
  simp only [auxDef_7086, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma le_of_number_field_place_lem_20 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
    (C : Matrix (Fin s) (Fin s) k)
    (hSB : AuxNs5515) (hG : numberFieldMvpolyMatrixDef_41 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (AuxNs336 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, h_step_35866, h_step_19722⟩ := hG
  have aux_sym_10077 : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := h_step_35866 (C b)
  rw [← aux_sym_10077] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have aux_sym_5417 : ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (aux_sym_10132 k d x₀) f = 0
    · simp [auxDef_7086, hz]
    obtain ⟨l, -, hV⟩ := h_step_19722 f hf hz
    have hsum : auxDef_7086 (aux_sym_10132 k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [aux_sym_10077, sum_eq_of_number_field_mvpoly_lem_2]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) aux_sym_5417).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end AuxNs2148

open AuxNs2148 in
theorem aux_lem_20658 : AuxNs2148 := by
  intro hSB h_step_24698 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have aux_sym_6395 := h_step_24698 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (AuxNs336 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          InfinitePlace.norm_embedding_eq]
      exact le_of_number_field_place_lem_20 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at aux_sym_6395
  exact aux_sym_6395

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One

namespace AuxNs2511

variable {k : Type} [Field k] {d s : ℕ}

theorem sum_eq_of_matrix_lem_33 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_matrix_lem_20 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k)
    (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem sum_eq_of_mvpoly_matrix_lem_3 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k)
    (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t ((C * v) b) f = ∑ b', C b b' * auxDef_7086 t (v b') f := by
  simp only [auxDef_7086, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem of_number_field_place_lem {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : AuxNs1104)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : AuxNs144 (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : auxDef_100 P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : AuxNs144 (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end AuxNs2511

open AuxNs2511 in
theorem aux_lem_30665 : AuxNs2511 := by
  intro h_step_24698 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ aux_sym_7170 W w P m C hG h_step_21275 hW hψ h_step_27805
  obtain ⟨-, -, -, -, h_step_35866, h_step_19722⟩ := hG
  have hentry : ∀ b a, P a (AuxNs336 x₀ ((C * v) b)) ≤
      Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, aux_sym_446⟩ := h_step_27805 b
    refine h_step_21275 (P a) w ((C * v) b) c e (of_number_field_place_lem hB (ψ a) W w (P a) (m a) hW (hψ a))
        (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_step_35866 fun b' => t * C b b'
      exact ⟨γ, by rwa [sum_eq_of_matrix_lem_33]⟩
    · intro f hf aux_sym_706
      obtain ⟨l, hxl, hVl⟩ := h_step_19722 f hf aux_sym_706
      have h1 : (C * V) b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) ((C * v) b) f := by
        rw [sum_eq_of_matrix_lem_20, sum_eq_of_mvpoly_matrix_lem_3]
        simp only [hVl]
      have h2 := aux_sym_446 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_step_24698 L W.val s (Matrix.of fun b a => ψ a (AuxNs336 x₀ ((C * v) b)))
    (fun a => (Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (AuxNs336 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField

namespace AuxNs1937

variable {F : Type} [Field F] [NumberField F]

theorem eq_of_place_lem_11 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log, order, neg_neg]
  push_cast
  rfl

theorem ideal_lt_lem (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)

theorem ideal_le_of_place_lem_2 (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := ideal_lt_lem P
  rw [eq_of_place_lem_11 P hz, eq_of_place_lem_11 P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm
        P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)

end AuxNs1937

theorem aux_lem_7271 : AuxNs1937 :=
  fun _ _ _ P => ⟨fun _ hz => AuxNs1937.eq_of_place_lem_11 P hz, fun _ _ hz h =>
      AuxNs1937.ideal_le_of_place_lem_2 P hz h⟩

end aux_sym_5167.AuxNs108

end
