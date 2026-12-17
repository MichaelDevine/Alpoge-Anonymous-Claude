import Proofs.NumberField.NumberFieldPlaceFinrank56
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField aux_sym_5167

theorem aux_lem_14825 (h_step_38058 : numberFieldPlaceFinrankDef_49) (hTS : sumDef_195) : numberFieldPlaceMatrixDef_27 aux_decl_594 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T aux_sym_5389 y _hy a J h_step_24794 aux_sym_2090 h_step_37891 h_step_26621 aux_sym_1515 h_step_31398 aux_sym_5952
  have hN1 : 1 ≤ N := by omega
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_42370 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_4352 : 2 ≤ aux_decl_895 N t := aux_le_lem_6749 hN1
  obtain ⟨v₀⟩ := place_nonempty_lem_2 (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (aux_sym_5389 v₀).elim0)
  have h_step_208 : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (h_step_208 v).le
  have h_step_38269 : ∀ g, (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => placeDef_9 N q t hN1 aux_sym_5389 a v = g), (Ideal.absNorm
          v.maximalIdeal.asIdeal : ℝ) ^ finsetDef_64 (aux_decl_895 N t) (a v) := by
    intro g
    simp only [placeIdealFinsetDef_2, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have h_step_35535 : ∀ g, (0 : ℝ) < Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) := by
    intro g
    rw [h_step_38269]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [h_step_208 v]) _
  have h_step_17026 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) := by
    intro g
    have h : 0 < Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) := by exact_mod_cast h_step_35535 g
    exact_mod_cast h
  have h_step_33346 : ∀ g, placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g ≠ ⊥ := by
    intro g h
    have h1 := h_step_35535 g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_step_54979 : ∀ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) = ∑ v ∈ T.filter (fun
      v => placeDef_9 N q t hN1 aux_sym_5389 a v = g),
      (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_step_38269, Real.log_prod (fun v _ => (pow_pos (by linarith [h_step_208 v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_step_33949 : ∀ v ∈ T, (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v aux_sym_6589 => by
    have h2 := aux_sym_2090 v aux_sym_6589
    exact_mod_cast (aux_lem_1310 N (aux_decl_895 N t) (a v) aux_sym_4352).2.2.2 (by omega)
  have h_step_3739 : ∑ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) ≤ 6 * (d :
      ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) = ∑ v ∈ T,
          (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [h_step_54979]
          exact Finset.sum_fiberwise T (placeDef_9 N q t hN1 aux_sym_5389 a) _
      _ ≤ placeIdealLogDef_2 T a := Finset.sum_le_sum fun v aux_sym_6589 => mul_le_mul_of_nonneg_right (h_step_33949 v aux_sym_6589) (hlg
          v)
      _ ≤ _ := h_step_26621
  have h_step_38283 : ∀ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) ≤ 6 * (d :
      ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (h_step_17026 g')) (Finset.mem_univ g)).trans h_step_3739
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have h_step_3030 : 1 ≤ matrixISupDef_3 B := le_max_left _ _
  have h_step_13490 : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg h_step_3030
  have hH : matrixLogDef_2 B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixISupDef_3 B) := rfl
  have h_step_6656 : 1 ≤ matrixLogDef_2 B := by rw [hH]; linarith
  have hS0 : 0 ≤ numberFieldLogDef_27 F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_7039 : numberFieldLogDef_27 F d ≤ aux_sym_1329 d * matrixLogDef_2 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have h_step_35628 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) aux_sym_5952
  have h_step_7475 : ∀ X Y : ℕ, X ≤ 2 + aux_decl_917 N q t * d + (d + 2) * aux_decl_847 N q t * aux_decl_917 N q t +
      aux_decl_847 N q t * aux_decl_917 N q t * d + aux_decl_917 N q t + aux_decl_916 N t * aux_decl_917 N q t * d + aux_decl_916 N t * d →
      Y ≤ N + 1 → aux_sym_1329 d * X + Y ≤ aux_decl_594 N q d t u := by
    intro X Y hX hY
    unfold aux_decl_594
    have := Nat.mul_le_mul_left (aux_sym_1329 d) hX
    omega
  have h_step_26619 : ∀ X Y : ℕ, aux_sym_1329 d * X + Y ≤ aux_decl_594 N q d t u →
      (X : ℝ) * numberFieldLogDef_27 F d + Y * matrixLogDef_2 B ≤ (aux_decl_594 N q d t u : ℝ) * matrixLogDef_2 B := by
    intro X Y h
    have h1 : ((aux_sym_1329 d * X + Y : ℕ) : ℝ) * matrixLogDef_2 B ≤ (aux_decl_594 N q d t u : ℝ) * matrixLogDef_2 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * numberFieldLogDef_27 F d ≤ X * (aux_sym_1329 d * matrixLogDef_2 B) := mul_le_mul_of_nonneg_left h_step_7039
        (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_step_8908 : numberFieldLogDef_27 F d ≤ J := by
    have h := h_step_26619 1 0 (h_step_7475 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (numberFieldLogDef_27 F d) * (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) : ℝ) ^ ((1
          : ℝ) / d) :=
    fun g => aux_lem_17368 d F hd (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) (h_step_33346 g)
  choose aux_sym_10153 h_step_25903 h_step_13150 h_step_49504 using hsg
  have h_step_52169 : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {aux_sym_10153 g} = placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g * m := fun
      g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)).mpr
        (h_step_25903 g))
  choose m hm using h_step_52169
  have aux_sym_7993 : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact h_step_13150 g h1
  have h_step_10881 : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => aux_sym_7993 g (Ideal.absNorm_eq_zero_iff.mp h)
  have h_step_51096 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast h_step_10881 g
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h_step_23436 : 0 < M := by
    rw [h_step_20107]
    exact Finset.prod_pos fun g _ => by exact_mod_cast h_step_10881 g
  have h_step_21263 : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by
        simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (h_step_21263 g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [h_step_20107]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| = (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)
      : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (aux_sym_10153 g)).natAbs : ℝ) = |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_step_19705 : ∀ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ numberFieldLogDef_27 F d + Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
      g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (numberFieldLogDef_27 F d) * (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g) : ℝ) ^ ((1
        : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (h_step_17026 g) (by
          positivity))
    refine (log_le_of_ring_hom_complex_lem (aux_sym_10153 g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_step_49504 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (h_step_35535 g) _).ne', Real.log_exp,
        Real.log_rpow (h_step_35535 g)]
      ring
  have h_step_8286 : ∀ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ numberFieldLogDef_27 F d + 6 * N * J := by
    intro g
    have h1 := h_step_19705 g
    have h2 : Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_step_38283 g]
    linarith
  have h_step_23987 : ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ aux_decl_917 N q t * numberFieldLogDef_27 F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_step_3739]
    calc ∑ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ ∑ g, (numberFieldLogDef_27 F d + Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
           g)) / d) :=
          Finset.sum_le_sum fun g _ => h_step_19705 g
      _ = aux_decl_917 N q t * numberFieldLogDef_27 F d + (∑ g, Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
          g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_eq_lem_76,
              Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h_step_27957 : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * numberFieldLogDef_27 F d := by
    intro g
    have h1 := (aux_lem_16338 d F hd (aux_sym_10153 g)).1
    have hpos : 0 < |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (h_step_35535 g) (by linarith [h_step_51096 g])
    have h2 : Real.log |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (aux_sym_10153 g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (h_step_35535 g).ne' (by linarith [h_step_51096 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_step_19705 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (numberFieldLogDef_27 F d + Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) / d) =
        d * numberFieldLogDef_27 F d + Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g)) := by
      field_simp
    linarith
  have h_step_14570 : Real.log (M : ℝ) ≤ aux_decl_917 N q t * d * numberFieldLogDef_27 F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [h_step_20107, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (h_step_10881 g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : auxDef_1885 N q (aux_decl_916 N t), (d : ℝ) * numberFieldLogDef_27 F d :=
          Finset.sum_le_sum fun g _ => h_step_27957 g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_eq_lem_76, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have h_step_47385 : aux_sym_5167.aux_sym_17 M = Real.log M := by
    unfold aux_sym_5167.aux_sym_17
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : auxDef_1885 N q (aux_decl_916 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ aux_decl_916 N t * ∑ j, B g.1 i j * y b j = aux_sym_10153 g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have h_step_47652 : placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b
        j} := by
      unfold placeIdealFinsetDef_2
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_step_51869
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_step_51869 ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext
                  h))).pow
      · intro v aux_sym_6589
        obtain ⟨h_step_37996, h_step_9735⟩ := Finset.mem_filter.mp aux_sym_6589
        apply ideal_of_place_lem_5
        have hf : aux_sym_5389 v = g.1 := by rw [← h_step_9735]; rfl
        have he : (g.2 i : ℕ) = auxDef_10247 (aux_decl_895 N t) (a v) i := by rw [← h_step_9735]; rfl
        have h1 := aux_sym_1515 v h_step_37996 i b
        rw [hf] at h1
        have h_step_36424 : sumDef_149 B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞
            F) : F) := by
          simp only [sumDef_149, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_step_36424] at h1
        have aux_sym_8524 : finsetDef_64 (aux_decl_895 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [h_step_208 v]) _) (pow_le_pow_right₀ (h_step_208 v).le
            aux_sym_8524))
    have h_step_36146 : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ aux_decl_916 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have aux_sym_2075 : Ideal.span {aux_sym_10153 g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ aux_decl_916 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g ^ _)]
      exact mul_dvd_mul h_step_36146 h_step_47652
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp aux_sym_2075
  choose aux_sym_6666 h_step_17688 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ aux_decl_847 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, aux_sym_10153 g' ^ sumDef_151 N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨placeDef_9 N q t hN1 aux_sym_5389 a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (placeDef_9 N q t hN1 aux_sym_5389 a v), placeIdealFinsetDef_2 N q t hN1 T
        aux_sym_5389 a g' ^ sumDef_151 N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have aux_sym_6589 := mem_of_place_finset_lem_3 v (T.filter (fun v' => placeDef_9 N q t hN1 aux_sym_5389 a v' =
          g')) (fun v' => finsetDef_64 (aux_decl_895 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp aux_sym_6589).2.symm
    obtain ⟨z, h_step_25586, h_step_7754⟩ := SetLike.not_le_iff_exists.mp hnot
    apply le_of_place_ideal_lem v z _ _ h_step_7754
    have e1 : ∀ g', Ideal.span {aux_sym_10153 g' ^ sumDef_151 N q t g'} =
        placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g' ^ sumDef_151 N q t g' * m g' ^ sumDef_151 N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have aux_sym_2075 : Ideal.span {∏ g' ∈ Finset.univ.erase (placeDef_9 N q t hN1 aux_sym_5389 a v), aux_sym_10153 g' ^
        sumDef_151 N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (placeDef_9 N q t hN1 aux_sym_5389 a v), placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a g' ^
            sumDef_151 N q t g') *
          Ideal.span {((M ^ aux_decl_847 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (placeDef_9 N q t hN1 aux_sym_5389 a v), m g' ^ sumDef_151 N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (placeDef_9 N q t hN1 aux_sym_5389 a v), Ideal.span {((Ideal.absNorm
              (m g') : ℤ) : 𝓞 F)} ^ aux_decl_847 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (h_step_21263 g') _).trans (pow_dvd_pow _ (aux_le_lem_1905 N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ aux_decl_847 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ aux_decl_847 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, h_step_20107]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp aux_sym_2075 (Ideal.mul_mem_mul h_step_25586 (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_step_37578, h_step_33174⟩ := h_step_38058 d F hd (auxDef_1885 N q (aux_decl_916 N t)) (fun g => aux_sym_10153 g ^ sumDef_151 N q t g)
    (M ^ aux_decl_847 N q t) (fun g => pow_ne_zero _ (h_step_13150 g)) (pow_ne_zero _ h_step_23436.ne') hW

  have h_step_37189 : ∀ g, 0 ≤ aux_sym_349.aux_sym_2211 (aux_sym_10153 g) := fun g => aux_le_lem_2172 (aux_sym_10153 g)
  have hwb := aux_le_lem_8973 N q d t hN hq aux_sym_1538
  have h_step_15416 : aux_sym_5167.aux_sym_17 M ≤ (aux_decl_594 N q d t u : ℝ) * matrixLogDef_2 B := by
    have h := h_step_26619 (aux_decl_917 N q t * d) 0 (h_step_7475 _ 0 (by omega) (by omega))
    push_cast at h
    rw [h_step_47385]
    linarith
  have h_step_33507 : ∀ g, aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_step_8286 g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity)
        h_step_35628) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) h_step_35628
    linarith
  have h_step_7694 : ∀ g, aux_sym_349.aux_sym_2211 (A g) ≤ aux_sym_10538 N q d t * J := by
    intro g
    have h1 := h_step_33174 g
    have hV : ∑ g', aux_sym_349.aux_sym_2211 (aux_sym_10153 g' ^ sumDef_151 N q t g') ≤ aux_decl_847 N q t * (aux_decl_917 N q t * numberFieldLogDef_27 F d + 6
        * N * J) := by
      calc ∑ g', aux_sym_349.aux_sym_2211 (aux_sym_10153 g' ^ sumDef_151 N q t g') ≤ ∑ g', (aux_decl_847 N q t : ℝ) * aux_sym_349.aux_sym_2211 (aux_sym_10153 g') :=
            Finset.sum_le_sum fun g' _ => (aux_le_lem_3179 _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_le_lem_1905 N q t g') (h_step_37189 g'))
        _ = aux_decl_847 N q t * ∑ g', aux_sym_349.aux_sym_2211 (aux_sym_10153 g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left h_step_23987 (Nat.cast_nonneg _)
    have hx : aux_sym_5167.aux_sym_17 (M ^ aux_decl_847 N q t) ≤ aux_decl_847 N q t * (aux_decl_917 N q t * d * numberFieldLogDef_27 F d) := by
      have h_step_47676 : (1 : ℝ) ≤ ((M ^ aux_decl_847 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold aux_sym_5167.aux_sym_17
      rw [abs_of_pos (by linarith), max_eq_right h_step_47676]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_step_14570 (Nat.cast_nonneg _)
    simp only [card_eq_lem_76] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := h_step_26619 ((d + 2) * aux_decl_847 N q t * aux_decl_917 N q t + aux_decl_847 N q t * aux_decl_917 N q t * d +
        aux_decl_917 N q t + 1) 0
      (h_step_7475 _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * aux_decl_847 N q t + 1 : ℕ) : ℝ) * J ≤ aux_sym_10538 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) h_step_35628
    push_cast at h5
    linarith
  have h_step_35300 : ∀ g i b, aux_sym_349.aux_sym_2211 (aux_sym_6666 g i b) ≤ aux_sym_10538 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos
          (le_max_left _ _))).mp (h_step_31398 b' j))
    have h_step_37174 : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ matrixISupDef_3 B := fun j => by
      unfold matrixISupDef_3
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have h_step_946 : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (h_step_37174 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 (aux_sym_10153 g))) with hc0
    have h_step_46588 : 0 < c0 := Real.exp_pos _
    have h_step_23286 : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h_step_37189 g])
    have h_step_3066 := (aux_lem_16338 d F hd (aux_sym_10153 g)).2 (h_step_13150 g)
    set Q := (M : ℝ) ^ aux_decl_916 N t * (N * (matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
        J))) with hQ
    set E := Real.exp (aux_decl_916 N t * (((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 (aux_sym_10153 g))) with hE
    have h_step_34580 : c0 ^ aux_decl_916 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_step_8187 : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J) := one_le_mul_of_one_le_of_one_le h_step_3030 e1
      have aux_sym_7858 : (1 : ℝ) ≤ N * (matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) aux_sym_7858
    have aux_sym_4735 : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith)
        (h_step_37189 g)))
    have h_step_22666 : ∀ φ : F →+* ℂ, ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((aux_sym_10153 g : 𝓞 F) : F)‖ := by
        have h := h_step_3066 (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((aux_sym_10153 g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (h_step_13150 g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((aux_sym_10153 g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have h_step_45672 : ((M : ℤ) : F) ^ aux_decl_916 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((aux_sym_10153 g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((aux_sym_6666 g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_step_17688 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) h_step_45672
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ aux_decl_916 N t ≤ ‖φ ((aux_sym_10153 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one h_step_46588.le h_step_23286 (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ h_step_46588.le
            hw _)
      have h_step_38315 : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [h_step_38315] at hn
      have h_step_16070 := norm_nonneg (φ ((aux_sym_6666 g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ * c0 ^ aux_decl_916 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ * c0 ^ aux_decl_916 N t ≤
              ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ * ‖φ ((aux_sym_10153 g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce h_step_16070
          _ = (M : ℝ) ^ aux_decl_916 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_step_946) (pow_nonneg (by linarith) _)
      calc ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ = ‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ * (c0 ^ aux_decl_916 N t * E) := by
             rw [h_step_34580, mul_one]
        _ = (‖φ ((aux_sym_6666 g i b : 𝓞 F) : F)‖ * c0 ^ aux_decl_916 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have aux_sym_5417 := log_le_of_ring_hom_complex_lem (aux_sym_6666 g i b) (Q * E) (one_le_mul_of_one_le_of_one_le h_step_8187
        aux_sym_4735) h_step_22666
    have h_step_677 : Real.log (Q * E) = aux_decl_916 N t * Real.log M + (Real.log N + (Real.log (matrixISupDef_3 B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + aux_decl_916 N t * (((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 (aux_sym_10153 g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ aux_decl_916 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by
          linarith) (Real.exp_pos _)
      have h_step_746 : (0 : ℝ) < N * (matrixISupDef_3 B * Real.exp ((1 + 1 / (8 * (N : ℝ))) *
          J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_step_746).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne'
          h_step_746.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by
            linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [h_step_677] at aux_sym_5417
    have aux_sym_5336 : (aux_decl_916 N t : ℝ) * Real.log M ≤ aux_decl_916 N t * (aux_decl_917 N q t * d * numberFieldLogDef_27 F d) :=
      mul_le_mul_of_nonneg_left h_step_14570 (Nat.cast_nonneg _)
    have aux_sym_5555 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have aux_sym_3657 : Real.log (matrixISupDef_3 B) ≤ matrixLogDef_2 B := by rw [hH]; linarith
    have aux_sym_9236 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_step_1547 := mul_le_mul_of_nonneg_right aux_sym_9236 h_step_35628
    have aux_sym_4183 : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have aux_sym_7150 : ((d : ℝ) - 1) * aux_sym_349.aux_sym_2211 (aux_sym_10153 g) ≤ d * (numberFieldLogDef_27 F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_step_8286 g) (h_step_37189 g) (by positivity)
    have aux_sym_9378 := mul_le_mul_of_nonneg_left aux_sym_7150 (Nat.cast_nonneg (aux_decl_916 N t))
    have aux_sym_7587 : (N : ℝ) ≤ N * matrixLogDef_2 B := le_mul_of_one_le_right (by positivity) h_step_6656
    have h4 := h_step_26619 (aux_decl_916 N t * aux_decl_917 N q t * d + aux_decl_916 N t * d) (N + 1) (h_step_7475 _ _ (by omega) (by
        omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * aux_decl_916 N t * d : ℕ) : ℝ) * J ≤ aux_sym_10538 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) h_step_35628
    push_cast at h5
    linarith

  have h_step_9445 : (aux_sym_9521 N q t : ℝ) * placeIdealLogDef_5 T a - aux_sym_9521 N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * aux_decl_901 N q * J ≤ ∑ g, (sumDef_151 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (aux_sym_10153 g) :
          ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (aux_decl_895 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (aux_decl_895 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold aux_decl_895
        push_cast
        ring
      rw [e]
    have h_step_53778 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le h_step_26621
    have h1 := hTS N d (aux_decl_895 N t) (aux_sym_9521 N q t) (aux_decl_901 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) aux_sym_4352 (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
      (by positivity) h_step_35628 (fun P => hlg P.1) hΔ h_step_53778
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
          v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((aux_sym_9521 N q t : ℝ) * (((∑ i, auxDef_10247 (aux_decl_895 N t) (a P.1) i : ℕ) : ℝ) -
        1) - aux_decl_901 N q) *
          (finsetDef_64 (aux_decl_895 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((aux_sym_9521 N q t : ℝ) * (((∑ i, auxDef_10247 (aux_decl_895 N t) (a v) i : ℕ) : ℝ) - 1) - aux_decl_901
            N q) *
          (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((aux_sym_9521 N q t : ℝ) * (((∑ i, auxDef_10247 (aux_decl_895 N t) (a v) i :
          ℕ) : ℝ) - 1) -
        aux_decl_901 N q) * (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) * Real.log (Ideal.absNorm
            v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : placeIdealLogDef_5 T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm
        v.maximalIdeal.asIdeal) := by
      unfold placeIdealLogDef_5
      refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
      have h2 := aux_sym_2090 v aux_sym_6589
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h_step_6257 : ∀ v, (sumDef_151 N q t (placeDef_9 N q t hN1 aux_sym_5389 a v) : ℝ) = max 0 ((aux_sym_9521 N q t : ℝ) *
        (((∑ i, auxDef_10247 (aux_decl_895 N t) (a v) i : ℕ) : ℝ) - 1) - aux_decl_901 N q) := fun v =>
      aux_eq_lem_8914 (aux_sym_9521 N q t) (∑ i, auxDef_10247 (aux_decl_895 N t) (a v) i) (aux_decl_901 N q)
    have h_step_31584 : ∑ g, (sumDef_151 N q t g : ℝ) * Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
        g)) = ∑ v ∈ T,
        max 0 ((aux_sym_9521 N q t : ℝ) * (((∑ i, auxDef_10247 (aux_decl_895 N t) (a v) i : ℕ) : ℝ) - 1) - aux_decl_901 N q) *
          (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (sumDef_151 N q t g : ℝ) * Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
             g)) = ∑ g, ∑ v ∈ T.filter (fun v => placeDef_9 N q t hN1 aux_sym_5389 a v = g),
            (sumDef_151 N q t (placeDef_9 N q t hN1 aux_sym_5389 a v) : ℝ) * (finsetDef_64 (aux_decl_895 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [h_step_54979 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
            rw [(Finset.mem_filter.mp aux_sym_6589).2]
            ring
        _ = ∑ v ∈ T, (sumDef_151 N q t (placeDef_9 N q t hN1 aux_sym_5389 a v) : ℝ) * (finsetDef_64 (aux_decl_895 N t) (a
            v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T
                  (placeDef_9 N q t hN1 aux_sym_5389 a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_step_6257 v]
    have h_step_4437 : ∑ g, (sumDef_151 N q t g : ℝ) * Real.log (Ideal.absNorm (placeIdealFinsetDef_2 N q t hN1 T aux_sym_5389 a
        g)) ≤
        ∑ g, (sumDef_151 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (aux_sym_10153 g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (h_step_35535 g) (le_mul_of_one_le_right (h_step_35535 g).le (h_step_51096 g))
    have aux_sym_7858 : (aux_sym_9521 N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = aux_sym_9521 N q t * d * J / (4 * ((t :
        ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨aux_sym_10153, fun x => aux_sym_6666 x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { fld_2721 := h_step_23436.ne'
      fld_2186 := h_step_15416
      aux_sym_436 := h_step_13150
      sum_fld_7 := fun g i b => h_step_17688 g i b
      finset_sum_fld := by
        have h := h_step_37578
        push_cast at h
        exact h
      fld_1924 := h_step_33507
      fld_455 := fun x => h_step_35300 x.1 x.2.1 x.2.2
      fld_2227 := h_step_7694
      aux_sym_5421 := h_step_9445 }

end aux_sym_4781.AuxNs4098
