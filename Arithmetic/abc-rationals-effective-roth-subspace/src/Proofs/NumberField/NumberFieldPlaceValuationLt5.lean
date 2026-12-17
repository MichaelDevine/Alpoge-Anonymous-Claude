import Proofs.Galois.GaloisNumberFieldPlace7
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem lt_of_place_lem_12 (v : FinitePlace K) : 1 < placeIdealDef_2 v := by
  unfold placeIdealDef_2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem eq_of_place_lem_91 (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = placeIdealDef_2 v ^ k := by
  have h0 : v.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨(WithZero.unzero h0).toAdd, ?_⟩
  rw [← FinitePlace.norm_embedding_eq v x, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow]
  simp [placeIdealDef_2]

private theorem aux_sym_5597 (v : FinitePlace K) (a : ℕ) : v (a : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (a : 𝓞 K)
  rwa [map_natCast, FinitePlace.norm_embedding_eq] at h

private theorem ideal_le_of_place_lem_4 (v : FinitePlace K) :
    v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * placeIdealDef_2 v ≤ 1 := by
  have hmem : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : 𝓞 K) ∈ v.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have hlt := (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal _).2 hmem
  rw [map_natCast, FinitePlace.norm_embedding_eq] at hlt
  have hN := lt_of_place_lem_12 v
  have aux_sym_6804 : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : K) ≠ 0 := by
    have h := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (lt_trans zero_lt_one h).ne'
  obtain ⟨k, hk⟩ := eq_of_place_lem_91 v aux_sym_6804
  rw [hk] at hlt ⊢
  have aux_sym_6142 : k < 0 := (zpow_lt_one_iff_right₀ hN).1 hlt
  calc placeIdealDef_2 v ^ k * placeIdealDef_2 v = placeIdealDef_2 v ^ (k + 1) := (zpow_add_one₀ (by linarith) k).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hN.le (by omega)

private theorem of_place_lem {x : K} (h : ∀ v : FinitePlace K, v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K x fun w => by
      have hw := h (FinitePlace.mk w)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation K x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hw'
  exact y.isIntegral_coe

private theorem le_of_place_lem_13 (v : FinitePlace K) (l : Fin n → K) :
    1 ≤ placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : v ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

omit [NumberField K] in
private theorem le_of_place_lem_15 (w : InfinitePlace K) (l : Fin n → K) :
    1 ≤ placeISupDef_2 w (Fin.cons 1 l : Fin (n + 1) → K) := by
  have h : w ((Fin.cons 1 l : Fin (n + 1) → K) 0) = 1 := by simp
  exact h.symm.le.trans (le_ciSup (f := fun i => w ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove 0)

private theorem le_of_place_lem_59 (v : FinitePlace K) {m : ℕ} (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ placeISupDef v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

private theorem eq_of_place_lem_39 (v : FinitePlace K) (l : Fin n → K) :
    ∃ e : ℕ, placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K) = placeIdealDef_2 v ^ e := by
  obtain ⟨i, hi⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
  have hi' : placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K) = v ((Fin.cons 1 l : Fin (n + 1) → K) i) :=
    hi.symm
  have h1 := le_of_place_lem_13 v l
  have hyi : (Fin.cons 1 l : Fin (n + 1) → K) i ≠ 0 := by
    intro h0
    rw [hi', h0, map_zero] at h1
    linarith
  obtain ⟨k, hk⟩ := eq_of_place_lem_91 v hyi
  have hN := lt_of_place_lem_12 v
  have aux_sym_6142 : 0 ≤ k := (one_le_zpow_iff_right₀ hN).1 (by rw [← hk, ← hi']; exact h1)
  refine ⟨k.toNat, ?_⟩
  rw [hi', hk, ← zpow_natCast, Int.toNat_of_nonneg aux_sym_6142]

private theorem place_lt_lem_3 (x : K) : {v : FinitePlace K | 1 < v x}.Finite := by
  by_cases hx : x = 0
  · refine Set.Finite.subset Set.finite_empty fun v aux_sym_6589 => ?_
    simp [hx] at aux_sym_6589
    linarith
  · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v aux_sym_6589 => ne_of_gt aux_sym_6589

private theorem aux_lem_26279 (l : Fin n → K) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, IsIntegral ℤ ((m : K) * l j)) ∧
      (m : ℝ) = ∏ᶠ v : FinitePlace K, placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K) := by
  classical
  choose e he using fun v : FinitePlace K => eq_of_place_lem_39 v l
  have h_step_39743 : (⋃ j, {v : FinitePlace K | 1 < v (l j)}).Finite :=
    Set.finite_iUnion fun j => place_lt_lem_3 (l j)
  have hlj : ∀ (v : FinitePlace K) (j : Fin n), v (l j) ≤ placeIdealDef_2 v ^ e v := by
    intro v j
    rw [← he v]
    have h := le_of_place_lem_59 v (Fin.cons 1 l : Fin (n + 1) → K) j.succ
    rw [Fin.cons_succ] at h
    exact h
  have hsupp : Function.mulSupport
      (fun v : FinitePlace K => placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K)) ⊆ h_step_39743.toFinset := by
    intro v aux_sym_6589
    rw [Function.mem_mulSupport] at aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    have hlt : 1 < placeISupDef v (Fin.cons 1 l : Fin (n + 1) → K) :=
      lt_of_le_of_ne (le_of_place_lem_13 v l) (Ne.symm aux_sym_6589)
    obtain ⟨i, hi⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 l : Fin (n + 1) → K) i))
    have hi' : 1 < v ((Fin.cons 1 l : Fin (n + 1) → K) i) := by rw [hi]; exact hlt
    cases i using Fin.cases with
    | zero => simp at hi'
    | succ j => exact Set.mem_iUnion.2 ⟨j, by simpa using hi'⟩
  refine ⟨∏ v ∈ h_step_39743.toFinset, Ideal.absNorm v.maximalIdeal.asIdeal ^ e v, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun v _ =>
      pow_pos (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm _)) _
  · intro j
    apply of_place_lem
    intro v
    rw [map_mul]
    by_cases aux_sym_6589 : v ∈ h_step_39743.toFinset
    · rw [← Finset.mul_prod_erase _ _ aux_sym_6589, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
      have ha := ideal_le_of_place_lem_4 v
      have ha0 : 0 ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) := apply_nonneg _ _
      have h_step_12352 := aux_sym_5597 v
        (∏ u ∈ h_step_39743.toFinset.erase v, Ideal.absNorm u.maximalIdeal.asIdeal ^ e u)
      have hN := lt_of_place_lem_12 v
      calc v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v *
            v ((∏ u ∈ h_step_39743.toFinset.erase v,
              Ideal.absNorm u.maximalIdeal.asIdeal ^ e u : ℕ) : K) *
            v (l j)
          ≤ v (Ideal.absNorm v.maximalIdeal.asIdeal : K) ^ e v * 1 * placeIdealDef_2 v ^ e v :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_step_12352 (pow_nonneg ha0 _)) (hlj v j)
              (apply_nonneg _ _) (by rw [mul_one]; exact pow_nonneg ha0 _)
        _ = (v (Ideal.absNorm v.maximalIdeal.asIdeal : K) * placeIdealDef_2 v) ^ e v := by
            rw [mul_one, mul_pow]
        _ ≤ 1 := pow_le_one₀ (mul_nonneg ha0 (by linarith)) ha
    · have h1 : v (l j) ≤ 1 := by
        by_contra hc
        exact aux_sym_6589 ((Set.Finite.mem_toFinset h_step_39743).2 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hc⟩))
      exact mul_le_one₀ (aux_sym_5597 v _) (apply_nonneg _ _) h1
  · rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    push_cast
    exact Finset.prod_congr rfl fun v _ => by rw [he v, placeIdealDef_2]

private theorem place_prod_le_lem_7 (w : InfinitePlace K) (l : Fin n → K) :
    placeISupDef_2 w (Fin.cons 1 l : Fin (n + 1) → K) ≤
      ∏ u : InfinitePlace K, placeISupDef_2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have h1 : (1 : ℝ) ≤
      ∏ u ∈ Finset.univ.erase w, placeISupDef_2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
    Finset.one_le_prod₀ fun u _ => one_le_pow₀ (le_of_place_lem_15 u l)
  have h0 := le_of_place_lem_15 w l
  calc placeISupDef_2 w (Fin.cons 1 l : Fin (n + 1) → K)
      ≤ placeISupDef_2 w (Fin.cons 1 l : Fin (n + 1) → K) ^ w.mult * 1 := by
        rw [mul_one]; exact le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pow_nonneg (zero_le_one.trans h0) _)

private theorem place_prod_le_lem_5 (l : Fin n → K) :
    1 ≤ ∏ u : InfinitePlace K, placeISupDef_2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult :=
  Finset.one_le_prod₀ fun u _ => one_le_pow₀ (le_of_place_lem_15 u l)

private theorem place_prod_le_lem (l : Fin n → K) (j : Fin n) :
    house (l j) ≤ ∏ u : InfinitePlace K, placeISupDef_2 u (Fin.cons 1 l : Fin (n + 1) → K) ^ u.mult := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := le_ciSup (f := fun i => (InfinitePlace.mk φ) ((Fin.cons 1 l : Fin (n + 1) → K) i))
    (Set.finite_range _).bddAbove j.succ
  rw [InfinitePlace.apply] at h
  simp only [Fin.cons_succ] at h
  exact h.trans (place_prod_le_lem_7 (InfinitePlace.mk φ) l)

theorem aux_lem_6518 : numberFieldFinrankLogDef_18 fun _ _ d => d := by
  intro n R d K _ _ hd L
  choose m hm0 h_step_14795 h_step_44034 using fun r => aux_lem_26279 (L r)
  have key : ∀ r, (m r : ℝ) * ∏ u : InfinitePlace K,
        placeISupDef_2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult ≤ Real.exp (d * (1 + aux_sym_2782 L)) ∧
      (m r : ℝ) ≤ Real.exp (d * (1 + aux_sym_2782 L)) := by
    intro r
    have hQ := place_prod_le_lem_5 (L r)
    have hm1 : (1 : ℝ) ≤ m r := by exact_mod_cast hm0 r
    have hrel : auxDef_2074 (Fin.cons 1 (L r) : Fin (n + 1) → K) = (m r : ℝ) * ∏ u : InfinitePlace K,
        placeISupDef_2 u (Fin.cons 1 (L r) : Fin (n + 1) → K) ^ u.mult := by
      rw [h_step_44034 r, auxDef_2074, mul_comm]
    have hpos : 0 < auxDef_2074 (Fin.cons 1 (L r) : Fin (n + 1) → K) := by
      rw [hrel]; exact mul_pos (by linarith) (by linarith)
    have aux_sym_6653 : (d : ℝ) ≠ 0 := by
      rw [← hd]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
    have aux_sym_5417 : Real.log (auxDef_2074 (Fin.cons 1 (L r) : Fin (n + 1) → K)) = d * aux_sym_9179 (L r) := by
      rw [aux_sym_9179, aux_decl_372, hd]; field_simp
    have hh : aux_sym_9179 (L r) ≤ aux_sym_2782 L := le_ciSup (f := fun r => aux_sym_9179 (L r))
      (Set.finite_range _).bddAbove r
    have hle : auxDef_2074 (Fin.cons 1 (L r) : Fin (n + 1) → K) ≤ Real.exp (d * (1 + aux_sym_2782 L)) := by
      rw [← Real.exp_log hpos, aux_sym_5417]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d))
    refine ⟨hrel ▸ hle, le_trans ?_ (hrel ▸ hle)⟩
    exact le_mul_of_one_le_right (by linarith) hQ
  refine ⟨m, hm0, fun r j => ⟨h_step_14795 r j, ?_⟩, fun r => ?_⟩
  · show house ((m r : K) * L r j) ≤ Real.exp (d * (1 + aux_sym_2782 L))
    rw [house_nat_mul]
    exact (mul_le_mul_of_nonneg_left (place_prod_le_lem (L r) j) (Nat.cast_nonneg _)).trans
      (key r).1
  · show Real.log (m r) ≤ d * (1 + aux_sym_2782 L)
    have hm : (0 : ℝ) < m r := by exact_mod_cast hm0 r
    rw [Real.log_le_iff_le_exp hm]
    exact (key r).2

end aux_sym_4781.AuxNs4098
