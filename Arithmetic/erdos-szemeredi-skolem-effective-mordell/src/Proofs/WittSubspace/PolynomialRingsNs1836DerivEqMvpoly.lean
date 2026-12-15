module
public import Proofs.PolynomialRings.PolynomialRingsNs1836PolynomialRingsNs340
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype

theorem deriv_eq_of_mvpoly_poly_lem_214 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (D : Derivation ℚ K K) (w : ι → K)
    (P : MvPolynomial ι ℤ) : D (aeval w P) = ∑ j, aeval w (pderiv j P) * D (w j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : aeval w (C a : MvPolynomial ι ℤ) = algebraMap ℚ K a := by simp
    simp [this, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm, mul_left_comm, add_comm, mul_assoc]

theorem weighted_homog_eq_of_mvpoly_poly_lem_4 {ι : Type} (β : ι → Unit) {ρ : MvPolynomial ι ℤ} {k : ℕ}
    (h : ρ.IsHomogeneous k) : ρ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (fun _ => k) := by
  intro d hd
  have h1 : (Finsupp.weight (1 : ι → ℕ)) d = k := h hd
  funext u
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) u]

theorem witt_subspace_prop_of_mvpoly_poly_lem_140 {ι : Type} (β : ι → Unit) {H : MvPolynomial ι ℤ} {k : Unit → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) : H.IsHomogeneous (k ()) := by
  intro d hd
  have h1 := congrFun (h hd) ()
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) ()]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, core_arithmetic_eq_lem_15176⟩

theorem matrix_det_eq_of_sum_lem_28 {τ θ L L' : Type} [Fintype τ] [DecidableEq τ] [Field L] [Field L'] [Algebra L L']
    (x : θ → L') (v : τ → θ → L') (u : Option τ → θ → L) (c : τ → L)
    (h1 : ∀ t j, v t j = algebraMap L L' (u (some t) j))
    (h2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, c t * u (some t) j)) (I : Option τ → θ) :
    matrix_linear_dvd_of_ideal_prime_lem x v I = algebraMap L L' (Matrix.of fun s t => u s (I t)).det := by
  classical
  let N : Matrix (Option τ) (Option τ) L := Matrix.of fun s t => u s (I t)
  have hM : (Matrix.of fun s t : Option τ => s.elim x v (I t)) =
      (algebraMap L L').mapMatrix (N.updateRow none (∑ k, (Option.elim k 1 c) • N k)) := by
    ext s t
    cases s with
    | none => simp [N, h2, Fintype.sum_option, Matrix.updateRow_self, Finset.sum_apply]
    | some t' => simp [N, h1, Matrix.updateRow_ne]
  rw [matrix_linear_dvd_of_ideal_prime_lem, hM, ← RingHom.map_det, Matrix.det_updateRow_sum]
  simp [N]

theorem artin_galois_eq_lem_2428 (hH : PolynomialRingsNs340) (hD : PolynomialRingsNs1364) : PolynomialRingsNs1836 := by
  classical
  intro G G' hL hT hS s θ _ E _ L L' _ _ _ _ _ w a₀ T deriv_sum_eq_of_coeff_lem y v IsPolyCoeffNatDegLePred6 hgen
  have hG : CoreArithmeticNs3170 G := hL.1
  have h_step_hyp_55670 : PolynomialRingsNs10.ConvexMeasureNs18 G := hT.1.1.2.2.2.2.2.2.1
  have h_step_hyp_58122 : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := hT.1.1.2.2.2.2.2.2.2.2.1
  set x : θ → L' := algebraMap L L' ∘ y with hx
  have hinj : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  have halg : ∀ (ι : Type) (z : ι → L) (q : MvPolynomial ι ℤ),
      aeval (algebraMap L L' ∘ z) q = algebraMap L L' (aeval z q) := fun _ z q => aeval_algebraMap_apply L' z q
  have spec : ∀ f : MvPolynomial (θ ⊕ E.τ × θ) ℤ, aeval (Sum.elim w fun q => deriv_sum_eq_of_coeff_lem q.1 (w q.2)) f = 0 →
      aeval (Sum.elim x fun q => v q.1 q.2) f = 0 := hgen.mvpoly_poly_eq_lem_874
  have h_step_hyp_63310 : Specialises w x := by
    intro f hf
    have := spec (rename Sum.inl f) (by rw [aeval_rename]; simpa using hf)
    rw [aeval_rename] at this
    simpa using this
  have h_step_hyp_34520 : ∀ f : MvPolynomial θ ℤ, aeval w f = 0 → aeval y f = 0 := by
    intro f hf
    apply hinj
    rw [← halg, map_zero]
    exact h_step_hyp_63310 f hf
  have h_tendsto_hyp_58 : ∀ t, w (T t) = E.y t := fun t => congrFun hgen.free t
  have ha₀ : y a₀ = 1 := by
    have := h_step_hyp_34520 (X a₀ - 1) (by simp [hgen.one])
    simpa [sub_eq_zero] using this
  have h_inj_hyp_76 : Function.Injective T := by
    have : Function.Injective (w ∘ T) := by rw [hgen.free]; exact E.indep.injective
    exact this.of_comp
  have h_ne_hyp_362 : ∀ t, T t ≠ a₀ := by
    intro t h
    apply E.indep.transcendental t
    rw [← h_tendsto_hyp_58 t, h, hgen.one]
    exact isAlgebraic_one
  let ν : Type := {l : θ // l ≠ a₀ ∧ ∀ t, T t ≠ l}
  let f : Option E.τ ⊕ ν → θ := Sum.elim (fun o => o.elim a₀ T) Subtype.val
  have hfi : Function.Injective f := by
    rintro ((_ | t) | l) ((_ | t') | l') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Option.elim] at h
    · rfl
    · exact absurd h.symm (h_ne_hyp_362 t')
    · exact absurd h.symm l'.2.1
    · exact absurd h (h_ne_hyp_362 t)
    · rw [h_inj_hyp_76 h]
    · exact absurd h (l'.2.2 t)
    · exact absurd h l.2.1
    · exact absurd h.symm (l.2.2 t')
    · rw [Subtype.ext h]
  have matrix_eq_lem_1888 : Function.Surjective f := by
    intro j
    by_cases hj : j = a₀
    · exact ⟨.inl none, hj.symm⟩
    by_cases ht : ∃ t, T t = j
    · obtain ⟨t, rfl⟩ := ht
      exact ⟨.inl (some t), rfl⟩
    · exact ⟨.inr ⟨j, hj, fun t h => ht ⟨t, h⟩⟩, rfl⟩
  let e : Option E.τ ⊕ ν ≃ θ := Equiv.ofBijective f ⟨hfi, matrix_eq_lem_1888⟩
  choose P hPb hP0 hP1 using fun l : ν => h_step_hyp_55670 E s (w l.1) (hgen.lin_indep_exists_lem.2.2 l.1)
  let c : ν → Option E.τ → θ := fun l o => o.elim l.1 T
  have hwc : ∀ l : ν, (fun o : Option E.τ => o.elim (w l.1) E.y) = w ∘ c l := by
    intro l; funext o; cases o <;> simp [c, h_tendsto_hyp_58]
  have h_step_hyp_38010 : ∀ l, aeval (y ∘ c l) (P l) = 0 := by
    intro l
    have := h_step_hyp_34520 (rename (c l) (P l)) (by rw [aeval_rename, ← hwc]; exact hP0 l)
    rwa [aeval_rename] at this

  have abs_sum_le_lem_246 : ∀ t, v t a₀ = 0 := by
    intro t
    have := spec (X (.inr (t, a₀))) (by simp [hgen.one])
    simpa using this
  have h_step_hyp_43026 : ∀ t t', v t (T t') = if t = t' then 1 else 0 := by
    intro t t'
    have := spec (X (.inr (t, T t')) - if t = t' then 1 else 0)
      (by split_ifs with h <;> simp [h_tendsto_hyp_58, hgen.dual, h])
    split_ifs at this ⊢ with h <;> simpa [sub_eq_zero] using this
  have hchain : ∀ (l : ν) t, aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
      aeval (x ∘ c l) (pderiv (some t) (P l)) = 0 := by
    intro l t
    have := spec (∑ o, rename (Sum.inl ∘ c l) (pderiv o (P l)) * X (.inr (t, c l o))) (by
      have h0 := deriv_eq_of_mvpoly_poly_lem_214 (deriv_sum_eq_of_coeff_lem t) (w ∘ c l) (P l)
      rw [← hwc, hP0 l, map_zero] at h0
      simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine (Finset.sum_congr rfl fun o _ => ?_).trans h0.symm
      rw [hwc l]
      rfl)
    rw [map_sum, Fintype.sum_option] at this
    simp only [map_mul, aeval_rename, aeval_X, Sum.elim_inr] at this
    have h_step_hyp_38570 : aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
        ∑ t', aeval (x ∘ c l) (pderiv (some t') (P l)) * v t (T t') = 0 := this
    simp only [h_step_hyp_43026, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h_step_hyp_38570
    exact h_step_hyp_38570

  have hyc : ∀ l : ν, x ∘ c l = algebraMap L L' ∘ (y ∘ c l) := fun _ => rfl
  by_cases hz : ∃ l : ν, aeval (y ∘ c l) (pderiv none (P l)) = 0
  ·
    obtain ⟨l, hl⟩ := hz
    have hb : Bounded2 (2 * G s) (rename (c l) (pderiv none (P l))) :=
      (combinatorics_graph_eq_lem_6106 _ _ (2 * G s) 0 (pderiv none (P l)) 0).2.2.2.2.2.2.2.2.2.1
        ((combinatorics_graph_eq_lem_6106 _ θ (G s) 0 (P l) 0).2.2.2.2.2.2.2.2.1 (hPb l) none) (c l)
    have hsG : s ≤ 2 * G s := by have := hG.core_arithmetic_le_lem_36 s; omega
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_55882⟩ := h_step_hyp_58122 E (2 * G s) θ w T (rename (c l) (pderiv none (P l))) hgen.free
      (fun j => artin_galois_prop_lem_3028 hsG (hgen.lin_indep_exists_lem.2.2 j)) hb (by rw [aeval_rename, ← hwc]; exact hP1 l)
    have h1 := h_step_hyp_55882 L' x h_step_hyp_63310 (by rw [aeval_rename, hyc, halg, hl, map_zero])
    left
    refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h_step_hyp_60686, ?_⟩
    · have h2 : 2 * G s ≤ G^[2] s := hG.tensor_liouville_le_lem_8 (i := 1) (by simpa using (hG.witt_subspace_le_lem_236 s).trans' (by omega))
        (by simp)
      exact hL.le (hG.abelian_heights_le_lem_2 h2) (by norm_num)
    · apply hinj
      rw [map_zero, ← halg]
      exact h1
  push_neg at hz

  let φ : ν → Option E.τ → Option E.τ ⊕ ν := fun l o => o.elim (.inr l) fun t => .inl (some t)
  have h_eq_hyp_890 : ∀ l, Function.Injective (φ l) := by
    intro l
    rintro (_ | t) (_ | t') h <;> simp [φ] at h ⊢
    exact h
  have hφa : ∀ l k, φ l k ≠ .inl none := by intro l k; cases k <;> simp [φ]
  choose ρ h_step_hyp_31290 h_step_hyp_33370 h_step_hyp_50176 h_step_hyp_13182 h_step_hyp_56728 using fun l => hH (Option E.τ) (Option E.τ ⊕ ν) (φ l) (.inl none)
    (h_eq_hyp_890 l) (hφa l) (G s) (P l) (hPb l)
  let x' : Option E.τ ⊕ ν → L := y ∘ f
  have h_step_hyp_20184 : x' (.inl none) = 1 := ha₀
  have h_step_hyp_55860 : ∀ l, x' ∘ φ l = y ∘ c l := by intro l; funext o; cases o <;> rfl
  have h_lt_hyp_894 : ∀ l, aeval x' (ρ l) = 0 := fun l => by rw [((h_step_hyp_56728 l) L x' h_step_hyp_20184).1, h_step_hyp_55860, h_step_hyp_38010]
  have h_step_hyp_29196 : ∀ l k, aeval x' (pderiv (φ l k) (ρ l)) = aeval (y ∘ c l) (pderiv k (P l)) := fun l k => by
    rw [((h_step_hyp_56728 l) L x' h_step_hyp_20184).2, h_step_hyp_55860]
  have h_step_hyp_26528 : ∀ i l : ν, l ≠ i → pderiv (.inr l) (ρ i) = 0 := by
    intro i l hl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    rcases h_step_hyp_13182 i _ hm with h | ⟨k, hk⟩
    · simp at h
    · cases k with
      | none => exact hl (Sum.inr_injective hk).symm
      | some t => simp [φ] at hk
  have hd : ∀ l, aeval x' (pderiv (.inr l) (ρ l)) ≠ 0 := fun l => by
    have := h_step_hyp_29196 l none; simp only [φ, Option.elim] at this; rw [this]; exact hz l
  let v'' : Option E.τ → Option E.τ ⊕ ν → L := fun s' => Sum.elim (fun t => if s' = t then 1 else 0)
    fun l => -aeval x' (pderiv (.inl s') (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))
  have h_step_hyp_5298 : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    have : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))) =
        Matrix.diagonal fun l => aeval x' (pderiv (.inr l) (ρ l)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, h_step_hyp_26528 i j (Ne.symm hij), map_zero]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hd l
  have htan : ∀ s' i, ∑ j, v'' s' j * aeval x' (pderiv j (ρ i)) = 0 := by
    intro s' i
    rw [Fintype.sum_sum_type]
    simp only [v'', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [h_step_hyp_26528 i l hl, map_zero, mul_zero]) (by simp)]
    field_simp [hd i]
    ring
  have hcard : Fintype.card (Option E.τ ⊕ ν) ≤ 2 ^ G s := by
    rw [Fintype.card_congr e]
    exact hgen.lin_indep_exists_lem.2.1.trans ((hG.core_arithmetic_le_lem_36 s).le.trans Nat.lt_two_pow_self.le)
  have h_step_hyp_47216 : ∀ l, WittSubspaceNs424.ConvexMeasurePermNs (fun _ : Option E.τ ⊕ ν => ()) (2 ^ G s) (ρ l) := fun l =>
    ⟨⟨_, weighted_homog_eq_of_mvpoly_poly_lem_4 _ (h_step_hyp_31290 l).choose_spec⟩, (h_step_hyp_33370 l).trans Nat.lt_two_pow_self.le,
      h_step_hyp_50176 l⟩
  have hres := hS (finrank ℚ L) (2 ^ G s) (Option E.τ) ν Unit (fun _ => ()) ρ hcard h_step_hyp_47216 L rfl x' v'' h_lt_hyp_894 h_step_hyp_5298
    (fun _ _ => rfl) htan

  have hn2 : 2 ^ G s ≤ G^[2] s := hG.core_arithmetic_le_lem_770 (i := 1) (by simp)
  have hnd : 2 ^ G s + finrank ℚ L ≤ G^[3] s :=
    hG.log_le_lem_14 hn2 (IsPolyCoeffNatDegLePred6.trans (hG.core_arithmetic_le_lem_262 2 s))
  have hC : G (2 ^ G s + finrank ℚ L) ≤ G^[4] s := hG.abelian_heights_le_lem_2 hnd
  rcases hres with ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_45232⟩ | hbound
  ·
    obtain ⟨H', prop_fld_520, h_step_hyp_38632, h_step_hyp_57982⟩ := hD E.τ _ _ H h_ne_zero_hyp_280 (witt_subspace_prop_of_mvpoly_poly_lem_140 _ hHs.1.choose_spec) hHs.2.1 hHs.2.2
    left
    refine ⟨H', prop_fld_520, witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h_step_hyp_38632, ?_⟩
    · have h5 : G (2 ^ G s + finrank ℚ L) + 1 ≤ G^[5] s := hG.log_le_lem_14 hC (by have := hG.artin_galois_le_lem_3310 4 s; omega)
      have h_step_hyp_6076 : Fintype.card E.τ + 2 ≤ G^[5] s :=
        hG.up (i := 1) (by simpa using (hG.witt_subspace_le_lem_236 s).trans' (by have := hgen.lin_indep_exists_lem.1; omega)) (by norm_num)
      exact hL.le (hG.artin_galois_le_of_nat_deg_lem h5 h_step_hyp_6076) (by norm_num)
    · rw [← h_step_hyp_57982]
      have hxo : (fun o : Option E.τ => o.elim 1 (y ∘ T)) = x' ∘ Sum.inl := by
        funext o
        cases o with
        | none => exact h_step_hyp_20184.symm
        | some t => rfl
      rw [hxo]
      exact h_step_hyp_45232
  right

  have hv1 : ∀ t p, v t (f p) = algebraMap L L' (v'' (some t) p) := by
    intro t p
    rcases p with (_ | t') | l
    · simp [f, v'', abs_sum_le_lem_246]
    · simp only [f, v'', Sum.elim_inl, Option.elim, h_step_hyp_43026, Option.some.injEq]
      split_ifs <;> simp
    · have h1 := h_step_hyp_29196 l (some t); simp only [φ, Option.elim] at h1
      have h2 := h_step_hyp_29196 l none; simp only [φ, Option.elim] at h2
      have hc := hchain l t
      rw [hyc l, halg, halg] at hc
      have ha : algebraMap L L' (aeval (y ∘ c l) (pderiv none (P l))) ≠ 0 :=
        (map_ne_zero (algebraMap L L')).mpr (hz l)
      simp only [f, v'', Sum.elim_inr, h1, h2, map_div₀, map_neg]
      field_simp
      linear_combination hc
  have matrix_linear_eq_lem_4296 : ∀ p, x (f p) = algebraMap L L' (v'' none p + ∑ t, y (T t) * v'' (some t) p) := by
    intro p
    rcases p with (_ | t') | l
    · simp [f, v'', hx, ha₀]
    · simp [f, v'', hx]
    · have h_deriv_eq_hyp_6 := congrArg (aeval x') (h_step_hyp_31290 l).choose_spec.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul, h_lt_hyp_894 l, smul_zero] at h_deriv_eq_hyp_6
      rw [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_eq_single l
        (fun l' _ hl' => by rw [h_step_hyp_26528 l l' hl', map_zero, mul_zero]) (by simp)] at h_deriv_eq_hyp_6
      have h_step_hyp_62586 : aeval x' (pderiv (.inl none) (ρ l)) +
          ∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l)) +
            y l.1 * aeval x' (pderiv (.inr l) (ρ l)) = 0 := by
        have := h_deriv_eq_hyp_6; rw [h_step_hyp_20184, one_mul] at this; exact this
      have hsum : ∑ t, y (T t) * (-aeval x' (pderiv (.inl (some t)) (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))) =
          -(∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l))) / aeval x' (pderiv (.inr l) (ρ l)) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [f, v'', Sum.elim_inr, hx, Function.comp_apply]
      congr 1
      rw [hsum]
      field_simp [hd l]
      linear_combination h_step_hyp_62586

  let u : Option E.τ → θ → L := fun s' j => v'' s' (e.symm j)
  have hfe : ∀ j, f (e.symm j) = j := fun j => e.apply_symm_apply j
  have hu1 : ∀ t j, v t j = algebraMap L L' (u (some t) j) := fun t j => by
    have := hv1 t (e.symm j); rwa [hfe] at this
  have hu2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, (y ∘ T) t * u (some t) j) := fun j => by
    have := matrix_linear_eq_lem_4296 (e.symm j); rwa [hfe] at this
  let combinatoricsGraphDef_556 : (Option E.τ → θ) ≃
      {I : Option E.τ → Option E.τ ⊕ ν // (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} :=
    (Equiv.arrowCongr (Equiv.refl _) e.symm).trans
      (Equiv.subtypeUnivEquiv (p := fun I : Option E.τ → Option E.τ ⊕ ν =>
        (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)) fun _ => rfl).symm
  have hg : matrix_linear_dvd_of_ideal_prime_lem x v = algebraMap L L' ∘ ((fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) ∘ combinatoricsGraphDef_556) := by
    funext I
    rw [matrix_det_eq_of_sum_lem_28 x v u (y ∘ T) hu1 hu2 I]
    rfl
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hr : (finrank L L' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := L) (M := L')).ne'
  have hrel : Arithmetic2.AbelianHeights.abelianHeightsDef_280 L (matrix_linear_dvd_of_ideal_prime_lem x v) = logHeight (fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) := by
    rw [Arithmetic2.AbelianHeights.abelianHeightsDef_280, hg, Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34, logHeight_comp_equiv, mul_div_cancel_left₀ _ hr]
  have h_tendsto_hyp_68 : ∀ b, WittSubspaceNs424.logHeightDef (fun _ : Option E.τ ⊕ ν => ()) x' b = logHeight y := by
    intro b
    unfold WittSubspaceNs424.logHeightDef
    rw [show (fun l : {l : Option E.τ ⊕ ν // () = b} => x' l) =
      x' ∘ Equiv.subtypeUnivEquiv (p := fun l : Option E.τ ⊕ ν => () = b) (fun l => Subsingleton.elim _ _) from rfl, logHeight_comp_equiv,
      show x' = y ∘ e from rfl, logHeight_comp_equiv]
  simp only [h_tendsto_hyp_68, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_unit, nsmul_eq_mul]
    at hbound
  rw [hrel]
  have hh : 0 ≤ logHeight y := logHeight_nonneg y
  have hsn : (s : ℝ) ≤ ((2 ^ G s : ℕ) : ℝ) := by
    exact_mod_cast ((hG.core_arithmetic_le_lem_36 s).le.trans Nat.lt_two_pow_self.le)
  have hq : 1 / (((2 ^ G s : ℕ) : ℝ) + 1) * logHeight y ≤ 1 / ((s : ℝ) + 1) * logHeight y :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hh
  have val_fld_656 : (G (2 ^ G s + finrank ℚ L) : ℝ) ≤ G' s := by exact_mod_cast hL.le hC (by norm_num)
  push_cast at hbound hq
  nlinarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
