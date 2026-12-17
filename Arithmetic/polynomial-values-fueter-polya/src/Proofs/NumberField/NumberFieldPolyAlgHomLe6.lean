module
public import Proofs.NumberField.NumberFieldMvpolyPolyEq41

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open Polynomial Real Height aux_sym_5167.V.aux_sym_7037 NumberFieldMvpolyNs12

namespace AuxNs5627

theorem number_field_log_le_of_poly_lem {G : ℕ → ℕ} (zero : AuxNs5824 G) {n d d' N : ℕ} {J : ℝ} (aux_sym_5952 : 1 ≤ J)
    (hd : d ≤ n) (hd' : d' ≤ n) (hN : N = 2 * n ^ 2 + 1) (w : Fin N → Fin 2 → ℤ)
    (h_step_54908 : ∀ i k, |(w i k : ℝ)| ≤ exp J) {i₀ i₁ : Fin N} {pr aux_sym_4062 : ℚ[X]} (hpr : pr.natDegree ≤ d)
    (hqr : aux_sym_4062.natDegree ≤ d') (τ : Fin N → ℚ) (hp : ∀ i, pr.eval (τ i) = w i 0)
    (hq : ∀ i, aux_sym_4062.eval (τ i) = w i 1) (h0 : τ i₀ = 0) (h1 : τ i₁ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : auxDef_13443 d d' N → F), AuxNs434 (aux_sym_2690 d d' N w i₀ i₁) u ∧
      ∀ v, logHeight₁ (u v) ≤ G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) := by
  have aux_sym_8602 : 0 ≤ J + log (n + 2) := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    linarith
  have h_step_35031 : exp (J + log (n + 2)) = exp J * (n + 2) := by rw [exp_add, exp_log (by positivity)]
  set u₀ : auxDef_13443 d d' N → ℚ := Sum.elim (fun j => pr.coeff j) (Sum.elim (fun j => aux_sym_4062.coeff j) τ) with h_step_22970
  have h_step_2799 : AuxNs434 (aux_sym_2690 d d' N w i₀ i₁) (fun v => algebraMap ℚ (AlgebraicClosure ℚ) (u₀ v)) := by
    rw [sum_iff_lem_27]
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · have h2 := hp i
      rw [eval_eq_sum_range' (n := d + 1) (by omega)] at h2
      simp only [h_step_22970, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => pr.coeff j * τ i ^ j), h2]
      simp
    · have h2 := hq i
      rw [eval_eq_sum_range' (n := d' + 1) (by omega)] at h2
      simp only [h_step_22970, Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_mul, ← map_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => aux_sym_4062.coeff j * τ i ^ j), h2]
      simp
    · simp [h_step_22970, h0]
    · simp [h_step_22970, h1]
  have h_step_45540 : Fintype.card (auxDef_13443 d d' N) ≤ 2 * n ^ 2 + 2 * n + 3 := by
    simp only [auxDef_13443, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_step_39017 : ∀ f ∈ aux_sym_2690 d d' N w i₀ i₁, AuxNs302 (2 * n ^ 2 + 2 * n + 3) (J + log (n + 2)) f := by
    refine mem_of_exp_lem (by omega) (fun i k => ?_) ?_
    · have hmax : ((max d d' + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : max d d' + 1 ≤ n + 1)
      have h_step_52890 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_step_35031]
      push_cast at hmax ⊢
      nlinarith [h_step_54908 i k]
    · have h_step_52890 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
      rw [h_step_35031]
      nlinarith
  obtain ⟨F, h_step_43354, h_step_11049, u, -, h_step_10735, h_step_43670⟩ := zero _ _ _ _ h_step_45540 aux_sym_8602 h_step_39017 ⟨_, h_step_2799⟩
  exact ⟨F, h_step_43354, h_step_11049, u, h_step_10735, h_step_43670⟩

theorem alg_hom_coeff_eq_of_poly_lem_3 {F : Type} [Field F] [CharZero F] {n N : ℕ} {P A : ℚ[X][X]} {B p q : ℚ[X]}
    (hPdeg : AuxNs3019.AuxNs6255.auxDef_682 P n)
    (h_step_15124 : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω), aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y)
    (hp0 : 0 < p.natDegree) (hpn : p.natDegree ≤ n) (aux_sym_5980 : q.natDegree ≤ n) (hN : 2 * n ^ 2 < N)
    (w : Fin N → Fin 2 → ℤ) (h_step_41354 : Function.Injective w) (hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0)
    (hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0) (i₀ i₁ : Fin N) (u : auxDef_13443 p.natDegree q.natDegree N → F)
    (hz : AuxNs434 (aux_sym_2690 p.natDegree q.natDegree N w i₀ i₁) u) (j : Fin (p.natDegree + 1)) :
    u (Sum.inl j) = algebraMap ℚ F ((p.comp (C (aux_sym_350 A B (w i₁) - aux_sym_350 A B (w i₀)) * X +
      C (aux_sym_350 A B (w i₀)))).coeff j) := by
  rw [sum_iff_lem_27] at hz
  obtain ⟨hxF, aux_sym_8175, h_step_2019, h_step_40395⟩ := hz
  set s : Fin N → ℚ := fun i => aux_sym_350 A B (w i) with hs
  set σ : Fin N → F := fun i => u (Sum.inr (Sum.inr i)) with hσ
  set pt : F[X] := ∑ j : Fin (p.natDegree + 1), C (u (Sum.inl j)) * X ^ (j : ℕ) with aux_sym_2202
  set aux_sym_626 : F[X] := ∑ j : Fin (q.natDegree + 1), C (u (Sum.inr (Sum.inl j))) * X ^ (j : ℕ) with hqt
  have h_step_38677 : ∀ m : ℤ, (m : F) = algebraMap ℚ F (m : ℚ) := fun m => by simp
  have h_step_28310 : ∀ i, pt.eval (σ i) = algebraMap ℚ F (w i 0 : ℚ) := fun i => by
    rw [← h_step_38677, ← hxF i]; simp [aux_sym_2202, eval_finsetSum, hσ]
  have h_step_47529 : ∀ i, aux_sym_626.eval (σ i) = algebraMap ℚ F (w i 1 : ℚ) := fun i => by
    rw [← h_step_38677, ← aux_sym_8175 i]; simp [hqt, eval_finsetSum, hσ]
  have h_step_25961 : Function.Injective σ := by
    intro i j hij
    apply h_step_41354
    funext k
    fin_cases k
    · have h1 := (h_step_28310 i).symm.trans ((congrArg pt.eval hij).trans (h_step_28310 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
    · have h1 := (h_step_47529 i).symm.trans ((congrArg aux_sym_626.eval hij).trans (h_step_47529 j))
      exact_mod_cast (algebraMap ℚ F).injective h1
  have h_step_38733 : pt.natDegree ≤ p.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have h_step_46428 : aux_sym_626.natDegree ≤ q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have aux_sym_398 : ∀ (r : F) (R : ℚ[X][X]), (aevalAeval pt aux_sym_626 R).eval r = aevalAeval (pt.eval r) (aux_sym_626.eval r) R :=
    fun r R => by simpa [coe_aeval_eq_eval] using aux_eq_lem_4406 ((Polynomial.aeval r).restrictScalars ℚ) pt aux_sym_626 R
  have h_step_8917 : ∀ (r : F) (R : ℚ[X]), (aeval pt R).eval r = aeval (pt.eval r) R := fun r R => by
    simpa [coe_aeval_eq_eval] using (aeval_algHom_apply ((Polynomial.aeval r).restrictScalars ℚ) pt R).symm
  have hcast : ∀ (x y : ℚ) (R : ℚ[X][X]),
      aevalAeval (algebraMap ℚ F x) (algebraMap ℚ F y) R = algebraMap ℚ F (R.evalEval x y) := fun x y R => by
    rw [← coe_aevalAeval_eq_evalEval]
    exact (aux_eq_lem_4406 (Algebra.ofId ℚ F) x y R).symm
  have h_step_26150 : aevalAeval pt aux_sym_626 P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h_step_25961 (fun i => ?_) ?_
    · rw [aux_sym_398, h_step_28310, h_step_47529, hcast, hw0 i, map_zero]
    · refine (poly_le_lem_120 pt aux_sym_626 hPdeg).trans_lt ?_
      have h1 := Nat.mul_le_mul_left n (h_step_38733.trans hpn)
      have h2 := Nat.mul_le_mul_left n (h_step_46428.trans aux_sym_5980)
      simp only [Fintype.card_fin]
      nlinarith
  have h_step_3820 : aeval pt B ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (σ i₀)) h0
    rw [h_step_8917, h_step_28310, aeval_algebraMap_apply, eval_zero, coe_aeval_eq_eval] at h1
    exact hwB i₀ ((algebraMap ℚ F).injective (h1.trans (map_zero _).symm))
  obtain ⟨t, aux_sym_799, htp, -, htA⟩ := aux_lem_12180 h_step_15124 hp0 h_step_38733 h_step_26150 h_step_3820
  have h_step_16384 : ∀ i, t.eval (σ i) = algebraMap ℚ F (s i) := by
    intro i
    have h1 := congrArg (eval (σ i)) htA
    rw [eval_mul, h_step_8917, aux_sym_398, h_step_28310, h_step_47529, hcast, aeval_algebraMap_apply, coe_aeval_eq_eval] at h1
    rw [hs]
    simp only [aux_sym_350, map_div₀]
    exact eq_div_of_mul_eq (by simpa using hwB i) h1
  have aux_sym_9449 : t.coeff 0 = algebraMap ℚ F (s i₀) := by
    have h1 := h_step_16384 i₀
    rw [eq_X_add_C_of_natDegree_le_one aux_sym_799] at h1
    simpa [hσ, h_step_2019] using h1
  have h_step_46994 : t.coeff 1 = algebraMap ℚ F (s i₁ - s i₀) := by
    have h1 := h_step_16384 i₁
    rw [eq_X_add_C_of_natDegree_le_one aux_sym_799] at h1
    simp only [hσ, h_step_40395, eval_add, eval_mul, eval_C, eval_X, mul_one] at h1
    rw [map_sub, ← h1, aux_sym_9449]
    ring
  have h_step_8174 : t = (C (s i₁ - s i₀) * X + C (s i₀)).map (algebraMap ℚ F) := by
    rw [eq_X_add_C_of_natDegree_le_one aux_sym_799, aux_sym_9449, h_step_46994]
    simp [Polynomial.map_add, Polynomial.map_mul]
  have h_step_36379 : pt = (p.comp (C (s i₁ - s i₀) * X + C (s i₀))).map (algebraMap ℚ F) := by
    rw [← htp, h_step_8174, Polynomial.map_comp, ← alg_hom_aeval_eq_of_poly_lem_7]
  have hc : pt.coeff j = u (Sum.inl j) := by
    rw [aux_sym_2202, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow]
      split_ifs with h'
      · exact absurd (Fin.ext h'.symm) hb
      · rfl
    · simp
  rw [← hc, h_step_36379, coeff_map]

theorem exp_le_of_log_lem_7 {n : ℕ} {d J Γ G' H x : ℝ} {k : ℤ} (hH : H = Γ * (1 + (J + log (n + 2)))) (aux_sym_5952 : 1 ≤ J)
    (hd : d ≤ n) (hΓ : 1 ≤ Γ) (hG : (n + 5) ^ 2 * Γ ≤ G') (hx : |x| ≤ exp J)
    (hk : |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|)) : |(k : ℝ)| ≤ exp (G' * J) := by
  have h_step_52890 : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hsum : d + 1 + |x| ≤ exp (J + log (n + 2)) := by
    rw [exp_add, exp_log (by positivity)]
    have hnz : (0 : ℝ) ≤ n := by positivity
    nlinarith
  calc |(k : ℝ)| ≤ exp ((d + 4) * H) * (d + 1 + |x|) := hk
    _ ≤ exp ((d + 4) * H) * exp (J + log (n + 2)) := mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = exp ((d + 4) * H + (J + log (n + 2))) := (exp_add _ _).symm
    _ ≤ exp (G' * J) := exp_le_exp.2 (by rw [hH]; exact aux_lem_33159 aux_sym_5952 hd hΓ hG)

theorem poly_exp_le_lem {G' : ℕ → ℕ} {n : ℕ} {J : ℝ} {T T₀ : Finset (Fin 2 → ℤ)} (hT₀ : T₀ ⊆ T)
    (hcard : T.card ≤ G' n * T₀.card) {pr aux_sym_4062 : ℚ[X]} (hpr : pr.natDegree ≤ G' n) (hqr : aux_sym_4062.natDegree ≤ G' n)
    (τ : (Fin 2 → ℤ) → ℚ) (hτ : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ aux_sym_4062.eval (τ z) = z 1) {a : ℤ} (ha : a ≠ 0)
    (hk : ∀ z ∈ T₀, ∃ k : ℤ, (k : ℚ) = a * τ z ∧ |(k : ℝ)| ≤ exp (G' n * J)) :
    ∃ (p : Fin 2 → ℚ[X]) (T' : Finset (Fin 2 → ℤ)), T' ⊆ T ∧ T.card ≤ G' n * T'.card ∧
      (∀ i, (p i).natDegree ≤ G' n) ∧ ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G' n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i := by
  have aux_sym_8385 : (C ((a : ℚ)⁻¹) * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le ((a : ℚ)⁻¹) 1
  refine ⟨![pr.comp (C ((a : ℚ)⁻¹) * X), aux_sym_4062.comp (C ((a : ℚ)⁻¹) * X)], T₀, hT₀, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hpr aux_sym_8385).trans (by simp))
    · exact natDegree_comp_le.trans ((Nat.mul_le_mul hqr aux_sym_8385).trans (by simp))
  · intro z hz
    obtain ⟨k, h_step_36560, aux_sym_8713⟩ := hk z hz
    refine ⟨k, aux_sym_8713, ?_⟩
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hka : (a : ℚ)⁻¹ * k = τ z := by rw [h_step_36560, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    intro i
    fin_cases i
    · simp [eval_comp, hka, (hτ z hz).1]
    · simp [eval_comp, hka, (hτ z hz).2]

end AuxNs5627

open AuxNs5627 in
theorem aux_lem_17587 (G G' : ℕ → ℕ) (hG : aux_sym_5167.V.aux_sym_7037.Lift G G') (zero : AuxNs5824 G) : AuxNs5627 G' := by
  intro n J P T aux_sym_5952 h_step_1237 hPdeg aux_sym_5944 h_step_47076
  obtain ⟨A, B, p, q, hB0, h_step_6099, hp0, hpn, aux_sym_5980, h_step_15124⟩ := h_step_47076
  classical
  obtain ⟨aux_sym_4939, h_step_32086⟩ := aux_le_lem_15 hG n
  have h_step_23238 : ((n + 5) ^ 2 * G (2 * n ^ 2 + 2 * n + 3) : ℝ) ≤ G' n := by exact_mod_cast h_step_32086
  have h_step_13714 : (1 : ℝ) ≤ G (2 * n ^ 2 + 2 * n + 3) := by exact_mod_cast aux_sym_4939
  have hn : 1 ≤ n := hp0.trans_le hpn
  have h_step_2695 : 2 * n ^ 2 + 2 * n + 3 ≤ G (2 * n ^ 2 + 2 * n + 3) :=
    le_trans ((Nat.lt_pow_self (by omega : 1 < 2 * n ^ 2 + 2 * n + 3 + 2)).le.trans' (by omega)) (hG.1.2 _)
  have h_step_49339 : (n + 5) ^ 2 * (2 * n ^ 2 + 2 * n + 3) ≤ G' n := le_trans (Nat.mul_le_mul_left _ h_step_2695) h_step_32086
  have h_step_22317 : n * n + 1 ≤ G' n := by nlinarith
  have aux_sym_6647 : ∀ z ∈ T, P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 := fun z hz => (aux_sym_5944 z hz).2
  set T₀ := T.filter (fun z => B.eval (z 0 : ℚ) ≠ 0) with hT₀
  have hcard : T.card ≤ T₀.card + n * n := by
    have h2 := aux_lem_82 h_step_1237 hPdeg.1 hB0 h_step_6099 T aux_sym_6647
    have h1 : T ⊆ T₀ ∪ T.filter (fun z => B.eval (z 0 : ℚ) = 0) := by
      intro z hz
      by_cases h : B.eval (z 0 : ℚ) = 0 <;> simp [hT₀, hz, h]
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))
  by_cases h_step_41736 : T₀.card ≤ 2 * n ^ 2
  · left
    have h1 : T.card ≤ G' n := by nlinarith
    have h2 : (1 : ℝ) ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
    have h3 : (T.card : ℝ) ≤ G' n := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ G' n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  right
  set N := 2 * n ^ 2 + 1 with hN
  obtain ⟨S, hST, h_step_15706⟩ := Finset.exists_subset_card_eq (show N ≤ T₀.card by omega)
  let e : S ≃ Fin N := S.equivFin.trans (finCongr h_step_15706)
  set w : Fin N → Fin 2 → ℤ := fun i => (e.symm i : Fin 2 → ℤ) with hw
  have h_step_41654 : ∀ i, w i ∈ T₀ := fun i => hST (e.symm i).2
  have h_step_41354 : Function.Injective w := fun i j h => e.symm.injective (Subtype.ext h)
  have hw0 : ∀ i, P.evalEval (w i 0 : ℚ) (w i 1 : ℚ) = 0 := fun i => aux_sym_6647 _ (Finset.mem_filter.1 (h_step_41654 i)).1
  have hwB : ∀ i, B.eval (w i 0 : ℚ) ≠ 0 := fun i => (Finset.mem_filter.1 (h_step_41654 i)).2
  have aux_sym_4271 : 3 ≤ N := by nlinarith
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  set s : Fin N → ℚ := fun i => aux_sym_350 A B (w i) with hs
  have h_step_12413 : ∀ i, p.eval (s i) = w i 0 ∧ q.eval (s i) = w i 1 := fun i => aux_eq_lem_12895 h_step_15124 (hw0 i) (hwB i)
  have h_step_14876 : Function.Injective s := by
    intro i j h
    apply h_step_41354
    funext k
    fin_cases k
    · exact_mod_cast (h_step_12413 i).1.symm.trans ((congrArg p.eval h).trans (h_step_12413 j).1)
    · exact_mod_cast (h_step_12413 i).2.symm.trans ((congrArg q.eval h).trans (h_step_12413 j).2)
  have h_step_23173 : s i₁ - s i₀ ≠ 0 := sub_ne_zero.2 (h_step_14876.ne (by simp [i₀, i₁, Fin.ext_iff]))
  set tr : ℚ[X] := C (s i₁ - s i₀) * X + C (s i₀) with aux_sym_6778
  have h_step_6820 : tr.natDegree = 1 := natDegree_linear h_step_23173
  set pr := p.comp tr with hpr
  set aux_sym_4062 := q.comp tr with hqr
  have h_step_8337 : pr.natDegree = p.natDegree := by rw [hpr, natDegree_comp, h_step_6820, mul_one]
  have h_step_37662 : aux_sym_4062.natDegree = q.natDegree := by rw [hqr, natDegree_comp, h_step_6820, mul_one]
  set τ : (Fin 2 → ℤ) → ℚ := fun z => (aux_sym_350 A B z - s i₀) / (s i₁ - s i₀) with hτ
  have h_step_3292 : ∀ z ∈ T₀, pr.eval (τ z) = z 0 ∧ aux_sym_4062.eval (τ z) = z 1 := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have h := aux_eq_lem_12895 h_step_15124 (aux_sym_6647 z hz'.1) hz'.2
    have h_step_16013 : tr.eval (τ z) = aux_sym_350 A B z := by
      simp only [aux_sym_6778, hτ, eval_add, eval_mul, eval_C, eval_X]
      field_simp
      ring
    simp only [hpr, hqr, eval_comp, h_step_16013]
    exact h
  have h_step_31128 : τ (w i₀) = 0 := by simp [hτ, s]
  have hτ1 : τ (w i₁) = 1 := by simp only [hτ]; exact div_self h_step_23173
  obtain ⟨F, h_step_43354, h_step_11049, u, h_step_10735, h_step_43670⟩ := number_field_log_le_of_poly_lem zero aux_sym_5952 hpn aux_sym_5980 hN w
    (fun i k => (aux_sym_5944 (w i) (Finset.mem_filter.1 (h_step_41654 i)).1).1 k) h_step_8337.le h_step_37662.le (fun i => τ (w i))
    (fun i => (h_step_3292 _ (h_step_41654 i)).1) (fun i => (h_step_3292 _ (h_step_41654 i)).2) h_step_31128 hτ1
  set H : ℝ := G (2 * n ^ 2 + 2 * n + 3) * (1 + (J + log (n + 2))) with hH
  have h_step_8519 : 0 ≤ H := by
    have : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
    positivity
  have h_step_39999 : ∀ j, logHeight₁ (pr.coeff j) ≤ H := by
    intro j
    by_cases hj : j ≤ p.natDegree
    · calc logHeight₁ (pr.coeff j) ≤ logHeight₁ (algebraMap ℚ F (pr.coeff j)) := alg_hom_le_of_number_field_lem_3 _
        _ = logHeight₁ (u (Sum.inl ⟨j, by omega⟩)) := by
          rw [alg_hom_coeff_eq_of_poly_lem_3 hPdeg h_step_15124 hp0 hpn aux_sym_5980 (by omega) w h_step_41354 hw0 hwB i₀ i₁ u h_step_10735]
        _ ≤ H := h_step_43670 _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), logHeight₁_zero]
      exact h_step_8519
  obtain ⟨a, ha, hk⟩ := poly_exp_ne_zero_of_coeff_lem pr (by omega) h_step_8519 h_step_39999
  have h1 : 1 ≤ T₀.card := by omega
  refine poly_exp_le_lem (Finset.filter_subset _ _) (by nlinarith) (h_step_8337.le.trans (by nlinarith))
    (h_step_37662.le.trans (by nlinarith)) τ h_step_3292 ha (fun z hz => ?_)
  obtain ⟨k, h_step_36560, aux_sym_8713⟩ := hk (τ z) (z 0) (h_step_3292 z hz).1
  rw [h_step_8337] at aux_sym_8713
  exact ⟨k, h_step_36560, exp_le_of_log_lem_7 hH aux_sym_5952 (by exact_mod_cast hpn) h_step_13714 h_step_23238 ((aux_sym_5944 z (Finset.mem_filter.1 hz).1).1 0) aux_sym_8713⟩

end AuxNs3019.AuxNs3895
