module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation38
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq40
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPlaceFinrankLe36

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1304
open MvPolynomial Module Height NumberField aux_sym_5167.V.aux_sym_7037

variable {k : Type} [Field k] [NumberField k]

private theorem aux_lem_6329 {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0) (hb : aux_sym_388 g H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ g ∧ (∀ j, (p.coeff j).natAbs ≤ 2 ^ g) ∧
      ∀ (E : Type) [CommRing E] (e : E), aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
    rw [hp]
    conv_lhs => rw [H.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
        MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
      MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
  refine ⟨p, fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h)), ?_, ?_, ?_⟩
  · rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  · intro j
    rw [hs, Polynomial.finset_sum_coeff]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans hb.2)
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  · intro E _ e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm

theorem finrank_le_lem {g : ℕ} {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : aux_sym_6190 g fun _ : Unit => θ) :
    finrank ℚ k ≤ g := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hex
  obtain ⟨p, hp0, hpd, -, aux_sym_398⟩ := aux_lem_6329 h_step_8519 h_step_53716
  set P := p.map (Int.castRingHom ℚ)
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).2 hp0
  have hP : Polynomial.aeval θ P = 0 := by
    rw [show P = p.map (algebraMap ℤ ℚ) from rfl, Polynomial.aeval_map_algebraMap, ← aux_sym_398, h_step_29811]
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  calc finrank ℚ k = finrank ℚ (⊤ : IntermediateField ℚ k) := IntermediateField.finrank_top'.symm
    _ = finrank ℚ (IntermediateField.adjoin ℚ {θ}) := by rw [hθ]
    _ = (minpoly ℚ θ).natDegree := IntermediateField.adjoin.finrank hint
    _ ≤ P.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ θ hP) hP0
    _ ≤ p.natDegree := Polynomial.natDegree_map_le
    _ ≤ g := hpd

theorem aux_le_lem_4823 {G : ℕ → ℕ} (hR : AuxNs5666.AuxNs1919 G) {g : ℕ} {θ : k} (hex : aux_sym_6190 g fun _ : Unit => θ) :
    logHeight₁ θ ≤ finrank ℚ k * G g := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hex
  obtain ⟨p, hp0, hpd, hpc, aux_sym_398⟩ := aux_lem_6329 h_step_8519 h_step_53716
  set R : Polynomial (MvPolynomial Empty ℤ) := p.map MvPolynomial.C
  have h_step_44942 : ∀ j, R.coeff j = monomial 0 (p.coeff j) := fun j => by
    simp only [R, Polynomial.coeff_map, MvPolynomial.C_apply]
  have h_step_35973 : AuxNs4315 g R := by
    refine ⟨Polynomial.natDegree_map_le.trans hpd, fun j => ⟨?_, ?_⟩⟩
    · rw [h_step_44942, ← C_apply, totalDegree_C]
      exact Nat.zero_le _
    · rw [h_step_44942, support_monomial]
      split_ifs
      · simp
      · rw [Finset.sum_singleton, coeff_monomial, if_pos rfl]
        exact hpc j
  have aux_sym_8036 : ∃ j, aeval (Empty.elim : Empty → k) (R.coeff j) ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, p.coeff j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hp0 (Polynomial.ext fun j => by simpa using h j)
    exact ⟨j, by simpa [R, Polynomial.coeff_map] using hj⟩
  have aux_sym_5102 : R.eval₂ (aeval (Empty.elim : Empty → k)).toRingHom θ = 0 := by
    rw [Polynomial.eval₂_map]
    have : (aeval (Empty.elim : Empty → k)).toRingHom.comp MvPolynomial.C = algebraMap ℤ k := RingHom.ext_int _ _
    rw [this, ← Polynomial.aeval_def, ← aux_sym_398, h_step_29811]
  have h := hR g k Empty Empty.elim θ R h_step_35973 aux_sym_8036 aux_sym_5102
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one] at h
  have hpos : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4157.ht at h
  rw [div_le_iff₀ hpos] at h
  linarith

private theorem mvpoly_option_lem_3 {τ : Type} (θ : k) (d : Option τ →₀ ℕ) (a : ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) (monomial d a) : MvPolynomial τ k) =
      monomial d.some ((a : k) * θ ^ d none) := by
  classical
  rw [aeval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    monomial_eq, eq_intCast, ← map_intCast (C : k →+* MvPolynomial τ k), C_mul, map_pow]
  simp only [Option.elim]
  ring

private theorem coeff_sum_eq_of_mvpoly_lem_26 {τ : Type} (p : MvPolynomial τ k) {S : Finset (τ →₀ ℕ)}
    (h : p.support ⊆ S) : aux_decl_970 p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem coeff_sum_le_of_mvpoly_lem_31 {τ : Type} (p : MvPolynomial τ k) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ aux_decl_970 p := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_26 p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem aux_le_lem_2657 {τ : Type} (a : τ →₀ ℕ) (c : k) : aux_decl_970 (monomial a c) ≤ logHeight₁ c :=
  (coeff_sum_eq_of_mvpoly_lem_26 _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem finrank_log_le_of_mvpoly_lem_2 {τ ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ k) :
    aux_decl_970 (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ k * Real.log t.card) + ∑ j ∈ t, aux_decl_970 (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ k : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc aux_decl_970 (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [aux_decl_970, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ k : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ k * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => coeff_sum_le_of_mvpoly_lem_31 _ _)

theorem mvpoly_finrank_le_lem_4 {τ : Type} {g : ℕ} (θ : k) {q : MvPolynomial (Option τ) ℤ} (hq : aux_sym_388 g q) :
    aux_decl_970 (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) ≤
      (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by
  classical
  have hp : (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k) =
      ∑ d ∈ q.support, monomial d.some ((q.coeff d : k) * θ ^ d none) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => mvpoly_option_lem_3 θ d _
  have hF : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ logHeight₁ θ := zero_le_logHeight₁ θ
  have hcoeff : ∀ d ∈ q.support, (q.coeff d).natAbs ≤ 2 ^ g := fun d hd =>
    (Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hq.2
  have h_step_40155 : q.support.card ≤ 2 ^ g := by
    calc q.support.card = ∑ d ∈ q.support, 1 := by simp
      _ ≤ ∑ d ∈ q.support, (q.coeff d).natAbs :=
          Finset.sum_le_sum fun d hd => Int.natAbs_pos.2 (mem_support_iff.1 hd)
      _ ≤ 2 ^ g := hq.2
  have h_step_11388 : ∀ {N : ℕ}, N ≤ 2 ^ g → Real.log N ≤ g := fun {N} hN => by
    rcases Nat.eq_zero_or_pos N with rfl | aux_sym_6804
    · simp
    calc Real.log N ≤ Real.log ((2 : ℝ) ^ g) := Real.log_le_log (by exact_mod_cast aux_sym_6804) (by exact_mod_cast hN)
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
      _ = g := mul_one _
  have h_step_12338 : ∀ d ∈ q.support, aux_decl_970 (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      finrank ℚ k * g + g * logHeight₁ θ := fun d hd => by
    refine (aux_le_lem_2657 _ _).trans ((logHeight₁_mul_le _ _).trans ?_)
    rw [logHeight₁_pow]
    have he : d none ≤ g := by
      refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hq.1)
      by_cases h0 : d none = 0
      · rw [h0]; exact Nat.zero_le _
      · exact Finset.single_le_sum (f := fun v => d v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h0)
    have hn : logHeight₁ ((q.coeff d : ℤ) : k) ≤ finrank ℚ k * g := by
      have h1 : logHeight₁ ((q.coeff d : ℤ) : k) = logHeight₁ (((q.coeff d).natAbs : ℕ) : k) := by
        rcases Int.natAbs_eq (q.coeff d) with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp
      rw [h1]
      have aux_sym_8036 : (q.coeff d).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (mem_support_iff.1 hd)
      exact (aux_sym_5167.V.aux_sym_286.log_le_lem_500 k _ aux_sym_8036).trans
        (mul_le_mul_of_nonneg_left (h_step_11388 (hcoeff d hd)) hF)
    have : (d none : ℝ) * logHeight₁ θ ≤ g * logHeight₁ θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast he) hT
    linarith
  have hcard : (q.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast h_step_40155
  rw [hp]
  refine (finrank_log_le_of_mvpoly_lem_2 _ _).trans ?_
  have h1 : (∑ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ)) ≤
      q.support.card := by
    have : ∀ d ∈ q.support, ((monomial d.some ((q.coeff d : k) * θ ^ d none)).support.card : ℝ) ≤ 1 :=
      fun d _ => by exact_mod_cast (Finset.card_le_card support_monomial_subset).trans (by simp)
    simpa using Finset.sum_le_sum this
  have h2 : ∑ d ∈ q.support, aux_decl_970 (monomial d.some ((q.coeff d : k) * θ ^ d none)) ≤
      q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
    refine (Finset.sum_le_sum h_step_12338).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (finrank ℚ k : ℝ) * Real.log q.support.card ≤ finrank ℚ k * g :=
    mul_le_mul_of_nonneg_left (h_step_11388 h_step_40155) hF
  have hc0 : (0 : ℝ) ≤ q.support.card := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  calc _ ≤ (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) := by
        gcongr
    _ ≤ (2 ^ g : ℝ) * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
        have : (q.support.card : ℝ) * (finrank ℚ k * g) + q.support.card * (finrank ℚ k * g + g * logHeight₁ θ) ≤
            q.support.card * (2 * g * (finrank ℚ k + logHeight₁ θ)) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hg0 hT, mul_nonneg hF hg0]) hc0
        exact this.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = (g * 2 ^ (g + 1) : ℝ) * (finrank ℚ k + logHeight₁ θ) := by ring

theorem mvpoly_aeval_le_lem_29 {τ : Type} (θ : k) (q : MvPolynomial (Option τ) ℤ) :
    (aeval (fun v : Option τ => v.elim (C θ) X) q : MvPolynomial τ k).totalDegree ≤ q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [mvpoly_option_lem_3]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  rw [Finsupp.sum_option_index d (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

theorem aux_sym_5031 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hR : AuxNs5666.AuxNs1919 G) {g r m n : ℕ} {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (hex : aux_sym_6190 g fun _ : Unit => θ) (hmn : m + n + r ≤ g)
    {ρ₁ : Fin m → MvPolynomial (Fin (r + 1)) k}
    {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (h_step_38953 : ∀ i, AuxNs302 g θ (ρ₁ i))
    (hls : ∀ j l, ∃ q, aux_sym_388 g q ∧ aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) :
    ∑ i, aux_decl_970 (ρ₁ i) + ∑ j, ∑ l, aux_decl_970 (law j l) + (finrank ℚ k : ℝ) ≤
      ((G^[2] g : ℕ) : ℝ) ^ (G^[2] g + 12) := by
  set A := G^[2] g with hA
  have hgA : g + 2 ≤ A := (hG.aux_le_lem_2123 g).trans (le_trans (by omega) (hG.aux_le_lem_2123 (G g)))
  have h_step_5078 : G g + 2 ≤ A := hG.aux_le_lem_2123 (G g)
  have hfin : finrank ℚ k ≤ g := finrank_le_lem hθ hex
  have h_step_10994 : logHeight₁ θ ≤ finrank ℚ k * G g := aux_le_lem_4823 hR hex
  have hK : m + n * (r + 1) ≤ A ^ 3 := by
    have h1 : m + n * (r + 1) ≤ A + A * A := add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have h2 : A + A * A ≤ A ^ 3 := by nlinarith
    omega
  have hB : g * 2 ^ (g + 1) ≤ A ^ (A + 1) := by
    have h1 : 2 ^ (g + 1) ≤ A ^ A :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : g + 1 ≤ A)).trans (Nat.pow_le_pow_left (by omega) _)
    calc g * 2 ^ (g + 1) ≤ A * A ^ A := Nat.mul_le_mul (by omega) h1
      _ = A ^ (A + 1) := by ring
  have hs0 : (finrank ℚ k : ℝ) + logHeight₁ θ ≤ (A : ℝ) ^ 3 := by
    have h1 : (finrank ℚ k : ℝ) * G g ≤ (A : ℝ) * A :=
      mul_le_mul (by exact_mod_cast (by omega : finrank ℚ k ≤ A)) (by exact_mod_cast (by omega : G g ≤ A))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (A : ℝ) + A * A ≤ (A : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
      nlinarith
    have h3 : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
    linarith
  have aux_sym_4786 : (0 : ℝ) ≤ finrank ℚ k + logHeight₁ θ := add_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ θ)
  set C₀ : ℝ := ((g * 2 ^ (g + 1) : ℕ) : ℝ) * (finrank ℚ k + logHeight₁ θ) with hC₀
  have h_step_9996 : ∀ i, aux_decl_970 (ρ₁ i) ≤ C₀ := fun i => by
    obtain ⟨q, hq, he⟩ := h_step_38953 i
    rw [← he]
    unfold AuxNs4389.aux_sym_9076
    refine (mvpoly_finrank_le_lem_4 θ hq).trans (le_of_eq ?_)
    rw [hC₀]
    push_cast
    ring
  have hlh : ∀ j l, aux_decl_970 (law j l) ≤ C₀ := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    simpa [hC₀] using mvpoly_finrank_le_lem_4 θ hq
  have h_step_39682 : ∑ i, aux_decl_970 (ρ₁ i) ≤ m * C₀ := by
    refine (Finset.sum_le_sum fun i _ => h_step_9996 i).trans ?_
    simp
  have h_step_10244 : ∑ j, ∑ l, aux_decl_970 (law j l) ≤ n * ((r + 1) * C₀) := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hlh j l).trans ?_
    simp
  have h_step_29006 : C₀ ≤ (A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3 :=
    mul_le_mul (by exact_mod_cast hB) hs0 aux_sym_4786 (by positivity)
  have h_step_11496 : (m : ℝ) + n * (r + 1) ≤ (A : ℝ) ^ 3 := by exact_mod_cast hK
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have aux_sym_9176 : 0 ≤ C₀ := by positivity
  have h_step_30808 : (finrank ℚ k : ℝ) ≤ A := by exact_mod_cast (by omega : finrank ℚ k ≤ A)
  have h_step_35244 : (A : ℝ) ≤ (A : ℝ) ^ (A + 7) := le_self_pow₀ (by linarith) (by omega)
  calc ∑ i, aux_decl_970 (ρ₁ i) + ∑ j, ∑ l, aux_decl_970 (law j l) + (finrank ℚ k : ℝ)
      ≤ ((m : ℝ) + n * (r + 1)) * C₀ + A := by nlinarith
    _ ≤ (A : ℝ) ^ 3 * ((A : ℝ) ^ (A + 1) * (A : ℝ) ^ 3) + A := by gcongr
    _ = (A : ℝ) ^ (A + 7) + A := by ring
    _ ≤ 2 * (A : ℝ) ^ (A + 7) := by linarith
    _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 7) := mul_le_mul_of_nonneg_right hA2 (by positivity)
    _ = (A : ℝ) ^ (A + 8) := by ring
    _ ≤ (A : ℝ) ^ (A + 12) := pow_le_pow_right₀ (by linarith) (by omega)

end AuxNs3019.AuxNs3294.AuxNs1304
