module
public import Proofs.General.AuxLemmas725
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.NumberField.NumberFieldMvpolyLe4
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly82

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial

namespace AuxNs888

theorem aux_sym_6714 {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_388 g q) (hg : g ≤ g') :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_sym_7476 {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} (h : AuxNs4373 g θ ρ ω) (hg : g ≤ g') :
    AuxNs4373 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  refine ⟨h1, ⟨μ, hμ, aux_sym_6714 h_step_34433 hg, h_step_41775⟩, h3.trans hg, h4.trans hg, h5.trans hg, aux_sym_10106.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, aux_sym_6714 hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := h_step_21241 a b l
    exact ⟨q, aux_sym_6714 hq hg, e⟩

theorem aux_sym_8510 (g : ℕ) : g ≤ aux_sym_8316 g := by
  unfold aux_sym_8316
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_2307 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ aux_sym_8316 g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold aux_sym_8316
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_3209 {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ aux_sym_8316 g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ aux_sym_8316 g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold aux_sym_8316
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem finrank_coeff_le_of_number_field_lem [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → AuxNs6794 r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (AuxNs6794 r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (aux_sym_4479 (w p.1 p.2)).support,
        logHeight₁ ((aux_sym_4479 (w p.1 p.2)).coeff α) ≤
      (aux_sym_8316 g : ℝ) ^ 4 * t + (aux_sym_8316 g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := aux_le_lem_3209 hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (AuxNs6794 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_le_lem_424 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have h_step_40155 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← h_step_50861] at hN h_step_40155 hK1 hK2
  obtain ⟨aux_sym_5884, h_step_2343⟩ : ∃ aux_sym_5884 : ℝ, aux_sym_5884 = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← h_step_2343] at hw ⊢
  have h_step_23571 : 0 ≤ aux_sym_5884 := by
    rw [h_step_2343]
    exact Nat.cast_nonneg _
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * aux_sym_5884 := ⟨_, rfl⟩
  rw [← h_step_47949] at hw
  have hY : 0 ≤ Y := by
    rw [h_step_47949]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) h_step_23571)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (aux_sym_4479 (w p.1 p.2)).support, logHeight₁ ((aux_sym_4479 (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * aux_sym_5884) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have h_step_7475 : (Fintype.card (AuxNs6794 r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * aux_sym_5884 ≤ N * Y + N ^ 2 * aux_sym_5884 :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) h_step_23571)
    calc ∑ α ∈ (aux_sym_4479 (w d i)).support, logHeight₁ ((aux_sym_4479 (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := coeff_sum_le_of_number_field_lem_5 _
      _ ≤ ∑ _e : AuxNs6794 r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * aux_sym_5884) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (AuxNs6794 r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * aux_sym_5884) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * aux_sym_5884) := mul_le_mul h_step_7475 hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_step_23571)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast h_step_40155
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * aux_sym_5884) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * aux_sym_5884)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * aux_sym_5884)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_step_23571)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * aux_sym_5884 := by
        rw [h_step_47949]
        ring
    _ ≤ (aux_sym_8316 g : ℝ) ^ 4 * t + (aux_sym_8316 g : ℝ) ^ 5 * aux_sym_5884 :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) h_step_23571)

theorem aux_le_lem_7652 {a c S t δ aux_sym_5884 q aux_sym_7392 aux_sym_5701 : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h_step_23571 : 0 ≤ aux_sym_5884) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * aux_sym_5884) (h : aux_sym_7392 ≤ a * (c + S) + aux_sym_5701 * δ) :
    aux_sym_7392 ≤ a * q ^ 4 * (c + t) + (aux_sym_5701 + a * q ^ 5 * aux_sym_5884) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * aux_sym_5884 ≤ q ^ 5 * aux_sym_5884 * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) h_step_23571) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * aux_sym_5884 * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end AuxNs888

open AuxNs888 AuxNs3590 in
theorem aux_lem_5608 : AuxNs888 := by
  intro A B h_step_39246 g k _ _ θ r ι ι' _ _ ρ hρ ω G aux_sym_2720 aux_sym_446 hD h_step_25479 σ h_step_47735 hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.aux_sym_356 (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have h_step_19237 : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.AuxNs346 fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, h_step_34433, h_step_41775⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs aux_sym_6647 h_step_43670 using fun d : Fin (g ^ 2 + 1) =>
    aux_lem_3207 hμ h_step_34433 h_step_41775 hσ h_step_25479 F F' E y' b h_step_19237 (d : ℕ)
  have h_step_36605 : AuxNs70 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => aux_sym_4479 (w p.1 p.2) :=
    fun p => ⟨_, aux_lem_3015 _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (AuxNs6794 r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_le_lem_424 r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ aux_sym_8316 g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (aux_le_lem_2307 hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have aux_sym_8921 : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (aux_sym_4479 (w p.1 p.2)).totalDegree ≤ aux_sym_8316 g :=
    fun p => (aux_lem_3015 _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ aux_sym_8316 g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (aux_le_lem_2307 hr))
      omega)
  have aux_sym_10283 : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have h_step_23016 : P.aux_sym_7508 fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => aux_sym_4479 (w p.1 p.2) := by
    rw [AuxStruct13.AuxNs346.aux_sym_7477 h_step_36605 hP]
    rintro ⟨d, i⟩
    rw [alg_hom_aeval_eq_lem_16]
    refine (aux_sym_6647 d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', h_step_44661, hPQ'⟩ := exists_of_mvpoly_alg_hom_lem_2 hρ G h_step_47735 ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := aeval_eq_zero_of_mvpoly_lem hρ G h_step_47735 hP h_step_44661 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases h_step_39246 (aux_sym_8316 g) k θ r ι _ ρ hρ ω G aux_sym_2720 aux_sym_446 (aux_sym_7476 hD (aux_sym_8510 g)) F E _ h_step_36605 hcard
    aux_sym_8921 z P hP h_step_23016 with ⟨H, hH, h_step_15504⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := h_step_15504 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := AuxStruct13.aux_lem_21389 (P + c)
    rw [AuxStruct13.AuxNs346.aux_sym_7477 h_step_36605 hx] at hon
    refine of_mvpoly_aeval_lem_23 hρ G h_step_47735 hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (mvpolyAevalDef_86 (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (aux_sym_6647 ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← alg_hom_aeval_eq_lem_16]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (mvpolyAevalDef_86 (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := mvpoly_le_of_option_aeval_lem (hσ i) (h_step_25479 j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := finrank_coeff_le_of_number_field_lem hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := h_step_43670 d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have aux_sym_1386 : (1 : ℝ) ≤ aux_sym_8316 g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold aux_sym_8316; positivity)
    have := aux_le_lem_7652 (Nat.cast_nonneg _) (ω.le_of_number_field_lem_72 z) (Nat.cast_nonneg _) aux_sym_1386 hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end AuxNs3019.AuxNs3294
