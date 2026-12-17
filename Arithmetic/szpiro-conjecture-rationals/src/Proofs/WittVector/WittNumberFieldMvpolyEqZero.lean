module
public import Proofs.NumberField.NumberFieldMvpolyMatrix65

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

namespace WittNumberFieldNs2

theorem aux_eq_zero_lem_2157 : aux_sym_17 0 = 0 := by
  simp [aux_sym_17]

theorem log_eq_lem_69 {x : ℤ} (hx : x ≠ 0) : aux_sym_17 x = Real.log |(x : ℝ)| := by
  unfold aux_sym_17
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem aux_eq_lem_11461 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_17 (x * y) = aux_sym_17 x + aux_sym_17 y := by
  rw [log_eq_lem_69 (mul_ne_zero hx hy), log_eq_lem_69 hx, log_eq_lem_69 hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem aux_eq_lem_15958 {x : ℤ} (hx : x ≠ 0) (m : ℕ) : aux_sym_17 (x ^ m) = m * aux_sym_17 x := by
  rw [log_eq_lem_69 (pow_ne_zero m hx), log_eq_lem_69 hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem log_eq_lem_24 {w : ℕ} (hw : 0 < w) : aux_sym_17 (w : ℤ) = Real.log w := by
  rw [log_eq_lem_69 (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem finrank_norm_eq_of_number_field_lem_2 (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem aux_lem_9790 (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem aux_lem_6227 (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem aux_le_lem_7276 {a d E K : ℕ} (hK : 2 ≤ K) {γ' J h_step_52782 aux_sym_2152 H C D : ℝ} (aux_sym_5952 : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * h_step_52782) (hx : d * H ≤ aux_sym_2152 + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * h_step_52782 + E * aux_sym_2152) / J := by
  rw [le_div_iff₀ aux_sym_5952]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h_step_24797 : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem aux_lem_6889 {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (h_step_54597 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have h_step_12338 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_step_27497 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [h_step_12338]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_54597 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => h_step_27497 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, h_step_12338]
  have := hG j
  nlinarith

end WittNumberFieldNs2

open WittNumberFieldNs2 in
theorem aux_lem_3886 : auxDef_2977 := by
  intro aux_sym_8186 wide aux_sym_814 bound point form h_step_53545 hcoeff h_step_7141 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, h_step_10470, h_step_23039, h_step_4715⟩ := aux_lem_9790 σ κ
  obtain ⟨N, h_step_52726, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := aux_sym_814 d N n k a a' κ E hn
  obtain ⟨C, aux_sym_9176, h_step_16316⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have aux_sym_9449 : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := aux_lem_6227 (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, h_step_22062, h_step_15953, hK2, hKC, h_step_10545, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨h_step_42640, h_step_43467, h_step_10817⟩ := wide d (auxDef_117 α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have aux_sym_9197 : 0 < C + 1 := by linarith
  have h_step_20001 : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) aux_sym_9176
    nlinarith
  obtain ⟨ρ, h_step_22640, h_step_36804, h_step_8854, hρr, h_step_28124⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ h_step_42640 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (h_step_42640 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos h_step_43467 aux_sym_9197) (lt_min (div_pos hr (by linarith)) (div_pos one_pos h_step_20001)))
    · rw [mul_comm, ← le_div_iff₀ aux_sym_9197]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ h_step_20001]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, h_step_22640, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu h_step_12634
  by_contra aux_sym_4336
  obtain ⟨h_step_54600, h_step_53332⟩ := aux_sym_8186 F
  have h_step_2009 : aux_sym_7133 F ≤ ρ * J := hIP.discr
  have aux_sym_5952 : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have h_step_2540 : ∀ y : 𝓞 F, 0 ≤ aux_sym_2211 y := fun y => (h_step_53332 y 0).2.2.2.1
  have h_step_8071 : C * aux_sym_7133 F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * aux_sym_7133 F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left h_step_2009 aux_sym_9176
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 aux_sym_5952.le
      _ = r * J / 4 := by ring
  have h_step_19454 : E * C * aux_sym_7133 F ≤ J / 2 := by
    have h_step_4308 : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) aux_sym_9176
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * aux_sym_7133 F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left h_step_2009 h_step_4308
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 aux_sym_5952.le
      _ = J / 2 := by ring
  have h_step_51702 : ∀ b : μ → 𝓞 F, (∀ i, aux_sym_2211 (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra aux_sym_989
    exact aux_sym_4336 (form σ μ κ mon h_step_10470 h_step_23039 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr aux_sym_5952).le hb aux_sym_989 hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, aux_sym_6395, hxC, h_step_33534, hm, h_step_7177, hP, aux_sym_8921⟩ :=
    h_step_16316 F hd ρ J c z τ M h_step_22640 h_step_36804 hIP h_step_51702
  have hden : aux_sym_636 c (z ∘ .inl) den ≠ 0 := hIP.aux_sym_3930
  have h_step_22591 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have h_step_13014 : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * aux_sym_636 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with h_step_45036
  have h_step_208 : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_22591 hden) h_step_13014) aux_sym_6395)
  have aux_sym_7333 := hIP.modulus.1
  have h_step_11556 : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero aux_sym_7333 h_step_208
  have h_step_53535 : aux_sym_17 (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [aux_eq_lem_11461 aux_sym_7333 h_step_208]
    have h1 := hIP.modulus.2
    have h2 : aux_sym_17 (Algebra.norm ℤ P) ≤ d * aux_sym_2211 P := by
      rw [← hd]
      exact (h_step_53332 P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right h_step_10545 aux_sym_5952.le
    nlinarith
  have h_step_25240 : Algebra.norm ℤ (aux_sym_636 c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [h_step_45036, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', h_step_25844, h_step_31292⟩ : ∃ τ' : auxDef_117 α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = aux_sym_2211 (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => aux_sym_2211 (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have h_step_27669 : τ' ∘ Sum.inl = τ := funext h_step_25844
  have hsize : ∀ l, aux_sym_2211 (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [h_step_25844, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (h_step_2540 _).trans h1) aux_sym_5952
      exact ⟨h1, h2.trans (by exact_mod_cast h_step_15953), h0, by linarith⟩
    · rw [h_step_31292]
      have h1 : aux_sym_2211 (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ aux_sym_5952]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ aux_sym_5952.ne').ge, h1.trans hKC, div_nonneg (h_step_2540 _) aux_sym_5952.le, by linarith⟩
  have h_step_34480 : C * ρ * J ≤ h_step_42640 * J := mul_le_mul_of_nonneg_right (by nlinarith) aux_sym_5952.le
  have h_step_10766 : ∀ q, (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, aux_sym_2211 ((mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ h_step_42640 * J) ∧
      eval x (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (aux_sym_8921 q).1.trans hKC, fun m => ((aux_sym_8921 q).2 m).trans h_step_34480, hrel q⟩
  have hdisc : aux_sym_7133 F ≤ h_step_42640 * J := h_step_2009.trans (mul_le_mul_of_nonneg_right (by nlinarith) aux_sym_5952.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_step_22591
  have h_step_6735 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, aux_eq_zero_lem_2157, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have h_step_43826 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (aux_sym_17 (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, h_step_31292, hx2, map_mul, map_pow, map_pow,
      aux_eq_lem_11461 (pow_ne_zero _ h_step_6735) (pow_ne_zero _ hN1), aux_eq_lem_15958 h_step_6735, aux_eq_lem_15958 hN1]
    exact aux_le_lem_7276 hK2 aux_sym_5952 hzu h_step_7177 h_step_19454
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, AuxNs2862 p (aux_sym_1256.aux_sym_7932 p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm h_step_41104 h_step_19372 i
    rw [h_step_27669]
    refine h_step_12634 p (by omega) (fun h => h_step_41104 (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine h_step_53545 p (aux_sym_1256.aux_sym_7932 p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [h_step_7141 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => h_step_41104 (h.trans h_step_25240)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, h_step_41104, h_step_19372, hnorm, -⟩ := h_step_10817 F hd J x
      (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_step_10766 (fun _ _ => ⟨by show 1 ≤ K; omega, h_step_43826⟩) h_step_11556 h_step_53535
    obtain ⟨-, -, -, -, h, aux_sym_8036, hhom, -⟩ := key p ϕ hnorm h_step_41104 h_step_19372 ⟨0, aux_sym_1538⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp aux_sym_8036
    obtain ⟨b, -⟩ := h_step_4715 m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have h_step_50084 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := h_step_2540 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have h_step_13752 : aux_sym_2211 (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (h_step_53332 0 0).2.2.2.2.2.2.2.2.2, log_eq_lem_24 hw]
  have h_step_12667 : aux_sym_17 (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, finrank_norm_eq_of_number_field_lem_2, hd, aux_eq_lem_15958 (by exact_mod_cast hw.ne'), log_eq_lem_24 hw]
  have h_step_20523 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [h_step_31292, h_step_13752]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ aux_sym_5952]
    linarith
  have h_step_54597 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ aux_sym_5952]
    exact h_step_33534
  have h_step_52148 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [h_step_31292, div_le_iff₀ aux_sym_5952, sub_mul, div_mul_cancel₀ _ aux_sym_5952.ne']
    have := hm b i
    linarith
  have h_step_47959 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
    linarith
  obtain ⟨h_step_7962, h_step_36894, h_step_46735⟩ : ∃ h_step_7962 : ℕ → ℝ, h_step_7962 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, h_step_7962 (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have h_step_22418 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ h_step_7962 j ∧ h_step_7962 j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (aux_sym_17 (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← h_step_36894] at h_step_43826
      exact ⟨by show 1 ≤ K; omega, h_step_43826⟩
    · show G j ≤ K ∧ 0 ≤ h_step_7962 (j + 1) ∧
        h_step_7962 (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (aux_sym_17 (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [h_step_46735]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) aux_sym_9449) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_47959)
            (hsize _).2.2.1))
      · rw [h_step_46735, h_step_20523, h_step_12667, mul_div_assoc]
        exact aux_lem_6889 (by omega) hr h_step_54597 hG j
  obtain ⟨p, hp, ϕ, h_step_41104, h_step_19372, hnorm, h_step_17180⟩ := h_step_10817 F hd J x
    (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' h_step_7962
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_step_10766 h_step_22418 h_step_11556 h_step_53535
  have hdvd := hk₀ K h_step_22062 γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) h_step_7962 F c x p ϕ hnorm
    (fun i => h_step_52726 _ _) h_step_10470 h_step_4715 (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) h_step_52148
    (key p ϕ hnorm h_step_41104 h_step_19372) h_step_36894.ge (fun j _ => (h_step_46735 j).ge) h_step_17180
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact h_step_41104 (dvd_mul_of_dvd_right hdvd M)

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
