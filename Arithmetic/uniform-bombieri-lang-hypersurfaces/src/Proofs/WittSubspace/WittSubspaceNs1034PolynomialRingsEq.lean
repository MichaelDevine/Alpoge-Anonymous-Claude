module
public import Proofs.PolynomialRings.WittSubspaceNs1034MvpolyPolyFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

namespace WittSubspaceNs332

theorem polynomial_rings_eq_zero_lem_516 : artinGaloisDef 0 = 0 := by
  simp [artinGaloisDef]

theorem log_abs_eq_lem_20 {x : ℤ} (hx : x ≠ 0) : artinGaloisDef x = Real.log |(x : ℝ)| := by
  unfold artinGaloisDef
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem log_ne_zero_lem_20 {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef (x * y) = artinGaloisDef x + artinGaloisDef y := by
  rw [log_abs_eq_lem_20 (mul_ne_zero hx hy), log_abs_eq_lem_20 hx, log_abs_eq_lem_20 hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem abs_le_lem_2358 {x : ℤ} (hx : x ≠ 0) (m : ℕ) : artinGaloisDef (x ^ m) = m * artinGaloisDef x := by
  rw [log_abs_eq_lem_20 (pow_ne_zero m hx), log_abs_eq_lem_20 hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem log_abs_eq_lem_2 {w : ℕ} (hw : 0 < w) : artinGaloisDef (w : ℤ) = Real.log w := by
  rw [log_abs_eq_lem_20 (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem finrank_eq_lem_2 (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem InjDegStruct (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem witt_subspace_le_of_log_abs_lem (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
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

theorem witt_subspace_le_lem_938 {a d E K : ℕ} (hK : 2 ≤ K) {γ' J h_step_hyp_59640 MatrixLinearNs618 H C D : ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * h_step_hyp_59640) (hx : d * H ≤ MatrixLinearNs618 + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * h_step_hyp_59640 + E * MatrixLinearNs618) / J := by
  rw [le_div_iff₀ matrix_eq_zero_lem_168]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h_step_hyp_28052 : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem matrix_linear_eq_lem_2874 {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (h_norm_le_hyp_174 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have h_abs_hyp_36 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_le_hyp_7684 : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [h_abs_hyp_36]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_norm_le_hyp_174 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => h_le_hyp_7684 i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, h_abs_hyp_36]
  have := hG j
  nlinarith

end WittSubspaceNs332

open WittSubspaceNs332 in
theorem coeff_eq_lem_130 : IsCoeffEqPred8 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 wide zmodDef_14 bound point form h_step_hyp_60504 hcoeff h_step_hyp_8120 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, h_step_hyp_11890, h_step_hyp_26064, h_step_hyp_5364⟩ := InjDegStruct σ κ
  obtain ⟨N, h_nat_deg_le_hyp_108, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := zmodDef_14 d N n k a a' κ E hn
  obtain ⟨C, val_fld_5594, h_step_hyp_18460⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have matrix_linear_exists_lem_1318 : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := witt_subspace_le_of_log_abs_lem (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, h_step_hyp_24918, h_le_hyp_4358, hK2, hKC, h_step_hyp_11968, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨h_step_hyp_48196, h_mem_hyp_3336, h_mem_hyp_874⟩ := wide d (MvpolyPolyAbsStruct α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have val_fld_5610 : 0 < C + 1 := by linarith
  have h_step_hyp_22614 : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) val_fld_5594
    nlinarith
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, h_cont_hyp_48, hρr, h_step_hyp_31890⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ h_step_hyp_48196 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (h_step_hyp_48196 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos h_mem_hyp_3336 val_fld_5610) (lt_min (div_pos hr (by linarith)) (div_pos one_pos h_step_hyp_22614)))
    · rw [mul_comm, ← le_div_iff₀ val_fld_5610]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ h_step_hyp_22614]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, h_lt_hyp_894, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu h_step_hyp_14332
  by_contra sumDef_264
  obtain ⟨h_le_hyp_15032, h_eq_hyp_9320⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 F
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ ρ * J := hIP.discr
  have matrix_eq_zero_lem_168 : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have h_step_hyp_2940 : ∀ y : 𝓞 F, 0 ≤ logHeightFinrankDef_2 y := fun y => (h_eq_hyp_9320 y 0).2.2.2.1
  have h_step_hyp_9172 : C * discrLogAbsDef_6 F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * discrLogAbsDef_6 F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left h_le_hyp_554 val_fld_5594
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 matrix_eq_zero_lem_168.le
      _ = r * J / 4 := by ring
  have h_le_hyp_5404 : E * C * discrLogAbsDef_6 F ≤ J / 2 := by
    have h_step_hyp_4904 : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) val_fld_5594
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * discrLogAbsDef_6 F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left h_le_hyp_554 h_step_hyp_4904
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 matrix_eq_zero_lem_168.le
      _ = J / 2 := by ring
  have h_step_hyp_58416 : ∀ b : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra polynomial_rings_eq_lem_496
    exact sumDef_264 (form σ μ κ mon h_step_hyp_11890 h_step_hyp_26064 F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr matrix_eq_zero_lem_168).le hb polynomial_rings_eq_lem_496 hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, diff_det_eq_of_matrix_lem_6, hxC, h_log_le_hyp_642, hm, h_step_hyp_8168, hP, IsPolyCoeffNatDegLePred6⟩ :=
    h_step_hyp_18460 F hd ρ J c z τ M h_lt_hyp_894 h_le_hyp_10326 hIP h_step_hyp_58416
  have hden : abelianHeightsDef_36 c (z ∘ .inl) den ≠ 0 := hIP.artin_galois_ne_zero_of_matrix_det_lem
  have h_ne_zero_hyp_790 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have h_step_hyp_14768 : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * abelianHeightsDef_36 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with h_step_hyp_50862
  have h_eq_zero_hyp_4 : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h_ne_zero_hyp_790 hden) h_step_hyp_14768) diff_det_eq_of_matrix_lem_6)
  have prop_fld_1538 := hIP.modulus.1
  have h_ne_zero_hyp_386 : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero prop_fld_1538 h_eq_zero_hyp_4
  have h_le_hyp_14772 : artinGaloisDef (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [log_ne_zero_lem_20 prop_fld_1538 h_eq_zero_hyp_4]
    have h1 := hIP.modulus.2
    have h2 : artinGaloisDef (Algebra.norm ℤ P) ≤ d * logHeightFinrankDef_2 P := by
      rw [← hd]
      exact (h_eq_hyp_9320 P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right h_step_hyp_11968 matrix_eq_zero_lem_168.le
    nlinarith
  have h_step_hyp_28556 : Algebra.norm ℤ (abelianHeightsDef_36 c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [h_step_hyp_50862, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', h_step_hyp_29260, h_step_hyp_35496⟩ : ∃ τ' : MvpolyPolyAbsStruct α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = logHeightFinrankDef_2 (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => logHeightFinrankDef_2 (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have h_step_hyp_31370 : τ' ∘ Sum.inl = τ := funext h_step_hyp_29260
  have hsize : ∀ l, logHeightFinrankDef_2 (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [h_step_hyp_29260, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (h_step_hyp_2940 _).trans h1) matrix_eq_zero_lem_168
      exact ⟨h1, h2.trans (by exact_mod_cast h_le_hyp_4358), h0, by linarith⟩
    · rw [h_step_hyp_35496]
      have h1 : logHeightFinrankDef_2 (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ matrix_eq_zero_lem_168]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne').ge, h1.trans hKC, div_nonneg (h_step_hyp_2940 _) matrix_eq_zero_lem_168.le, by linarith⟩
  have h_le_hyp_9684 : C * ρ * J ≤ h_step_hyp_48196 * J := mul_le_mul_of_nonneg_right (by nlinarith) matrix_eq_zero_lem_168.le
  have h_step_hyp_12212 : ∀ q, (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, logHeightFinrankDef_2 ((mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ h_step_hyp_48196 * J) ∧
      eval x (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (IsPolyCoeffNatDegLePred6 q).1.trans hKC, fun m => ((IsPolyCoeffNatDegLePred6 q).2 m).trans h_le_hyp_9684, hrel q⟩
  have hdisc : discrLogAbsDef_6 F ≤ h_step_hyp_48196 * J := h_le_hyp_554.trans (mul_le_mul_of_nonneg_right (by nlinarith) matrix_eq_zero_lem_168.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_ne_zero_hyp_790
  have h_step_hyp_7662 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, polynomial_rings_eq_zero_lem_516, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have h_prod_hyp_26 : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (artinGaloisDef (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, h_step_hyp_35496, hx2, map_mul, map_pow, map_pow,
      log_ne_zero_lem_20 (pow_ne_zero _ h_step_hyp_7662) (pow_ne_zero _ hN1), abs_le_lem_2358 h_step_hyp_7662, abs_le_lem_2358 hN1]
    exact witt_subspace_le_lem_938 hK2 matrix_eq_zero_lem_168 hzu h_step_hyp_8168 h_le_hyp_5404
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, WittSubspaceNs468 p (MatrixLinearNs370.AlgClosureLoc6 p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm h_not_hyp_164 h_eq_hyp_3408 i
    rw [h_step_hyp_31370]
    refine h_step_hyp_14332 p (by omega) (fun h => h_not_hyp_164 (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine h_step_hyp_60504 p (MatrixLinearNs370.AlgClosureLoc6 p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [h_step_hyp_8120 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => h_not_hyp_164 (h.trans h_step_hyp_28556)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, h_not_hyp_164, h_eq_hyp_3408, hnorm, -⟩ := h_mem_hyp_874 F hd J x
      (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_step_hyp_12212 (fun _ _ => ⟨by show 1 ≤ K; omega, h_prod_hyp_26⟩) h_ne_zero_hyp_386 h_le_hyp_14772
    obtain ⟨-, -, -, -, h, coeff_ne_zero_of_val_lem, hhom, -⟩ := key p ϕ hnorm h_not_hyp_164 h_eq_hyp_3408 ⟨0, core_arithmetic_eq_lem_3242⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
    obtain ⟨b, -⟩ := h_step_hyp_5364 m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have h_log_le_hyp_1092 : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := h_step_hyp_2940 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have h_step_hyp_15576 : logHeightFinrankDef_2 (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (h_eq_hyp_9320 0 0).2.2.2.2.2.2.2.2.2, log_abs_eq_lem_2 hw]
  have h_deg_tot_deg_le_hyp : artinGaloisDef (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, finrank_eq_lem_2, hd, abs_le_lem_2358 (by exact_mod_cast hw.ne'), log_abs_eq_lem_2 hw]
  have h_step_hyp_23186 : τ' (.inr (.inl 3)) = Real.log w / J := by rw [h_step_hyp_35496, h_step_hyp_15576]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ matrix_eq_zero_lem_168]
    linarith
  have h_norm_le_hyp_174 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ matrix_eq_zero_lem_168]
    exact h_log_le_hyp_642
  have h_mem_hyp_4058 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [h_step_hyp_35496, div_le_iff₀ matrix_eq_zero_lem_168, sub_mul, div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne']
    have := hm b i
    linarith
  have h_le_hyp_13298 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
    linarith
  obtain ⟨h_step_hyp_9052, h_step_hyp_41812, h_step_hyp_52784⟩ : ∃ h_step_hyp_9052 : ℕ → ℝ, h_step_hyp_9052 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, h_step_hyp_9052 (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have h_le_hyp_6232 : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ h_step_hyp_9052 j ∧ h_step_hyp_9052 j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (artinGaloisDef (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← h_step_hyp_41812] at h_prod_hyp_26
      exact ⟨by show 1 ≤ K; omega, h_prod_hyp_26⟩
    · show G j ≤ K ∧ 0 ≤ h_step_hyp_9052 (j + 1) ∧
        h_step_hyp_9052 (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (artinGaloisDef (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [h_step_hyp_52784]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) matrix_linear_exists_lem_1318) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_13298)
            (hsize _).2.2.1))
      · rw [h_step_hyp_52784, h_step_hyp_23186, h_deg_tot_deg_le_hyp, mul_div_assoc]
        exact matrix_linear_eq_lem_2874 (by omega) hr h_norm_le_hyp_174 hG j
  obtain ⟨p, hp, ϕ, h_not_hyp_164, h_eq_hyp_3408, hnorm, h_mem_hyp_1406⟩ := h_mem_hyp_874 F hd J x
    (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' h_step_hyp_9052
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_step_hyp_12212 h_le_hyp_6232 h_ne_zero_hyp_386 h_le_hyp_14772
  have hdvd := hk₀ K h_step_hyp_24918 γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) h_step_hyp_9052 F c x p ϕ hnorm
    (fun i => h_nat_deg_le_hyp_108 _ _) h_step_hyp_11890 h_step_hyp_5364 (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) h_mem_hyp_4058
    (key p ϕ hnorm h_not_hyp_164 h_eq_hyp_3408) h_step_hyp_41812.ge (fun j _ => (h_step_hyp_52784 j).ge) h_mem_hyp_1406
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact h_not_hyp_164 (dvd_mul_of_dvd_right hdvd M)

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
