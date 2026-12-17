module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs

@[expose] public section

namespace aux_sym_10207.AuxNs404.MeasurableIntegralNs

open aux_sym_9833 aux_sym_9833.Field.AuxNs305 Real

section AuxNs4317

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def auxDef_7767 (f : G → ℝ → ℝ) (h_step_23458 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = h_step_23458 then f h_step_23458 u else 0

theorem aux_lem_22878 {f : G → ℝ → ℝ} (hf : AuxNs5212 f) (h_step_23458 : G) : AuxNs5212 (auxDef_7767 f h_step_23458) := by
  intro τ
  by_cases h : τ = h_step_23458
  · have e : auxDef_7767 f h_step_23458 τ = f h_step_23458 := by funext u; simp [auxDef_7767, h]
    rw [e]; exact hf h_step_23458
  · have e : auxDef_7767 f h_step_23458 τ = fun _ => 0 := by funext u; simp [auxDef_7767, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem card_le_lem_259 {f : G → ℝ → ℝ} (hf : AuxNs5212 f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |integralSumDef_3 T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |aux_sym_127 T f| ≤ Fintype.card G * (n * w) := by
  have aux_sym_1930 : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ h_step_23458 : G, |∫ u in (0 : ℝ)..T, f h_step_23458 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f h_step_23458 u| ≤ n * w := by
    intro h_step_23458
    obtain ⟨h1, h2⟩ := aux_le_lem_7006 (T := T) (aux_lem_22878 hf h_step_23458) hw
      (fun τ u => by
        by_cases h : τ = h_step_23458
        · rw [show auxDef_7767 f h_step_23458 τ u = f h_step_23458 u by simp [auxDef_7767, h]]; exact hn h_step_23458 u
        · rw [show auxDef_7767 f h_step_23458 τ u = 0 by simp [auxDef_7767, h], abs_zero]; exact aux_sym_1930)
      h_step_23458 (fun τ h u => by simp [auxDef_7767, h])
      (fun u hu => hs h_step_23458 u (by simpa [auxDef_7767] using hu))
    have e1 : integralSumDef_3 T (auxDef_7767 f h_step_23458) = ∫ u in (0 : ℝ)..T, f h_step_23458 u * rexp (-u) := by
      rw [integralSumDef_3, Finset.sum_eq_single h_step_23458 (fun τ _ h => by simp [auxDef_7767, h]) (by simp)]
      simp [auxDef_7767]
    have e2 : aux_sym_127 T (auxDef_7767 f h_step_23458) = ∫ u in (0 : ℝ)..T, f h_step_23458 u := by
      rw [aux_sym_127, Finset.sum_eq_single h_step_23458 (fun τ _ h => by simp [auxDef_7767, h]) (by simp)]
      simp [auxDef_7767]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |integralSumDef_3 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_step_19962 : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |aux_sym_127 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_step_19962 : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_sum_lem_9 (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, AuxNs5212 (X i u)) :
    ∑ aux_sym_1303 : F × F, integralSumDef_3 T (sumDef_107 e X aux_sym_1303) =
      (Fintype.card F : ℝ) ^ 2 * integralSumDef_3 T (∑ i, cardSumDef_3 (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ aux_sym_1303 : F × F, integralSumDef_3 T (X i (aux_sym_1303.1 * e i + aux_sym_1303.2)) =
      Fintype.card F * ∑ u, integralSumDef_3 T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, integralSumDef_3 T (X i (a * e i + b)) = ∑ u, integralSumDef_3 T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => integralSumDef_3 T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, AuxNs5212 (cardSumDef_3 (X i)) := fun i =>
    AuxNs5212.smul _ (sum_mem_of_finset_lem_39 _ _ fun u _ => hX i u)
  have rhs : integralSumDef_3 T (∑ i, cardSumDef_3 (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, integralSumDef_3 T (X i u) := by
    rw [sum_eq_of_finset_lem_129 T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cardSumDef_3, aux_eq_lem_7331, sum_eq_of_finset_lem_129 T _ _ fun u _ => hX i u]
  calc ∑ aux_sym_1303 : F × F, integralSumDef_3 T (sumDef_107 e X aux_sym_1303)
      = ∑ aux_sym_1303 : F × F, ∑ i, integralSumDef_3 T (X i (aux_sym_1303.1 * e i + aux_sym_1303.2)) :=
        Finset.sum_congr rfl fun aux_sym_1303 _ => sum_eq_of_finset_lem_129 T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ aux_sym_1303 : F × F, integralSumDef_3 T (X i (aux_sym_1303.1 * e i + aux_sym_1303.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, integralSumDef_3 T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem card_sum_eq_lem_6 (Φ : F × F → ℝ) :
    ∑ aux_sym_1303, Φ aux_sym_1303 = (Fintype.card F : ℝ) ^ 2 * cardSumDef_10 Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cardSumDef_10, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end AuxNs4317

section AuxNs1028

theorem aux_eq_zero_lem_2062 {h_step_9047 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_9047 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (aux_decl_442 h_step_9047 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((h_step_9047 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [aux_decl_442, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ h_step_9047 := by exact_mod_cast (by omega : j + 1 ≤ h_step_9047)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem measurable_ne_zero_lem {h_step_9047 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_9047 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 f j : ℝ)) s) ∧
      (∀ u, |aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 f j : ℝ)) s u) ∧
      ∀ u, aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurable_lem_16 _ _ _, fun u => aux_le_lem_5552 (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => aux_le_lem_8823 hη (fun j hj => aux_eq_zero_lem_2062 hη hβ hf j hj) hu⟩
  · show |(aux_decl_442 h_step_9047 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((h_step_9047 : ℤ) - 1 - j)
  · unfold aux_sym_7892
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem integral_exp_lem {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s h_step_9047 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + h_step_9047 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < h_step_9047) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - h_step_9047 : ℤ) : ℝ) * η) * aux_sym_2427.wt (aux_sym_2427.aux_decl_583 d) η m 0 h_step_9047 =
      x * ∫ u in (0 : ℝ)..Real.log x, aux_sym_7892 η (fun j => (aux_decl_442 h_step_9047 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := integral_exp_lem_4 hx hη hK (s := s) (m := m) (ψ := aux_decl_442 h_step_9047 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((h_step_9047 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : auxDef_8130 K s (aux_decl_442 h_step_9047 d) = fun i => d (i - ((K : ℤ) - s - h_step_9047)) :=
    aux_lem_12806 K s h_step_9047 d hd hs
  rw [h2]
  show _ = aux_sym_2427.wt (fun j k => aux_sym_2427.aux_decl_583 d j (k - ((K : ℤ) - s - h_step_9047))) η m 0 K
  rw [aux_eq_lem_676 (fun j k => aux_sym_2427.aux_decl_583 d j (k - ((K : ℤ) - s - h_step_9047))) η m
    (k₀' := 0 + ((K : ℤ) - s - h_step_9047)) (k₁' := (h_step_9047 : ℤ) + ((K : ℤ) - s - h_step_9047)) (fun j k hjk => ?_),
    aux_lem_17546]
  have aux_sym_6653 : d (k - ((K : ℤ) - s - h_step_9047)) ≠ 0 := by
    intro h0
    apply hjk
    simp [aux_sym_2427.aux_decl_583, h0]
  obtain ⟨h3, h4⟩ := hd _ aux_sym_6653
  constructor <;> constructor <;> omega

end AuxNs1028

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem ne_zero_of_alg_hom_lem (D : AuxNs6532 F) {h_step_9047 : ℕ}
    (h_step_982 : ∀ n t k, D.g n t k ≤ n) (h_step_205 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.aux_sym_2312 n) ⊕ Fin (D.aux_sym_7990 n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, algHomDef_45 L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, algHomDef_45 L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < h_step_9047 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : algHomDef_45 L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [algHomDef_45, h]
      rw [e]; exact ⟨h_step_982 n t, hg n t⟩
    · have e : algHomDef_45 L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [algHomDef_45, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨h_step_205 n t _, hg' n t _⟩

open Classical in
theorem of_alg_hom_lem_37 (D : AuxNs6532 F) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (h_step_9047 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.aux_sym_2312 (num k)) ⊕ Fin (D.aux_sym_7990 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    algHomDef_137 L D num aux_sym_5829 h_step_9047 ⟨k, a, r, ν⟩ τ' =
      aux_decl_442 h_step_9047 (algHomDef_45 L (D.g (num k)) (D.g' (num k)) (aux_sym_5829 k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = aux_sym_5829 k
    · simp [algHomDef_137, algHomDef_45, aux_decl_442, h]
    · simp [algHomDef_137, algHomDef_45, aux_decl_442, h]
  · rfl

theorem measurable_ne_zero_of_alg_hom_lem (D : AuxNs6532 F) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_step_9047 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_9047 : ℝ) * η ≤ β₀)
    (h_step_982 : ∀ n t k, D.g n t k ≤ n) (h_step_205 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (n : auxDef_5289 D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := ne_zero_of_alg_hom_lem L D h_step_982 h_step_205 hg hg' (num k) (aux_sym_5829 k) ν τ
  rw [of_alg_hom_lem_37]
  exact measurable_ne_zero_lem hη hβ hsupp hle (start k)

theorem of_alg_hom_lem_98 (D : AuxNs6532 F) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_step_9047 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_9047 : ℝ) * η ≤ β₀)
    (h_step_982 : ∀ n t k, D.g n t k ≤ n) (h_step_205 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (n : auxDef_5289 D num) :
    AuxNs5212 (fun τ u => aux_sym_7892 η (fun j => (algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := measurable_ne_zero_of_alg_hom_lem L D num aux_sym_5829 start hη hβ h_step_982 h_step_205 hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem sum_of_alg_hom_lem {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (aux_sym_7739 : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, AuxNs5212 (fun τ u => aux_sym_7892 η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, integralSumDef_3 T (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b) =
      ∑ n, integralSumDef_3 T (fun τ u => aux_sym_7892 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, integralSumDef_3 T (algHomFinsetSumDef_9 L η aux_sym_7739 start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => aux_sym_7739 n = b),
          integralSumDef_3 T (fun τ u => aux_sym_7892 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sum_eq_of_finset_lem_129 T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [algHomFinsetSumDef_9, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem alg_hom_card_le_lem (D : AuxNs6532 F) (e : ι → F) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {h_step_9047 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_9047 : ℝ) * η ≤ β₀)
    (h_step_205 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.aux_sym_7990 (num k))) :
    (0 ≤ T → 0 ≤ integralSumDef_3 T
        (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x))) ∧
      |integralSumDef_3 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |aux_sym_127 T (algHomFinsetSumDef_9 L η (auxDef_4218 D e num) (fun n => start n.1) (algHomDef_137 L D num aux_sym_5829 h_step_9047) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [eq_of_alg_hom_lem_70]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => measurable_ne_zero_lem hη hβ (hg' (num k) t (decide (τ = aux_sym_5829 k)))
    (h_step_205 (num k) t (decide (τ = aux_sym_5829 k))) (start k)
  have hf : AuxNs5212 (fun τ u => aux_sym_7892 η
      (fun j => (aux_decl_442 h_step_9047 (D.g' (num k) t (decide (τ = aux_sym_5829 k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := card_le_lem_259 (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem sum_le_of_alg_hom_lem (D : AuxNs6532 F) {h_step_9047 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (h_step_9047 : ℝ) * η ≤ β₀) (h_step_982 : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, AuxNs5212 (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start i u)) ∧
      (∀ u τ v, 0 ≤ auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start i u τ v) ∧
      ∑ u, integralSumDef_3 T (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start i u) *
          aux_sym_127 T (auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start i u) ≤
        (D.aux_sym_2312 (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := auxDef_5417 η (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ aux_sym_5829 num start i with h_step_47152
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have h_step_45595 : ∀ o : Option (Fin (D.aux_sym_2312 (num i))), (∀ j, |optionDef_108 (auxDef_1281 D h_step_9047 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ optionDef_108 (auxDef_1281 D h_step_9047 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → optionDef_108 (auxDef_1281 D h_step_9047 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [optionDef_108], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => aux_eq_zero_lem_2062 hη hβ (hg _ t) j hj⟩
      show |(aux_decl_442 h_step_9047 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_step_982 (num i) t ((h_step_9047 : ℤ) - 1 - j)
  have hX : ∀ u, AuxNs5212 (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [h_step_47152]; unfold auxDef_5417
      split_ifs
      · exact measurable_lem_16 _ _ _
      · exact measurable_const
    · rw [h_step_47152]; unfold auxDef_5417
      split_ifs
      · exact aux_le_lem_5552 (Nat.cast_nonneg _) (h_step_45595 _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [h_step_47152]; unfold auxDef_5417
    split_ifs
    · unfold aux_sym_7892
      split_ifs
      · exact (h_step_45595 _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have aux_sym_989 : 0 ≤ b := by positivity
  have hP : ∀ u, integralSumDef_3 T (X u) * aux_sym_127 T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := aux_le_lem_7006 (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [h_step_47152]; unfold auxDef_5417
          split_ifs
          · exact aux_le_lem_5552 (Nat.cast_nonneg _) (h_step_45595 _).1 _ _
          · simp)
        (aux_sym_5829 i) (fun τ hτ v => by rw [h_step_47152]; simp [auxDef_5417, Ne.symm hτ])
        (fun v aux_sym_6589 => by
          rw [h_step_47152] at aux_sym_6589; unfold auxDef_5417 at aux_sym_6589
          split_ifs at aux_sym_6589
          · exact aux_le_lem_8823 hη (h_step_45595 _).2.2 aux_sym_6589
          · exact absurd rfl aux_sym_6589)
      calc integralSumDef_3 T (X u) * aux_sym_127 T (X u) ≤ |integralSumDef_3 T (X u) * aux_sym_127 T (X u)| := le_abs_self _
        _ = |integralSumDef_3 T (X u)| * |aux_sym_127 T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [h_step_47152]
        simp [auxDef_5417, AuxNs6532.ρ, hu, optionDef_108, aux_sym_7892]
      simp [h0, integralSumDef_3, aux_sym_127]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.aux_sym_2312 (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, integralSumDef_3 T (X u) * aux_sym_127 T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) aux_sym_989

end Field

end aux_sym_10207.AuxNs404.MeasurableIntegralNs
