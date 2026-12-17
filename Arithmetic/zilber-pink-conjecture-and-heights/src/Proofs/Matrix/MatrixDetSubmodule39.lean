import Proofs.Matrix.MatrixDetFinrankEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix
set_option maxHeartbeats 1600000 in
theorem aux_lem_13723 : AuxNs5349 := by
  intro ι _
  classical
  set n := Fintype.card ι with hn
  set h_step_40922 : ℕ := n.factorial * (16 * n + 1) ^ n with h_step_41091
  set K₁ : ℕ := n * (n * (4 * h_step_40922)) + 1 with hK₁
  refine ⟨n + 1, fun C => ?_⟩
  have h_step_33965 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 fun s : Fin (n + 1) => K₁ * ((C + 5) * K₁) ^ (s : ℕ)) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) := by
    have e1 : K₁ = (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) := by simp only [hK₁, h_step_41091]
    have aux_sym_6691 : aux_sym_4729.aux_sym_10314.aux_sym_6738 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 C)) (aux_sym_4729.aux_sym_10314.aux_sym_10453 ((n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) * ((C + 5) * (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1)) ^ n)) (aux_sym_4729.aux_sym_10314.aux_sym_326 8) := inferInstance
    refine ⟨fun R hR z => ?_⟩
    have h1 : _ ≤ aux_sym_4729.aux_sym_10314.aux_sym_8743 (aux_sym_4729.aux_sym_10314.aux_sym_326 8) R := aux_sym_6691.le R hR
    refine le_trans ?_ h1
    show K₁ * ((C + 5) * K₁) ^ (z : ℕ) ≤ _
    rw [e1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.le_of_lt_succ z.2))
  refine ⟨fun s => K₁ * ((C + 5) * K₁) ^ (s : ℕ), fun τ l hτ => ?_⟩
  set θ : ℕ := (C + 5) * K₁ with hθ
  have hK1 : 1 ≤ K₁ := by omega
  have h_step_37396 : 1 ≤ θ := by rw [hθ]; nlinarith
  set aux_sym_8218 : (ι → ℤ) → (ι → ℚ) := fun m i => (m i : ℚ) with h_step_9736
  set aux_sym_10453 : ℕ → Set (ι → ℤ) := fun j =>
    {m | ∑ i, |m i| ≤ 4 ∧ |∑ i, (m i : ℝ) * l i| ≤ (θ : ℝ) ^ j * τ} with h_step_50624
  set W : ℕ → Submodule ℚ (ι → ℚ) := fun j => Submodule.span ℚ (aux_sym_8218 '' aux_sym_10453 j) with hW
  have hmono : Monotone W := by
    intro j j' hjj'
    apply Submodule.span_mono
    apply Set.image_mono
    intro m hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have : (θ : ℝ) ^ j ≤ (θ : ℝ) ^ j' := pow_le_pow_right₀ (by exact_mod_cast h_step_37396) hjj'
    nlinarith
  obtain ⟨s, hs, hWs⟩ := le_of_finrank_submodule_lem W hmono n (by simp [hn])
  have hfin : (aux_sym_10453 s).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : ι => Set.Icc (-4 : ℤ) 4)
      (fun _ => Set.finite_Icc _ _))
    intro m hm
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp ((Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hm.1)
  haveI : Finite (aux_sym_10453 s) := hfin.to_subtype
  obtain ⟨κ, aux_sym_1197, hak, h_step_26873, hli⟩ := exists_linearIndependent' ℚ (fun m : aux_sym_10453 s => aux_sym_8218 (m : ι → ℤ))
  haveI : Finite κ := Finite.of_injective aux_sym_1197 hak
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → ι → ℤ := fun k => ((aux_sym_1197 k : aux_sym_10453 s) : ι → ℤ) with h_step_12771
  have h_step_38490 : ∀ k, rr k ∈ aux_sym_10453 s := fun k => (aux_sym_1197 k).2
  have h_step_21558 : LinearIndependent ℚ (fun k => fun i => (rr k i : ℚ)) := hli
  have h_step_46564 : Fintype.card κ ≤ n := by simpa [hn] using h_step_21558.fintype_card_le_finrank
  have h_step_3643 : ∀ m : ι → ℤ, aux_sym_8218 m ∈ W s →
      (fun i => (m i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun k => fun i => (rr k i : ℚ))) := by
    intro m hm
    have e1 : W s = Submodule.span ℚ (Set.range (fun m : aux_sym_10453 s => aux_sym_8218 (m : ι → ℤ))) := by
      rw [hW]; simp only; rw [Set.image_eq_range]
    rw [e1, ← h_step_26873] at hm
    exact hm
  set A : Matrix κ ι ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have aux_sym_6653 : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← eq_of_matrix_lem_585 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply eq_zero_of_lin_indep_sum_lem_4 rr h_step_21558 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6653
  have aux_sym_1538 : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs aux_sym_6653
  set Pm : Matrix ι ι ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with h_step_1237
  have h_step_14678 : A * Pm = 0 := matrix_det_eq_zero_lem_3 A
  set f := Int.castRingHom ℝ with hf
  set φ : ι → ℝ := (d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l) with hφ
  have h_step_17891 : (A.map f) *ᵥ φ = 0 := by
    rw [hφ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_step_14678, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mulVec, smul_zero]
  have h_step_31209 : ∀ k, ∑ i, (rr k i : ℝ) * φ i = 0 := by
    intro k
    have := congrFun h_step_17891 k
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have h_step_13573 : ∀ m : ι → ℤ, aux_sym_8218 m ∈ W s → ∑ i, (m i : ℝ) * φ i = 0 :=
    fun m hm => sum_eq_zero_of_submodule_lem_3 rr m (h_step_3643 m hm) φ h_step_31209
  have hres := matrix_det_lem_32 A l hdR
  have h_step_50323 : ∀ i k, |(Aᵀ * H.adjugate) i k| ≤ (n : ℤ) * (4 * h_step_40922) := by
    have h_step_51502 : ∀ k i, |A k i| ≤ 4 := fun k i =>
      (Finset.single_le_sum (f := fun j => |rr k j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (h_step_38490 k).1
    have h_step_53716 : ∀ k k', |H k k'| ≤ (16 * n + 1 : ℤ) := by
      intro k k'
      have := card_le_of_matrix_lem_3 A Aᵀ 4 4 h_step_51502 (fun i k => h_step_51502 k i) k k'
      rw [hH]
      calc _ ≤ (Fintype.card ι : ℤ) * (4 * 4) := this
        _ ≤ (16 * n + 1 : ℤ) := by rw [hn]; nlinarith
    have hadj : ∀ k k', |H.adjugate k k'| ≤ (h_step_40922 : ℤ) := by
      intro k k'
      calc |H.adjugate k k'| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (16 * n + 1 : ℤ) ^ Fintype.card κ :=
            matrix_card_le_lem_3 H _ (by linarith) h_step_53716 k k'
        _ ≤ (n.factorial : ℤ) * (16 * n + 1 : ℤ) ^ n := by
            apply mul_le_mul
            · exact_mod_cast Nat.factorial_le h_step_46564
            · exact pow_le_pow_right₀ (by linarith) h_step_46564
            · positivity
            · positivity
        _ = (h_step_40922 : ℤ) := by rw [h_step_41091]; push_cast; ring
    intro i k
    have := card_le_of_matrix_lem_3 Aᵀ H.adjugate 4 (h_step_40922 : ℤ) (fun i k => h_step_51502 k i) hadj i k
    calc _ ≤ (Fintype.card κ : ℤ) * (4 * (h_step_40922 : ℤ)) := this
      _ ≤ (n : ℤ) * (4 * h_step_40922) := by gcongr <;> exact_mod_cast h_step_46564
  have h_step_7740 : ∀ k, |((A.map f) *ᵥ l) k| ≤ (θ : ℝ) ^ s * τ := by
    intro k
    have := (h_step_38490 k).2
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hlφ : ∀ i, |l i - φ i| ≤ (K₁ * θ ^ s : ℕ) * τ := by
    intro i
    have e := congrFun hres i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [show φ i = ((d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l)) i from rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hsum : |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i| ≤
        (n : ℝ) * ((n : ℝ) * (4 * h_step_40922)) * ((θ : ℝ) ^ s * τ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc |∑ k, f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k|
          ≤ ∑ k, |f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, ((n : ℝ) * (4 * h_step_40922)) * ((θ : ℝ) ^ s * τ) := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            apply mul_le_mul _ (h_step_7740 k) (abs_nonneg _) (by positivity)
            rw [hf, eq_intCast, ← Int.cast_abs]
            exact_mod_cast h_step_50323 i k
        _ = (Fintype.card κ : ℝ) * (((n : ℝ) * (4 * h_step_40922)) * ((θ : ℝ) ^ s * τ)) := by simp
        _ ≤ (n : ℝ) * (((n : ℝ) * (4 * h_step_40922)) * ((θ : ℝ) ^ s * τ)) := by
            gcongr <;> exact_mod_cast h_step_46564
        _ = _ := by ring
    rw [abs_mul, abs_inv]
    calc |(d : ℝ)|⁻¹ * |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i|
        ≤ 1 * ((n : ℝ) * ((n : ℝ) * (4 * h_step_40922)) * ((θ : ℝ) ^ s * τ)) := by
          apply mul_le_mul _ hsum (abs_nonneg _) zero_le_one
          exact inv_le_one_of_one_le₀ aux_sym_1538
      _ ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ := by
          rw [one_mul]
          have hK : ((n : ℝ) * ((n : ℝ) * (4 * h_step_40922))) ≤ (K₁ : ℝ) := by
            rw [hK₁]; push_cast; linarith
          push_cast
          have : 0 ≤ (θ : ℝ) ^ s * τ := by positivity
          nlinarith
  set aux_sym_4847 : ℕ := K₁ * θ ^ s with aux_sym_2136
  have aux_sym_1038 : 0 < aux_sym_4847 := by rw [aux_sym_2136]; positivity
  set δ : ℝ := ((C : ℝ) + 1) * (aux_sym_4847 : ℝ) * τ with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  have h_step_34892 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 → aux_sym_8218 m ∉ W s → δ < |∑ i, (m i : ℝ) * φ i| := by
    intro m h_step_12318 h_step_11741
    have hnot : m ∉ aux_sym_10453 (s + 1) := by
      intro hm
      exact h_step_11741 (hWs (Submodule.subset_span ⟨m, hm, rfl⟩))
    have hl : (θ : ℝ) ^ (s + 1) * τ < |∑ i, (m i : ℝ) * l i| := by
      by_contra hc
      push_neg at hc
      exact hnot ⟨h_step_12318, hc⟩
    have h_step_36907 : ∑ i, |(m i : ℝ)| ≤ 4 := by
      have e : ∑ i, |(m i : ℝ)| = ((∑ i, |m i| : ℤ) : ℝ) := by push_cast; rfl
      rw [e]; exact_mod_cast h_step_12318
    have hdiff : |∑ i, (m i : ℝ) * l i - ∑ i, (m i : ℝ) * φ i| ≤ 4 * ((aux_sym_4847 : ℝ) * τ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, ((m i : ℝ) * l i - (m i : ℝ) * φ i)|
          ≤ ∑ i, |((m i : ℝ) * l i - (m i : ℝ) * φ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(m i : ℝ)| * |l i - φ i| := by
            apply Finset.sum_congr rfl; intro i _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |(m i : ℝ)| * ((aux_sym_4847 : ℝ) * τ) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hlφ i) (abs_nonneg _)
        _ = (∑ i, |(m i : ℝ)|) * ((aux_sym_4847 : ℝ) * τ) := by rw [Finset.sum_mul]
        _ ≤ 4 * ((aux_sym_4847 : ℝ) * τ) := by
            apply mul_le_mul_of_nonneg_right h_step_36907 (by positivity)
    have hθs : (θ : ℝ) ^ (s + 1) * τ = ((C : ℝ) + 5) * ((aux_sym_4847 : ℝ) * τ) := by
      rw [aux_sym_2136, hθ]; push_cast; ring
    have := abs_sub_abs_le_abs_sub (∑ i, (m i : ℝ) * l i) (∑ i, (m i : ℝ) * φ i)
    rw [hδ]
    nlinarith
  set E₀ : ℝ := ∑ i, ∑ j, |((Pm i j : ℤ) : ℝ)| with h_step_35869
  have h_step_8988 : 0 ≤ E₀ := by positivity
  set lam : ℝ := (4 * E₀ + 1) / δ with aux_sym_6910
  have h_step_41741 : 0 < lam := by positivity
  have h_step_37336 : lam * δ = 4 * E₀ + 1 := by rw [aux_sym_6910]; field_simp
  set q : ι → ℤ := fun j => ⌊lam * φ j⌋ with hq
  set a : ι → ℤ := d • (Pm *ᵥ q) with ha
  have hAa : ∀ k, ∑ i, (rr k i : ℝ) * (a i : ℝ) = 0 := by
    intro k
    have h1 : A *ᵥ (Pm *ᵥ q) = 0 := by rw [Matrix.mulVec_mulVec, h_step_14678, Matrix.zero_mulVec]
    have h2 := congrFun h1 k
    have h3 : (∑ i, rr k i * (Pm *ᵥ q) i) = (A *ᵥ (Pm *ᵥ q)) k := by
      simp [Matrix.mulVec, dotProduct, hA]
    have : (∑ i, rr k i * a i : ℤ) = 0 := by
      simp only [ha, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, rr k i * (d * (Pm *ᵥ q) i)) = d * ∑ i, rr k i * (Pm *ᵥ q) i by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
      rw [h3, h2, Pi.zero_apply, mul_zero]
    exact_mod_cast this
  have h_step_42474 : ∀ m : ι → ℤ, aux_sym_8218 m ∈ W s → ∑ i, m i * a i = 0 := by
    intro m hm
    have := sum_eq_zero_of_submodule_lem_3 rr m (h_step_3643 m hm) (fun i => (a i : ℝ)) hAa
    exact_mod_cast this
  have h_step_34380 : (Pm.map f) *ᵥ φ = (d : ℝ) • φ := matrix_det_eq_lem_78 A φ h_step_17891
  set aux_sym_816 : ι → ℝ := fun j => (q j : ℝ) - lam * φ j with hrq
  have h_step_15958 : ∀ j, |aux_sym_816 j| ≤ 1 := by
    intro j
    have h1 := Int.floor_le (lam * φ j)
    have h2 := Int.lt_floor_add_one (lam * φ j)
    rw [hrq]
    simp only [hq]
    rw [abs_le]; constructor <;> linarith
  have hav : (fun i => (a i : ℝ)) = (d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ aux_sym_816) := by
    have hqv : (fun j => (q j : ℝ)) = lam • φ + aux_sym_816 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrq]; ring
    have e1 : (fun i => (a i : ℝ)) = (d : ℝ) • ((Pm.map f) *ᵥ (fun j => (q j : ℝ))) := by
      ext i
      simp [ha, Matrix.mulVec, dotProduct, hf]
    rw [e1, hqv, Matrix.mulVec_add, Matrix.mulVec_smul, h_step_34380]
  have h_step_56076 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
      (δ < ∑ i, (m i : ℝ) * φ i → 0 < ∑ i, m i * a i) ∧
      (∑ i, (m i : ℝ) * φ i < -δ → ∑ i, m i * a i < 0) := by
    intro m h_step_12318
    set P := ∑ i, (m i : ℝ) * φ i with hP
    set err := ∑ i, (m i : ℝ) * ((Pm.map f) *ᵥ aux_sym_816) i with h_step_1806
    have hS : ((∑ i, m i * a i : ℤ) : ℝ) = lam * (d : ℝ) ^ 2 * P + (d : ℝ) * err := by
      push_cast
      have : ∀ i, (a i : ℝ) = ((d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ aux_sym_816)) i :=
        fun i => congrFun hav i
      simp only [this, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hP, h_step_1806]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hmi : ∀ i, |(m i : ℝ)| ≤ 4 := by
      intro i
      have := (Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h_step_12318
      rw [← Int.cast_abs]; exact_mod_cast this
    have h_step_40660 : |err| ≤ 4 * E₀ := by
      rw [h_step_1806, h_step_35869, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      apply mul_le_mul (hmi i) _ (abs_nonneg _) (by norm_num)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, hf, eq_intCast]
      calc |((Pm i j : ℤ) : ℝ)| * |aux_sym_816 j| ≤ |((Pm i j : ℤ) : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (h_step_15958 j) (abs_nonneg _)
        _ = |((Pm i j : ℤ) : ℝ)| := mul_one _
    have aux_sym_5488 : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [aux_sym_1538]
    have h_step_26848 : |(d : ℝ) * err| ≤ |(d : ℝ)| * (4 * E₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_step_40660 (abs_nonneg _)
    have h_step_42921 : 0 ≤ lam * (d : ℝ) ^ 2 := by positivity
    constructor
    · intro h_step_47915
      have h1 : lam * (d : ℝ) ^ 2 * δ ≤ lam * (d : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left h_step_47915.le h_step_42921
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← h_step_37336]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right aux_sym_5488 (by positivity)
      have h4 := neg_abs_le ((d : ℝ) * err)
      have : (0 : ℝ) < ((∑ i, m i * a i : ℤ) : ℝ) := by rw [hS]; nlinarith
      exact_mod_cast this
    · intro h_step_47915
      have h1 : lam * (d : ℝ) ^ 2 * P ≤ lam * (d : ℝ) ^ 2 * (-δ) := mul_le_mul_of_nonneg_left h_step_47915.le h_step_42921
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← h_step_37336]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right aux_sym_5488 (by positivity)
      have h4 := le_abs_self ((d : ℝ) * err)
      have : ((∑ i, m i * a i : ℤ) : ℝ) < 0 := by rw [hS]; nlinarith
      exact_mod_cast this
  refine ⟨⟨s, hs⟩, a, φ, ?_, ?_, ?_⟩
  · show 0 < K₁ * θ ^ s
    exact aux_sym_1038
  · intro i
    show |l i - φ i| ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ
    exact hlφ i
  · intro m h_step_12318
    by_cases h_step_11741 : aux_sym_8218 m ∈ W s
    · exact ⟨fun _ => h_step_13573 m h_step_11741, fun h => absurd (h_step_42474 m h_step_11741) (ne_of_gt h)⟩
    · have hb := h_step_34892 m h_step_12318 h_step_11741
      obtain ⟨hpos, hneg⟩ := h_step_56076 m h_step_12318
      have hCe : (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ δ := by
        rw [hδ]
        have : 0 ≤ (aux_sym_4847 : ℝ) * τ := by positivity
        nlinarith
      refine ⟨fun h0 => ?_, fun hp => ?_⟩
      · exfalso
        rcases lt_abs.mp hb with h | h
        · have := hpos h; omega
        · have := hneg (by linarith); omega
      · rcases lt_abs.mp hb with h | h
        · show (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ ∑ i, (m i : ℝ) * φ i
          linarith
        · exfalso; have := hneg (by linarith); omega
end aux_sym_6671.aux_sym_10278
