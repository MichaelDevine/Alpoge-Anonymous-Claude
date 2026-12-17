import Proofs.NumberField.NumberFieldPlaceMatrixDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

namespace AuxNs3629

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]

theorem aux_lem_20476 (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K) {n : ℤ} (c : aux_sym_7787) {a : K} (h : Q.aux_decl_218 n a) :
    Q.aux_decl_218 n (algebraMap aux_sym_7787 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap aux_sym_7787 K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [hC.aux_sym_7194 aux_sym_7787 K Q _ _ hc' ha, hC.fld_124 aux_sym_7787 K Q c hc, zero_add]
  exact h

theorem aux_sym_3675 (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K) {n : ℤ} {a b : K} (ha : Q.aux_decl_218 n a)
    (hb : Q.aux_decl_218 n b) : Q.aux_decl_218 n (a - b) := by
  have hb' : Q.aux_decl_218 n (-b) := by simpa using aux_lem_20476 hC Q (-1) hb
  rw [sub_eq_add_neg]
  exact hC.aux_sym_3120 aux_sym_7787 K Q n a (-b) ha hb'

theorem sum_mem_of_finset_lem_38 (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K) {n : ℤ} {ι : Type} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, Q.aux_decl_218 n (g i)) : Q.aux_decl_218 n (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hC.aux_sym_3120 aux_sym_7787 K Q n _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_lem_611 (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K) {a : K} {c : aux_sym_7787}
    (h : Q.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c)) : Q.val a = c := by
  have hex : ∃ c : aux_sym_7787, Q.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c) := ⟨c, h⟩
  have hspec := Classical.choose_spec hex
  have aux_sym_6589 : Q.val a = Classical.choose hex := by
    unfold aux_sym_9762.val
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [aux_sym_6589]
  by_contra aux_sym_8036
  have hcd : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm aux_sym_8036)
  have h2 : Q.aux_decl_218 1 (algebraMap aux_sym_7787 K (c - Classical.choose hex)) := by
    have h3 := aux_sym_3675 hC Q hspec h
    rwa [show a - algebraMap aux_sym_7787 K (Classical.choose hex) - (a - algebraMap aux_sym_7787 K c) =
      algebraMap aux_sym_7787 K (c - Classical.choose hex) by rw [map_sub]; ring] at h3
  rcases h2 with h2 | h2
  · exact hcd ((map_eq_zero _).mp h2)
  · rw [hC.fld_124 aux_sym_7787 K Q _ hcd] at h2
    norm_num at h2

theorem sum_lem_4 (hC : AuxNs2638) (Q : aux_sym_9762 aux_sym_7787 K) {r : ℕ} (f : Fin r → K) (a : Fin r → aux_sym_7787)
    (hf : ∀ k, Q.aux_decl_218 0 (f k)) : Q.val (∑ k, a k • f k) = ∑ k, a k * Q.val (f k) := by
  apply aux_lem_611 hC
  have e : ∑ k, a k • f k - algebraMap aux_sym_7787 K (∑ k, a k * Q.val (f k)) =
      ∑ k, algebraMap aux_sym_7787 K (a k) * (f k - algebraMap aux_sym_7787 K (Q.val (f k))) := by
    simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact sum_mem_of_finset_lem_38 hC Q _ _ fun k _ => aux_lem_20476 hC Q _ (hC.aux_sym_7926 aux_sym_7787 K Q _ (hf k))

theorem sum_le_of_finset_lem_80 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) {ι : Type} (s : Finset ι)
    (g : ι → aux_sym_7787) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux_sym_6589 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end AuxNs3629

theorem AuxNs3629 : auxDef_10578 := by
  intro hC h_step_36498 K _ _ _ X s b hb v m r f γ A hm hA hf hbound Q hQ
  have h_step_22640 : ∀ j, 0 ≤ ⨅ l, v ((Q j).val X.x - b l) :=
    fun j => Real.iInf_nonneg fun l => v.nonneg _
  have h_step_6880 : ∀ j l, (⨅ l, v ((Q j).val X.x - b l)) ≤ v ((Q j).val X.x - b l) :=
    fun j l => ciInf_le (Set.finite_range _).bddBelow l
  have hfac : (0 : ℝ) ≤ r.factorial * A ^ r := by positivity
  by_cases hpos : ∀ j, 0 < ⨅ l, v ((Q j).val X.x - b l)
  swap
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm hj (h_step_22640 j)
    have hz : det_aux v X b m f Q = 0 := by
      unfold det_aux
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0]; exact zero_pow hm.ne'), mul_zero]
    rw [hz, mul_zero]
    exact ⟨hfac, fun _ => by positivity⟩
  have aux_sym_1561 : ∀ j k, (Q j).aux_decl_218 0 (f k) := by
    intro j k
    have hnot : (Q j).val X.x ∉ Set.range b := by
      rintro ⟨l, hl⟩
      have h1 := (hpos j).trans_le (h_step_6880 j l)
      rw [hl, sub_self, map_zero] at h1
      exact lt_irrefl _ h1
    exact (h_step_36498 K X s b hb m (f k) (hf k) (Q j) (hQ j) hnot).1
  set ρ : Fin r → ℝ := fun j => ⨅ l, v ((Q j).val X.x - b l) with hρ
  set N : Matrix (Fin r) (Fin r) aux_sym_7787 := Matrix.of fun i j => (Q j).val (∑ k, γ i k • f k) with hN
  have hmul : γ * Matrix.of (fun i j => (Q j).val (f i)) = N := by
    ext i j
    rw [Matrix.mul_apply, hN, Matrix.of_apply, AuxNs3629.sum_lem_4 hC (Q j) f (γ i) (fun k => aux_sym_1561 j k)]
    simp
  have hP : 0 < ∏ j, ρ j ^ m := Finset.prod_pos fun j _ => pow_pos (hpos j) m
  have heq : v γ.det * det_aux v X b m f Q = v N.det * ∏ j, ρ j ^ m := by
    unfold det_aux
    rw [← mul_assoc, ← map_mul, ← Matrix.det_mul, hmul]
  have h_step_12338 : ∀ σ : Equiv.Perm (Fin r),
      v (((Equiv.Perm.sign σ : ℤ) : aux_sym_7787) * ∏ i, N (σ i) i) * ∏ j, ρ j ^ m ≤ A ^ r := by
    intro σ
    have hs : v (((Equiv.Perm.sign σ : ℤ) : aux_sym_7787) * ∏ i, N (σ i) i) = v (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, map_prod, ← Finset.prod_mul_distrib]
    calc ∏ i, v (N (σ i) i) * ρ i ^ m ≤ ∏ _i : Fin r, A :=
          Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg (h_step_22640 i) m))
            fun i _ => hbound (σ i) (Q i) (hQ i) (ρ i) (hpos i) (h_step_6880 i)
      _ = A ^ r := by simp
  rw [heq, Matrix.det_apply']
  refine ⟨?_, fun aux_sym_6589 => ?_⟩
  · calc v (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : aux_sym_7787) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m
        ≤ (∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : aux_sym_7787) * ∏ i, N (σ i) i)) *
          ∏ j, ρ j ^ m := mul_le_mul_of_nonneg_right (v.sum_le _ _) hP.le
      _ = ∑ σ : Equiv.Perm (Fin r), v (((Equiv.Perm.sign σ : ℤ) : aux_sym_7787) * ∏ i, N (σ i) i) *
          ∏ j, ρ j ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), A ^ r := Finset.sum_le_sum fun σ _ => h_step_12338 σ
      _ = r.factorial * A ^ r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [← le_div_iff₀ hP]
    exact AuxNs3629.sum_le_of_finset_lem_80 v aux_sym_6589 _ _ _ (div_nonneg (by positivity) hP.le)
      fun σ _ => (le_div_iff₀ hP).mpr (h_step_12338 σ)

end aux_sym_5167.AuxNs6225.AuxNs9
