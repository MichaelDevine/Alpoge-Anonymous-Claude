import Proofs.NumberField.NumberFieldMvpolyMatrix125
import Proofs.Galois.GaloisNumberFieldMatrix2
import Proofs.Finset.FinsetSum3

set_option autoImplicit false

noncomputable section
namespace AuxNs1741
open NumberField Module

def aux_decl_302 (G : ℕ → ℕ) : AuxNs6749.One.aux_sym_1204 := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem log_le_of_number_field_lem (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

theorem aux_lem_24401 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * auxDef_26 B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (log_le_of_number_field_lem F)
  have h3 : finrank ℚ F * numberFieldFinrankLogDef_102 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [auxDef_26, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [log_le_of_number_field_lem F]

theorem aux_lem_27919 {G : ℕ → ℕ} (h : AuxNs3439.AuxNs2475 G) : AuxNs6749.One.numberFieldMvpolyMatrixDef_44 G (aux_decl_302 G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 => (h n σ ν B β ρ h1 h2 F x v ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (aux_lem_24401 _ F))

end

open aux_sym_9078 aux_sym_9078.N aux_sym_2832 aux_sym_2832.aux_sym_7288

def aux_sym_5464 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  aux_decl_72 G g * (AuxNs2315.auxDef_629 (AuxNs4304.auxDef_3319 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (aux_decl_72 G g), G n * (3 * (G n).factorial)

open AuxNs4304 in
theorem aux_lem_7888 {G : ℕ → ℕ} (h : AuxNs6749.One.numberFieldMvpolyMatrixDef_44 G (aux_decl_302 G)) {g M : ℕ} (M0 : M ≠ 0) (hM : auxDef_6235 G g ∣ M)
    (k : AuxStruct297) [NumberField k] (z : AuxNs4635 g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ aux_sym_5464 G g M * (finrankLogDef_3 k + finrank ℚ k) := by
  have aux_sym_3759 : aux_sym_5756 g ≠ 0 := by unfold aux_sym_5756; positivity
  have aux_sym_7669 : 4 ∣ aux_sym_5756 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have aux_sym_7933 := log_le_of_number_field_lem k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := aux_sym_1081 h aux_lem_20555 aux_lem_23505 aux_lem_4284
    (aux_lem_12973 aux_lem_20555 aux_lem_23505 aux_lem_4284) (even_iff_two_dvd.2 (dvd_trans (by norm_num) aux_sym_7669))
    ((matrix_complex_lem_24 g).aux_lem_25421 aux_lem_27458 aux_lem_17252 aux_sym_3759) M0 hM
    ((matrix_complex_lem_24 g).aux_lem_32612 aux_lem_27458 aux_lem_17252 aux_lem_12432 aux_lem_14184 aux_lem_2177 (by positivity) M0 aux_sym_7669
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold aux_decl_302; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, finrankLogDef_3, div_mul_cancel₀ _ (by linarith), aux_sym_5464, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← aux_decl_72]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def AuxNs5477 (g M C : ℕ) : Prop := ∀ τ ∈ aux_sym_5808 g, ∀ (k : AuxStruct297) [NumberField k] (y : aux_sym_6119 g M × aux_sym_6119 g M → k),
  aux_sym_7288.aux_sym_9820 M ∈ k → (∀ c, (y c : ℂ) = aux_sym_9136 M τ c.1 / aux_sym_9136 M τ c.2) → ht y ≤ C * (finrankLogDef_3 k + finrank ℚ k)

open aux_sym_9078.aux_sym_956 aux_sym_5167.aux_sym_6953 Complex in
theorem card_of_number_field_finrank_lem (h0 : auxDef_6) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : AuxStruct297) [NumberField k] (z : AuxNs4304.AuxNs4635 g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (finrankLogDef_3 k + finrank ℚ k)) : AuxNs5477 g M (Fintype.card (aux_sym_6119 g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have aux_sym_7933 : 0 ≤ finrankLogDef_3 k := div_nonneg (log_le_of_number_field_lem k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : aux_sym_9136 M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : aux_sym_9136 M τ c₀ ≠ 0 := hc₀
  let y : aux_sym_6119 g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => aux_eq_lem_4515 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← eq_of_complex_lem_256]
    refine Eq.trans ?_ (aux_lem_5761 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, AuxNs2092.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, aux_sym_9136 M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
      have h1 : algebraMap k ℂ (y i) = aux_sym_9136 M τ i / aux_sym_9136 M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := aux_ne_zero_lem_866 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : aux_sym_10374 g M => y (aux_sym_78.symm c) / ζ ^ n (aux_sym_78.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (aux_sym_78 (g := g) (M := M)).symm y]
    refine AuxNs4304.eq_of_number_field_lem_40 fun v c => ?_
    have aux_sym_6589 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, aux_sym_6589, one_pow, div_one]
    rfl
  have e : complexDef_631 (aux_sym_9136 M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem AuxNs5477.mono {g M C C' : ℕ} (h : AuxNs5477 g M C) (l : C ≤ C') : AuxNs5477 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (log_le_of_number_field_lem k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open aux_sym_3620 aux_sym_3620.G in
theorem card_le_lem_203 {c R g M : ℕ} {G : ℕ → ℕ} (h : aux_sym_6157 c G) (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (aux_sym_6119 g M) ^ 2 * aux_sym_5464 G g M ≤ E 7 R := by
  have h0 := aux_le_lem_6393 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (aux_decl_72 G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (aux_sym_302 (k := 4) hR (Le.aux_sym_39
    (Le.aux_decl_256 (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373))
  have h2 : aux_decl_72 G g * (AuxNs2315.auxDef_629 (AuxNs4304.auxDef_3319 g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (aux_lem_27392 h hR hg hM hc).1
  have h3 := aux_sym_8093 6 hg
  have h4 := aux_sym_8093 6 hM
  refine aux_sym_302 (k := 6) hR ?_
  rw [aux_sym_5464, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.aux_lem_357 | apply Le.max | apply Le.aux_sym_60 | apply aux_lem_9932) | exact Le.aux_sym_373

open aux_sym_3620 aux_sym_3620.G in
theorem aux_lem_8532 (h0 : auxDef_6) {R g M : ℕ} (hR : aux_sym_6058 R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : auxDef_6235 AuxNs4386.size g ∣ M) :
    AuxNs5477 g M (E 7 R) :=
  (card_of_number_field_finrank_lem h0 hM (aux_lem_7888 (aux_lem_27919 AuxNs4386.aux_lem_20125) hM.ne' hd)).mono (card_le_lem_203 aux_lem_17254 hR hg hR' (aux_le_lem_107 hR))

end AuxNs1741
