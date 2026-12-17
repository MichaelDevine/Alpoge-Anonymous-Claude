import Proofs.NumberField.NumberFieldPlaceMvpoly19

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs5218

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_4573 (F : Type) [Field F] [NumberField F] : 1 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

theorem aux_le_lem_3950 (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ auxDef_4765 d q r := by
  unfold auxDef_4765
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem log_le_lem_205 (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < auxDef_4765 d q r * (L + B) ∧
      L ≤ auxDef_4765 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ auxDef_4765 d q r := by exact_mod_cast aux_le_lem_3950 d q r
  have aux_sym_10160 : (3 * d + 2 * q + 2 : ℝ) * L ≤ auxDef_4765 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h_step_30259 : (auxDef_4765 d q r : ℝ) * L ≤ auxDef_4765 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem place_log_eq_lem_2 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_4393 x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold aux_sym_4393
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem norm_le_lem_182 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) := by
  unfold aux_sym_4393 aux_sym_5167.aux_sym_17
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem aux_eq_lem_16228 (x : 𝓞 F) (k : ℕ) : aux_sym_4393 (x ^ k) = k * aux_sym_4393 x := by
  unfold aux_sym_4393
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : AuxNs5792 F r}

theorem aux_ne_zero_lem_219 (hR : R.aux_sym_8606 q G a b B) : R.aux_sym_5421 ≠ 0 := by
  have aux_sym_8200 : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.fld_798.2.1) hR.aux_sym_6685 hs
  intro h0
  unfold AuxNs5792.aux_sym_5421 at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have aux_sym_11019 : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact aux_sym_8200 (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [aux_sym_11019, zero_pow (by omega)]))

theorem finrank_log_le_lem_2 (hR : R.aux_sym_8606 q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (aux_sym_4157.ht ((a : F) / b) - finrank ℚ F * aux_sym_7133 F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      aux_sym_4393 R.num := by
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.place_finrank_fld w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, h_step_5457] at hs
  rw [place_log_eq_lem_2 _ hnum]
  exact hs

end AuxNs5218

open AuxNs5218 in
theorem aux_lem_32347 : AuxNs5218 := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, h_step_15150⟩ := log_le_lem_205 (finrank ℚ F) q r (aux_sym_7133 F) B (aux_le_lem_4573 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.place_finrank_fld w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have h_step_9445 := aux_ne_zero_lem_219 hR
  have hX := finrank_log_le_lem_2 hR hnum
  have aux_sym_8200 : aux_sym_4393 (R.num ^ K' * R.aux_sym_5421) = K' * aux_sym_4393 R.num + aux_sym_4393 R.aux_sym_5421 := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) h_step_9445, aux_eq_lem_16228]
  have aux_sym_2101 := norm_le_lem_182 (R.num ^ K' * R.aux_sym_5421)
  have hg := hR.ideal_fld_3
  have h_step_3470 := hR.radical
  have hgcd := hR.finrank_ideal_fld
  set o : ℝ := (auxDef_4765 (finrank ℚ F) q r : ℝ) * (aux_sym_7133 F + B)
  set h := aux_sym_4157.ht ((a : F) / b)
  have h_step_51372 : (finrank ℚ F : ℝ) * (h - o) ≤ aux_sym_4393 R.num := by nlinarith
  have h_step_723 : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * aux_sym_4393 R.num :=
    mul_le_mul_of_nonneg_left h_step_51372 (Nat.cast_nonneg _)
  have h_step_12727 : (finrank ℚ F : ℝ) * aux_sym_7133 F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left h_step_15150 hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (aux_sym_4393 (R.aux_sym_42 G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * aux_sym_4393 (R.aux_sym_42 G) := by
    field_simp
  nlinarith

end aux_sym_5167.AuxNs477
