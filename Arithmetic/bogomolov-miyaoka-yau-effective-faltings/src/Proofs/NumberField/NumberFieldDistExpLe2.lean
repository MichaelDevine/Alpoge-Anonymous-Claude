import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs3586

theorem dist_nnreal_le_lem_20 {A : AuxStruct6} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • x)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.aux_sym_68 q).aux_sym_1852 x y) (Nat.cast_nonneg m)

theorem dist_nnreal_eq_lem_5 {A : AuxStruct6} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_nnreal_le_lem_15 {A : AuxStruct6} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_nnreal_eq_lem_5 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul aux_sym_6640 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem aux_lem_13978 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.aux_sym_5656 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.aux_le_lem_971 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.aux_sym_5339.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) hK.aux_sym_5339.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have aux_sym_10106 := hK.aux_sym_5339.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end AuxNs3586

open AuxNs3586 in
theorem aux_lem_9498 : auxDef_12264 := by
  intro aux_sym_4862 aux_sym_8249 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745 aux_sym_2161 A n K hK σ _ _ _ Z z α γ a y hc
    h_step_37400 hcard aux_sym_8036 h_step_45076 aux_sym_3898 h_step_10209 hrp aux_sym_5033
  have hM := aux_sym_4862 K.S
  have aux_sym_10077 := (aux_sym_9893 K).1 σ
  have aux_sym_903 := (aux_sym_7655 K hK).2 Z z hc hcard
  have hL := aux_sym_9045 K hK Z (K.aux_sym_6674 σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, h_step_36173, -, -⟩ := aux_sym_8249 (F := A.F) 0 0
  have aux_sym_6640 : 1 ≤ K.k := le_trans (hK.aux_le_lem_971 122) hK.nodes.1
  have aux_sym_969 : 2 ≤ K.k := by
    have := hK.aux_le_lem_7539 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have h_step_53081 : (0 : ℝ) < K.k := by exact_mod_cast aux_sym_6640
  have he1 : 1 ≤ K.aux_sym_5656 60 := hK.aux_le_lem_8983 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.aux_sym_10912.1.le (hK.aux_le_lem_73 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have aux_sym_10797 : K.S.AuxStruct302 Z ((10 : ℕ) * K.π) := aux_sym_903.1 h_step_37400 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_step_24864 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_step_45128 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have h_step_41110 : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have h_step_21714 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.aux_sym_10236 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast h_step_41110 v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp K.aux_sym_10236 * Real.exp (z γ + K.aux_sym_10236) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.aux_sym_10236) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 aux_sym_3898
  choose g hg using fun v => aux_sym_903.2.1 α γ (N v) aux_sym_8036 (h_step_37400 γ) (h_step_21714 v)
  obtain ⟨C, h_step_4946, h_step_23817⟩ := aux_sym_2161 K hK Z (K.aux_sym_6674 σ) (K.aux_sym_6674 σ) α γ a y N g
    (fun v => finsetDef_372 (auxDef_2226 α γ (N v))) hloc aux_sym_8036 aux_sym_5033 h_step_45128 h_step_41110 h_step_10209 hrp aux_sym_10077.frame
    fun v => ⟨le_trans (hg v) hπ, aux_sym_10077.add α γ (N v) aux_sym_8036 h_step_45076⟩
  obtain ⟨G, h_step_26399, h_step_39015⟩ := K.S.aux_sym_8186.aux_sym_5632.step C aux_sym_969 h_step_24864
  rw [h_step_4946] at h_step_26399
  have h_step_8417 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.aux_sym_5339.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 45)) hK.aux_sym_5339.1)
    exact_mod_cast this
  have h_step_49640 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have h_step_50292 := hM.of_prime h_step_26399 h_step_49640
  have hX :
      2 * (K.k * A.D y + aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have h_step_19176 := hK.aux_lt_lem_780
    have h1 : K.k * A.D y + aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left h_step_10209.2.2 h_step_53081.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have h_step_34656 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have h_step_41701 : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.aux_le_lem_2126 (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.aux_sym_5341.2.2
      have hη := hK.aux_le_lem_2487
      have hμ := hK.aux_le_lem_9047
      have h_step_42903 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at h_step_41701
      nlinarith [mul_le_mul_of_nonneg_right h_step_34656 h_step_19176.le]
    rw [div_le_iff₀ h_step_49640, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h_step_12079 : (1 : ℝ) ≤ K.k := by exact_mod_cast aux_sym_6640
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.aux_le_lem_9047 h_step_12079
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono h_step_50292 hX fun P _ hP m hm h_step_24254 => ?_
  have aux_sym_1386 : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have aux_sym_5417 : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg aux_sym_1386.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h_step_24655 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := aux_sym_903.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) aux_sym_8036 (h_step_37400 γ) h_step_24655
  refine ⟨g', hg', ?_⟩
  have hy : K.aux_sym_8586 Z (K.aux_sym_6674 σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.aux_sym_5656 60) 100 1 :=
    hL.aux_sym_5339 a y (K.aux_sym_5656 60) 100 h_step_10209 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.AuxStruct4) ≠ (N v : A.AuxStruct4) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [h_step_24864 v]
  have h_step_2540 : aux_sym_2211 (0 : A.AuxStruct4) ≤ 3 * K.J := by
    have := h_step_36173 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.aux_lt_lem_956]
  have h0 := h_step_23817 0 h_step_2540 (by simpa using hsN 0 le_rfl)
  have h_step_31340 :
      auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.AuxStruct4)) (K.aux_sym_6674 σ) = K.aux_sym_6674 σ := by
    funext β l
    simp [auxDef_653]
  rw [h_step_31340] at h0
  have d0 := aux_sym_4745 K hK Z _ _ _ _ _ _ _ 100 99 1 2 aux_sym_10797 hy h0 (by norm_num) (by norm_num) hcc
  have aux_sym_2105 : dist y ((K.k : ℝ≥0)⁻¹ • C.aux_sym_347 0) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have h_step_19705 : aux_sym_2211 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4) ≤ 3 * K.J := by
    have := h_step_36173 _ _ aux_sym_5417 hu.le
    linarith [hK.aux_lt_lem_956]
  have hU := h_step_23817 _ h_step_19705 (hsN _ (by positivity))
  have hgy := hL.carry Z (finsetDef_372 (auxDef_2226 α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (aux_sym_10077.add α γ _ aux_sym_8036 h_step_45076) hy
  have d1 := aux_sym_4745 K hK Z _ _ _ _ _ _ _ 99 99 1 2 aux_sym_10797 hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toAuxStruct53.eq_of_nnreal_lem_290 g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.aux_sym_347 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4)) ≤ 4 * K.aux_sym_5656 60 := by
    refine dist_nnreal_le_lem_15 aux_sym_6640 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have h_step_13830 : g' • (A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • y) = (A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.aux_eq_lem_8588 P.1 g' ((m : ℝ≥0) • y) 0 AuxNs423.o).1]
    exact congrArg _ (A.toAuxStruct53.eq_of_nnreal_lem_290 g' _ y)
  have aux_sym_5024 := (h_step_39015 P.1 m).trans (aux_lem_13978 hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.AuxStruct4) = ((P.1 : ℕ) : A.AuxStruct4) ^ m := by push_cast; rfl
  have e1 := (dist_nnreal_le_lem_20 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have aux_sym_7858 := (dist_nnreal_le_lem_20 P.1 m y _).trans (mul_le_mul_of_nonneg_left aux_sym_2105 (Nat.cast_nonneg m))
  rw [dist_comm] at aux_sym_7858 aux_sym_5024
  rw [hcast] at e1
  have h_step_34948 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_2717 : 0 ≤ (m : ℝ) * K.aux_sym_5656 60 := mul_nonneg (Nat.cast_nonneg m) (hK.aux_lt_lem_457 60).le
  rw [h_step_13830]
  calc _ ≤ _ := dist_triangle4 _
        ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.aux_sym_347 (((P.1 : ℕ) : A.AuxStruct4) ^ m)))
        ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.aux_sym_347 0)) _
    _ ≤ m * (4 * K.aux_sym_5656 60) + m * K.aux_sym_5656 60 + m * (4 * K.aux_sym_5656 60) := add_le_add (add_le_add e1 aux_sym_5024) aux_sym_7858
    _ ≤ m * K.aux_sym_5656 59 := by linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
