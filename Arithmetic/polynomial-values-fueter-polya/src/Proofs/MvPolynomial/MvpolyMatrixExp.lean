module
public import Proofs.MvPolynomial.MvpolyIdealExp
import Proofs.MvPolynomial.MvpolyPolyMatrix130

public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 aux_sym_5167.AuxNs6785.AuxNs100 aux_sym_5167.AuxNs6785.AuxNs66

namespace AuxNs4636
open aux_sym_5167.V.aux_sym_7037.AuxNs3435

theorem mvpoly_lem_118 {σ : Type} {k : ℕ} (hk : 1 ≤ k) (a : σ) : aux_sym_388 k (X a : MvPolynomial σ ℤ) :=
  aux_sym_6714 hk (mvpoly_lem_226 a)

theorem aux_sym_413 {σ : Type} (k : ℕ) : aux_sym_388 k (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_66 (σ := σ) (g := k) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aux_lem_27481 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact aux_lem_33424 hP (aux_lem_16499 hQ)

theorem mvpoly_lem_130 {σ : Type} (a b d e : σ) :
    aux_sym_388 5 (X a ^ 2 + X b ^ 2 + X d ^ 2 - X e : MvPolynomial σ ℤ) :=
  aux_lem_27481 (aux_lem_33424 (aux_sym_6714 (by norm_num) (aux_lem_33424 (aux_lem_9332 (mvpoly_lem_226 a) 2)
    (aux_lem_9332 (mvpoly_lem_226 b) 2))) (aux_sym_6714 (by norm_num) (aux_lem_9332 (mvpoly_lem_226 d) 2)))
    (mvpoly_lem_118 (by norm_num) e)

theorem aux_lem_31890 {σ : Type} (a b d : σ) : aux_sym_388 5 (X a - X b + X d : MvPolynomial σ ℤ) :=
  aux_sym_6714 (by norm_num) (aux_lem_33424 (aux_lem_27481 (mvpoly_lem_118 le_rfl a) (mvpoly_lem_118 le_rfl b))
    (mvpoly_lem_118 (by norm_num) d))

theorem mvpoly_lem_210 {σ : Type} (a b : σ) : aux_sym_388 5 (X a - X b - 1 : MvPolynomial σ ℤ) :=
  aux_sym_6714 (by norm_num) (aux_lem_27481 (aux_lem_27481 (mvpoly_lem_118 le_rfl a) (mvpoly_lem_118 le_rfl b))
    (aux_sym_413 2))

theorem mvpoly_lem_319 {σ : Type} (a b d : σ) : aux_sym_388 5 (X a - X b + X d - 1 : MvPolynomial σ ℤ) :=
  aux_sym_6714 (by norm_num) (aux_lem_27481 (aux_lem_33424 (aux_lem_27481 (mvpoly_lem_118 le_rfl a)
    (mvpoly_lem_118 le_rfl b)) (mvpoly_lem_118 (by norm_num) d)) (aux_sym_413 3))

theorem aux_lem_15643 (c : Fin 3) (i : Fin 10) : aux_sym_388 5 (mvpolyDef_341 c i) := by
  fin_cases i
  · simp only [mvpolyDef_341, Fin.zero_eta, Matrix.cons_val]; exact mvpoly_lem_130 _ _ _ _
  · simp only [mvpolyDef_341, Fin.mk_one, Matrix.cons_val]; exact aux_lem_31890 _ _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact aux_lem_31890 _ _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact aux_lem_31890 _ _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_210 _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_210 _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_210 _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_319 _ _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_319 _ _ _
  · simp only [mvpolyDef_341, Fin.reduceFinMk, Matrix.cons_val]; exact mvpoly_lem_319 _ _ _


theorem aux_le_lem_101 {m : ℕ} {x : Fin 3 → ℤ} (hx : aux_sym_3072 x = m) (i : Fin 3) : |(x i : ℝ)| ≤ √(m : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 + (x 2 : ℝ) ^ 2) = m := by
    have := congrArg (fun n : ℤ => (n : ℝ)) hx
    simp only [aux_sym_3072, dotProduct, Fin.sum_univ_three, Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    rw [← this]; ring
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ), sq_nonneg (x 2 : ℝ)]

theorem aux_le_lem_1833 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (hn : |(n : ℝ)| ≤ B) :
    Height.logHeight₁ (n : ℚ) ≤ Real.log B := by
  rw [Rat.logHeight₁_eq_log_max]
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  exact Real.log_le_log (by positivity) (max_le hn hB)

theorem sum_le_lem_283 {m : ℕ} (hm : 1 ≤ m) {x₀ : Fin 3 → ℤ} (h : ∀ i, |(x₀ i : ℝ)| ≤ √(m : ℝ)) :
    ∑ j, Height.logHeight₁ (auxDef_7766 m x₀ j) ≤ 5 / 2 * Real.log m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have aux_sym_5417 : Real.log √(m : ℝ) = Real.log m / 2 := Real.log_sqrt (by positivity)
  have h0 : Height.logHeight₁ ((m : ℤ) : ℚ) ≤ Real.log m :=
    aux_le_lem_1833 hm' (by simp)
  simp only [Fin.sum_univ_four, auxDef_7766, Matrix.cons_val]
  have e : ((m : ℚ)) = ((m : ℤ) : ℚ) := by simp
  rw [e]
  have h1 := aux_le_lem_1833 hs (h 0)
  have h2 := aux_le_lem_1833 hs (h 1)
  have h3 := aux_le_lem_1833 hs (h 2)
  linarith

theorem aux_lt_lem_749 {δ L H aux_sym_7812 g A : ℝ} (hδ : 0 < δ) (h_step_45324 : δ ≤ 1 / 4) (hA : 0 ≤ A) (hL : 4 + 4 * A ≤ δ * L)
    (hg : 40 ≤ (g + 1) * δ) (h_step_8519 : 0 ≤ H) (hH : H ≤ 5 / 2 * L) (h_step_54353 : 0 ≤ aux_sym_7812) (hX : aux_sym_7812 ≤ L / 2 + 3 / 4) :
    1 / (g + 1) * (H + 12 * aux_sym_7812) + A < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by
  have hg1 : 0 < g + 1 := by
    by_contra h; push Not at h; nlinarith
  have aux_sym_2075 : 1 / (g + 1) ≤ δ / 40 := by
    rw [div_le_div_iff₀ hg1 (by norm_num)]; linarith
  have hB : 0 ≤ H + 12 * aux_sym_7812 := by positivity
  have h_step_14704 : 0 ≤ L := by
    by_contra h; push Not at h; nlinarith
  calc 1 / (g + 1) * (H + 12 * aux_sym_7812) + A ≤ δ / 40 * (H + 12 * aux_sym_7812) + A := by
        gcongr
    _ ≤ δ / 40 * (17 / 2 * L + 9) + A := by
        have : H + 12 * aux_sym_7812 ≤ 17 / 2 * L + 9 := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ δ / 40)
        linarith
    _ < L / 2 - 2 * ((1 / 4 - δ) * L) - 1 := by nlinarith

theorem aux_le_lem_5765 {m δ d : ℝ} (hm : 0 < m) (h : d ^ 4 * m ^ (4 * δ) ≤ m) :
    |d| ≤ m ^ (1 / 4 - δ) := by
  have hδ : 0 < m ^ δ := Real.rpow_pos_of_pos hm δ
  have h4 : m ^ (4 * δ) = (m ^ δ) ^ 4 := by
    rw [show (4 : ℝ) * δ = δ * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hm.le]
  have hq : m = (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_mul_natCast hm.le]; norm_num
  have hsplit : m ^ (1 / 4 : ℝ) = m ^ (1 / 4 - δ) * m ^ δ := by
    rw [← Real.rpow_add hm]; norm_num
  have hp : (|d| * m ^ δ) ^ 4 ≤ (m ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, ← hq, ← h4, pow_abs, abs_of_nonneg (by positivity)]; exact h
  have hle : |d| * m ^ δ ≤ m ^ (1 / 4 : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hp
  rw [hsplit] at hle
  exact le_of_mul_le_mul_right hle hδ

theorem aux_eq_zero_lem_52 {m δ : ℝ} {d : ℤ} (hm : 1 < m) (hδ : 1 / 4 < δ)
    (h : (d : ℝ) ^ 4 * m ^ (4 * δ) ≤ m) : d = 0 := by
  by_contra hd
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := by
    calc (1 : ℝ) ≤ |(d : ℝ)| ^ 4 := one_le_pow₀ h1
      _ = (d : ℝ) ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have h3 : m < m ^ (4 * δ) := by
    conv_lhs => rw [← Real.rpow_one m]
    exact Real.rpow_lt_rpow_of_exponent_lt hm (by linarith)
  have h4 : 0 < m ^ (4 * δ) := by positivity
  nlinarith

theorem aux_le_lem_2669 {m : ℕ} (hm : 1 ≤ m) {δ N : ℝ} (hN1 : 1 ≤ N) (hN : 1 / N ≤ δ) :
    (√(m : ℝ) + 1) ^ (1 / N) ≤ 2 * (m : ℝ) ^ (δ / 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have aux_sym_6804 : 0 ≤ 1 / N := by positivity
  calc (√(m : ℝ) + 1) ^ (1 / N) ≤ (2 * √(m : ℝ)) ^ (1 / N) :=
        Real.rpow_le_rpow (by positivity) (by linarith) aux_sym_6804
    _ = 2 ^ (1 / N) * √(m : ℝ) ^ (1 / N) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 2 ^ (1 : ℝ) * √(m : ℝ) ^ δ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith)).2 hN1))
          (Real.rpow_le_rpow_of_exponent_le hs hN) (by positivity) (by positivity)
    _ = 2 * (m : ℝ) ^ (δ / 2) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf

theorem aux_le_lem_5625 {m K δ : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hm : (6 * K + 6) ^ (2 / δ) ≤ m) :
    6 * K * m ^ (δ / 2) ≤ m ^ δ := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hbase : 6 * K + 6 ≤ m ^ (δ / 2) := by
    calc 6 * K + 6 = ((6 * K + 6) ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by positivity)]; field_simp; simp
      _ ≤ m ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hm (by positivity)
  have hsq : m ^ δ = m ^ (δ / 2) * m ^ (δ / 2) := by
    rw [← Real.rpow_add hm0]; ring_nf
  have hp : 0 < m ^ (δ / 2) := by positivity
  rw [hsq]; nlinarith

theorem aux_injective_lem_85 (c : Fin 3) (x₀ : Fin 3 → ℤ) : Function.Injective fun x => auxDef_10181 c x x₀ := by
  intro x y h
  funext i
  have h4 := congrFun h (.inr 4)
  have h5 := congrFun h (.inr 5)
  have aux_sym_10106 := congrFun h (.inr 6)
  simp only [auxDef_10181, Sum.elim_inr, Matrix.cons_val] at h4 h5 aux_sym_10106
  fin_cases i <;> simp <;> omega

theorem aux_le_lem_7393 {c : Fin 3} {x x₀ : Fin 3 → ℤ} {B : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ B)
    (hd : ∀ i, |(x i : ℝ) - x₀ i| ≤ B) (l : Fin 2 ⊕ Fin 10) : |(auxDef_10181 c x x₀ l : ℝ)| ≤ B + 1 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  rcases l with a | k
  · simp only [auxDef_10181, Sum.elim_inl]; linarith [hx (auxDef_6039 c a)]
  · have e1 := fun i => (abs_add_le (x i : ℝ) 1).trans_eq (by rw [abs_one])
    have e2 := fun i => (abs_add_le ((x i : ℝ) - x₀ i) 1).trans_eq (by rw [abs_one])
    fin_cases k <;> simp [auxDef_10181] <;> first
      | linarith [hx c] | linarith [hd 0] | linarith [hd 1] | linarith [hd 2]
      | linarith [hx 0, e1 0] | linarith [hx 1, e1 1] | linarith [hx 2, e1 2]
      | linarith [hd 0, e2 0] | linarith [hd 1, e2 1] | linarith [hd 2, e2 2]

theorem aux_le_lem_4733 {δ : ℝ} (h_step_45324 : δ ≤ 1 / 4) : 40 / δ ≤ (auxDef_10780 δ : ℝ) := by
  unfold auxDef_10780
  rw [min_eq_left h_step_45324]
  push_cast
  linarith [Nat.le_ceil (40 / δ)]

theorem aux_lem_82 {G : ℕ → ℕ} (fibre : auxDef_1089 G) (aux_sym_5632 : AuxNs5628 G) (count : finsetCardDef_9)
    (vertical : auxDef_12197) (score : AuxNs1371) (aux_sym_3265 : AuxNs5651) (aux_sym_9145 : AuxNs1744)
    {δ : ℝ} (hδ : 0 < δ) (h_step_45324 : δ ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m)
    (aux_sym_5417 : (4 + 4 * (G (auxDef_10780 δ + 1) : ℝ)) / δ ≤ Real.log m) {S : Finset (Fin 3 → ℤ)}
    (hS : ∀ x ∈ S, aux_sym_3072 x = m ∧ aux_sym_552 x = 1) {x₀ : Fin 3 → ℤ} (hx₀ : x₀ ∈ S)
    (hdiff : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ)) (c : Fin 3) :
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) ≤
      2 * G (G (auxDef_10780 δ) + auxDef_10780 δ) * (m : ℝ) ^ (δ / 2) := by
  set g := auxDef_10780 δ with h_step_39327
  have h_step_26937 : 40 ≤ g := by rw [h_step_39327]; unfold auxDef_10780; omega
  have hg : 40 / δ ≤ (g : ℝ) := aux_le_lem_4733 h_step_45324
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm'
  have h_step_36804 : 1 ≤ (m : ℝ) ^ (1 / 4 - δ) := Real.one_le_rpow hm' (by linarith)
  have h_step_38953 : (m : ℝ) ^ (1 / 4 - δ) ≤ √(m : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith)
  have hT := count G G fibre aux_sym_5632 g 2 10 (Fin 4) (mvpolyDef_341 c) (auxDef_7766 m x₀) (√(m : ℝ) + 1)
    ((S.filter fun x => ∀ i, |x i| ≤ |x c|).image fun x => auxDef_10181 c x x₀) (by simp; omega)
    (fun i => aux_sym_6714 (by omega) (aux_lem_15643 c i)) (by linarith) ?coords ?vert ?frames
    (fun H hH _ => ⟨aux_sym_9145 c m x₀ H hH, fun _ _ _ => aux_sym_3265 c m x₀ H _⟩)
  case coords =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx l
    refine aux_le_lem_7393 (fun i => aux_le_lem_101 (hS x hx.1).1 i) (fun i => ?_) l
    have := hdiff x hx.1 i
    push_cast at this
    linarith
  case vert =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx
    refine vertical c m x x₀ (hS x hx.1).1 fun h0 => ?_
    have hx0 : x = 0 := funext fun i => by
      have := hx.2 i
      rw [h0, abs_zero] at this
      exact abs_nonpos_iff.1 this
    have := (hS x hx.1).1
    rw [hx0] at this
    simp [aux_sym_3072] at this
    omega
  case frames =>
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    intro x hx v aux_sym_6589
    obtain ⟨I, b, h1, h2, h3⟩ := score c m x x₀ _ (by omega) h_step_36804 (hS x hx.1).1 (hS x hx.1).2 hx.2
      (hdiff x hx.1) v aux_sym_6589
    refine ⟨I, b, h1, h2, lt_of_lt_of_le ?_ h3⟩
    rw [Real.log_rpow hm0]
    unfold aux_sym_6064
    have hH := sum_le_lem_283 hm fun i => aux_le_lem_101 (hS x₀ hx₀).1 i
    have h_step_8519 : 0 ≤ ∑ j, Height.logHeight₁ (auxDef_7766 m x₀ j) :=
      Finset.sum_nonneg fun j _ => Height.zero_le_logHeight₁ _
    have h_step_54353 : 0 ≤ Real.log (√(m : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hX : Real.log (√(m : ℝ) + 1) ≤ Real.log m / 2 + 3 / 4 := by
      calc Real.log (√(m : ℝ) + 1) ≤ Real.log (2 * √(m : ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log m / 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hm0.le]
        _ ≤ Real.log m / 2 + 3 / 4 := by linarith [Real.log_two_lt_d9]
    have h_step_9098 : 40 ≤ ((g : ℝ) + 1) * δ := by
      have := (div_le_iff₀ hδ).1 hg
      nlinarith
    have hL : 4 + 4 * (G (g + 1) : ℝ) ≤ δ * Real.log m := by
      have := (div_le_iff₀ hδ).1 aux_sym_5417
      linarith
    have := aux_lt_lem_749 hδ h_step_45324 (Nat.cast_nonneg _) hL h_step_9098 h_step_8519 hH h_step_54353 hX
    push_cast
    norm_num at this ⊢
    linarith
  rw [Finset.card_image_of_injective _ (aux_injective_lem_85 c x₀)] at hT
  have hN1 : 1 ≤ (G g : ℝ) + g + 1 := by
    have := (Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  have hN : 1 / ((G g : ℝ) + g + 1) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ).1 hg
    nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  calc _ ≤ _ := hT
    _ ≤ (G (G g + g) : ℝ) * (2 * (m : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left (aux_le_lem_2669 hm hN1 hN) (Nat.cast_nonneg _)
    _ = 2 * G (G g + g) * (m : ℝ) ^ (δ / 2) := by ring

end AuxNs4636

open AuxNs4636 in
theorem aux_lem_23616 : AuxNs4636 := by
  intro G _ fibre aux_sym_5632 count vertical score aux_sym_3265 aux_sym_9145 δ hδ m hm S hS hdiff
  set a := (4 + 4 * (G (auxDef_10780 δ + 1) : ℝ)) / min δ (1 / 4) with ha
  have aux_sym_2099 : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have ha0 : 0 < a := by positivity
  have hcast : Real.exp a + ((6 * G (G (auxDef_10780 δ) + auxDef_10780 δ) + 6 : ℕ) : ℝ) ^ (2 / δ) ≤ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hm
    unfold expDef_63 at h
    push_cast at h
    have h1 := Nat.le_ceil (Real.exp a)
    have h2 := Nat.le_ceil (((6 * G (G (auxDef_10780 δ) + auxDef_10780 δ) + 6 : ℕ) : ℝ) ^ (2 / δ))
    push_cast at h1 h2 ⊢
    linarith
  have h_step_46625 : 0 ≤ ((6 * G (G (auxDef_10780 δ) + auxDef_10780 δ) + 6 : ℕ) : ℝ) ^ (2 / δ) := by positivity
  have aux_sym_4200 : Real.exp a ≤ m := by linarith
  have hm1 : (1 : ℝ) < m := lt_of_lt_of_le (Real.one_lt_exp_iff.2 ha0) aux_sym_4200
  have hm0 : 0 < (m : ℝ) := by linarith
  by_cases h_step_45324 : δ ≤ 1 / 4
  · rw [min_eq_left h_step_45324] at ha
    have aux_sym_5417 : a ≤ Real.log m := by
      rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos a) aux_sym_4200
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp; positivity
    have hd : ∀ x ∈ S, ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ (m : ℝ) ^ (1 / 4 - δ) := fun x hx i =>
      aux_le_lem_5765 hm0 (hdiff x hx x₀ hx₀ i)
    have hcover : S ⊆ Finset.univ.biUnion fun c => S.filter fun x => ∀ i, |x i| ≤ |x c| := by
      intro x hx
      obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨c, hx, fun i => hc i (Finset.mem_univ i)⟩
    have hcard : (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hK := aux_le_lem_5625 (m := (m : ℝ)) hδ (Nat.cast_nonneg (G (G (auxDef_10780 δ) + auxDef_10780 δ)))
      (by push_cast at hcast ⊢; linarith [Real.exp_pos a])
    calc (S.card : ℝ) ≤ ∑ c : Fin 3, ((S.filter fun x => ∀ i, |x i| ≤ |x c|).card : ℝ) := hcard
      _ ≤ ∑ _c : Fin 3, 2 * (G (G (auxDef_10780 δ) + auxDef_10780 δ) : ℝ) * (m : ℝ) ^ (δ / 2) :=
          Finset.sum_le_sum fun c _ => aux_lem_82 fibre aux_sym_5632 count vertical score aux_sym_3265 aux_sym_9145 hδ h_step_45324
            (by exact_mod_cast hm1.le) (by rw [← ha]; exact aux_sym_5417) hS hx₀ hd c
      _ = 6 * (G (G (auxDef_10780 δ) + auxDef_10780 δ) : ℝ) * (m : ℝ) ^ (δ / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (m : ℝ) ^ δ := hK
  · push Not at h_step_45324
    have aux_sym_3753 : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy => funext fun i => ?_
      have h0 : x i - y i = 0 := aux_eq_zero_lem_52 hm1 h_step_45324 (hdiff x hx y hy i)
      omega
    calc (S.card : ℝ) ≤ 1 := by exact_mod_cast aux_sym_3753
      _ ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1.le hδ.le

end aux_sym_5167.AuxNs6785.AuxNs6869
