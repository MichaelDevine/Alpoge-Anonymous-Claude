import Proofs.MvPolynomial.MvpolyMatrixDetEq72

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_2591 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_2832 (co aux_sym_9323 aux_sym_3063)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_8093)
open aux_sym_4729.B (aux_sym_3383)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)

theorem aux_sym_638 {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem aux_le_lem_10691 {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (aux_sym_2052 : 0 ≤ ψ) (p0 : 0 ≤ p) (aux_sym_5940 : 0 ≤ η) (aux_sym_9461 : 0 ≤ J) (d0 : 0 ≤ d) (h_step_18614 : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (aux_sym_638 two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (aux_sym_638 a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (aux_sym_5270 : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow aux_sym_5270 (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem aux_sym_9226 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) (aux_sym_10648 : AuxNs6120) : mvpolyComplexEvalDef := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 aux_sym_1749 ab₁ ab₂ aux_sym_6384 sr fs sc lw δ P ⟨⟨k, aux_sym_5881, hP⟩, -⟩
  obtain ⟨q, s, aux_sym_10648⟩ := aux_sym_10648 n D μ₀ h₀ g r B 𝔲 e
  refine aux_lem_14664 (D := D.aux_decl_417) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ aux_sym_94 D μ₀ := m₁
  obtain ⟨a0, h_step_17221, aux_sym_3336, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.aux_sym_5811.1, sc.aux_sym_5811.2.1, aux_sym_10648.le.1⟩
  obtain ⟨U, aux_sym_6835, aux_sym_7338, hU⟩ := fs.aux_sym_554 _ (aux_sym_283 e m₁).1
  obtain ⟨k', aux_sym_1352, h, hh, h0, hH⟩ := sc.aux_sym_554 _ (aux_sym_283 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (aux_sym_283 e m₁).1).1)
  obtain ⟨h_step_49064, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (aux_sym_283 e m₁).2.1).1)
  have d0 : ∀ μ ∈ aux_sym_94 D μ₀, 0 < aux_sym_5730 (e.σ μ).1 := fun μ m => (aux_sym_283 e m).1.2.2.det_pos
  have aux_sym_6713 : ∀ μ ∈ aux_sym_94 D μ₀, 0 < aux_decl_156 B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow aux_sym_3336.ne' (right_ne_zero_of_mul (z₂ _ (aux_sym_283 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ aux_sym_3336).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ h_step_17221)))
  let T := aux_sym_2464 D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (aux_sym_204 e (aux_sym_2832.aux_sym_317 c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, aux_sym_3383 l b (aux_sym_2832.aux_sym_317 c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [aux_sym_2832.aux_sym_317], by simp [aux_sym_2832.aux_sym_317]⟩, .aux_sym_373⟩, .aux_lem_591 _ .aux_sym_62]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .aux_decl_256 ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(aux_lem_14992 aux_sym_1524 h₀ e a x M c).ho, (aux_lem_14992 aux_sym_1524 h₀ e a x M c).aux_sym_9982⟩, aux_sym_1386 fun i => aux_sym_3383.aux_sym_302 (k := 0) (j := 50) aux_sym_1749 ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [aux_sym_204, div_eq_mul_inv]
    exact .mul (.aux_sym_191 (.aux_sym_39 aux_sym_1749 cr fun p => .mul (v p) (.aux_sym_39 aux_sym_1749 cr fun p' => .mul (.aux_decl_256 (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, aux_sym_4729.B.aux_iff_lem_1300.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .aux_sym_373⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨aux_lem_23564 a x aux_sym_1524 h₀ e (sc.aux_sym_5811.2.2.2 c), aux_sym_2439 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : aux_sym_204 e (aux_sym_2832.aux_sym_317 none) = 0 := funext fun _ => by simp [aux_sym_204, show aux_sym_2832.aux_sym_317 (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (aux_sym_2464.aux_sym_176 (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (aux_sym_2464.aux_sym_39 (aux_sym_2439 _ 0) h.support fun β m => by simpa using aux_sym_2464.aux_sym_8752 T₂ hh m)
  obtain ⟨S, ψ, p, eq⟩ := aux_sym_2464.aux_sym_347 (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ h_step_49064).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have aux_sym_5952 : B.D.aux_sym_8435 fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.aux_sym_5811.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => aux_sym_7649 a aux_sym_1524 h₀ e aux_sym_10648 lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).aux_sym_6347.mul (aux_lem_23564 a x aux_sym_1524 h₀ e aux_sym_5952))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (aux_sym_283 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (aux_sym_283 e m').2.1
      have y₁ : (e.σ μ).1 = aux_sym_9078.aux_sym_47 β.1 (e.σ μ').1 := by rw [y, aux_sym_192]
      have y₂ : (e.σ μ).2 = aux_sym_47 δ' (e.σ μ').2 := by rw [y, aux_sym_192]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).aux_sym_2926
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (aux_le_lem_10691 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (aux_sym_6713 μ m).le h_step_17221.ne' (by ring) (hC μ) (b₁ _ (aux_sym_283 e m).1 y) (b₂ _ (aux_sym_283 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (aux_sym_6713 μ m) q)
  have aux_sym_2926 := aux_sym_1749.mono (le_add_self : b ≤ δ + b)
  have aux_sym_2072 : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .aux_decl_256 (aux_sym_8093 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (aux_sym_2072 ab₁) (.mul (aux_sym_2072 aux_sym_6384) (.aux_decl_256 (aux_sym_8093 1 le_rfl)))
  have aux_sym_3055 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .aux_decl_256 (aux_sym_3620.aux_le_lem_7464 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, aux_sym_302 aux_sym_2926 (.mul (.aux_sym_224 aux_sym_10648.le.2 (.add (aux_sym_2072 sr.2.1) .aux_sym_373)) m1.mono), S, f, fun c m => ⟨fun i => ?_, aux_sym_5113 (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact aux_sym_4729.B.aux_iff_lem_1300.2 ⟨z, _, y.trans (aux_sym_302 aux_sym_2926 (.mul (.aux_sym_224 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .aux_sym_373 m1.mono)) (.mul aux_sym_3055 aux_sym_3055.aux_lem_357))),
      Nat.factorial_pos _, aux_sym_302 aux_sym_2926 aux_sym_3055.aux_lem_357, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (aux_sym_10648.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero aux_sym_7338 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (aux_sym_283 e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end AuxNs5875.AuxNs399
