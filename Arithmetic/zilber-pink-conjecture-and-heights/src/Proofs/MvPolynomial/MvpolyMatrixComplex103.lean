import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.MvPolynomial.MvpolyMatrixComplexLe17
import Proofs.MvPolynomial.MvpolyMatrixComplexSubset3
import Proofs.MvPolynomial.MvpolyMatrixComplexLe10
import Proofs.General.AuxLemmas1515

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.aux_sym_9152
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_2591 AuxNs1671.AuxNs6218 MvPolynomial AuxNs5875.AuxNs399
open aux_sym_2832 (co aux_sym_9323 aux_sym_3063)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_8093)
open aux_sym_4729.B (aux_sym_3383)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)

def complexDef_546 : Prop := aux_decl_752 fun n D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ, 1 ≤ δ → ∀ μ₁ ∈ aux_sym_94 D μ₀, ∃ k ≤ E 2 (δ + b),
  ∃ (χ : κ → aux_sym_3583 n ℚ) (f : κ → AuxNs1671.aux_sym_2504 D μ₀ → ℂ), (∀ i, AuxNs5875.aux_sym_4554 (E 2 (δ + b)) (χ i) ∧ AuxNs2025 D μ₀ Γ k (χ i) (f i)) ∧
    ∀ μ Y, AuxNs564 D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * Θ (e.σ μ) i

theorem aux_lem_11562 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) (aux_sym_10648 : AuxNs6120) : complexDef_546 := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 aux_sym_1749 ab₁ ab₂ aux_sym_6384 sr fs sc lw δ aux_sym_5881 μ₁ m₁
  obtain ⟨q, s, aux_sym_10648⟩ := aux_sym_10648 n D μ₀ h₀ g r B 𝔲 e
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
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + 1 ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ aux_sym_3336).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + 1 ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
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
  have p := fun c : _ × κ => ((T₁ c.1).mul (T₂ c.2)).mul (((T₁ c₀).pow i₁).mul ((T₂ h_step_49064).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero, smul_zero] at p
  have aux_sym_5952 : B.D.aux_sym_8435 fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.aux_sym_5811.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose f f₁ f₂ using fun c => aux_sym_7649 a aux_sym_1524 h₀ e aux_sym_10648 lw (a₁ * (j * (δ + b))) (((p c).mul T₃).aux_sym_6347.mul (aux_lem_23564 a x aux_sym_1524 h₀ e aux_sym_5952))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (aux_sym_283 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (aux_sym_283 e m').2.1
      have y₁ : (e.σ μ).1 = aux_sym_9078.aux_sym_47 β.1 (e.σ μ').1 := by rw [y, aux_sym_192]
      have y₂ : (e.σ μ).2 = aux_sym_47 δ' (e.σ μ').2 := by rw [y, aux_sym_192]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show 1 + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show 1 + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c).aux_sym_2926
      obtain ⟨C₁, b₁⟩ := hU (1 + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (1 + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (aux_le_lem_10691 (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (aux_sym_6713 μ m).le h_step_17221.ne' (by ring) (hC μ) (b₁ _ (aux_sym_283 e m).1 y) (b₂ _ (aux_sym_283 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (aux_sym_6713 μ m) q)
  have aux_sym_2926 := aux_sym_1749.mono (le_add_self : b ≤ δ + b)
  have aux_sym_2072 : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .aux_decl_256 (aux_sym_8093 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (aux_sym_2072 ab₁) (.mul (aux_sym_2072 aux_sym_6384) (.aux_decl_256 (aux_sym_8093 1 le_rfl)))
  have aux_sym_3055 : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .aux_decl_256 (aux_sym_3620.aux_le_lem_7464 1 le_add_self)
  refine ⟨_, aux_sym_302 aux_sym_2926 (.mul (.aux_sym_224 aux_sym_10648.le.2 (.add (aux_sym_2072 sr.2.1) .aux_sym_373)) m1.mono), _, f,
    fun c => ⟨fun i => ?_, by simpa only [add_zero] using f₁ c⟩, fun μ Y c => ⟨co M (e.σ μ).1 c₀ ^ i₁ * t (e.σ μ).2 h_step_49064 ^ i₂ *
      ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)) /
        aux_sym_8367 s (of Y) ^ (a₁ * (j * (δ + b))), ?_, fun i => (f₂ i μ Y c).trans (by rw [aux_sym_2838]; ring)⟩⟩
  · obtain ⟨z, y, w⟩ := (p c).ht i
    exact aux_sym_4729.B.aux_iff_lem_1300.2 ⟨z, _, y.trans (aux_sym_302 aux_sym_2926 (.mul (.aux_sym_224 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .aux_sym_373 m1.mono)) (.mul aux_sym_3055 aux_sym_3055.aux_lem_357))),
      Nat.factorial_pos _, aux_sym_302 aux_sym_2926 aux_sym_3055.aux_lem_357, w⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀')) (mul_ne_zero aux_sym_7338 h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (aux_sym_283 e m₁).2.1).2)))))
      (pow_ne_zero _ (aux_sym_10648.ne _ Y c))

theorem aux_sym_138 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1524 : auxDef_11238) (aux_sym_10648 : AuxNs6120) (aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998) (fst : auxDef_1705) (sr : aux_sym_1409) (F : ℕ → ℕ) (S : aux_sym_10109) (G : aux_sym_4729.AuxStruct114 F)
    (nm : aux_sym_4729.AuxNs3439 F S) : auxDef_4220 (aux_sym_4729.aux_sym_8270 F) S := by
  intro n D μ₀ p g r B 𝔲 e R M Γ aux_sym_3644 lv aux_sym_6506 gp μ₁ m₁
  have h_step_33566 : 65536 ≤ R := aux_sym_3644.2.2.1.1.1
  have aux_sym_9946 := AuxNs5269.aux_sym_162 lv
  obtain ⟨-, ⟨k, kl, bs⟩, -⟩ := nm.nm B.D M R aux_sym_3644.2.2.1.1 ⟨lv.1, aux_sym_9946, aux_sym_6506⟩
  have r1 := (aux_lt_lem_777 G R).le
  have r2 := aux_sym_3620.aux_le_lem_6896 1 (F R)
  obtain ⟨a₁, al, fs⟩ := fst g M r (F R) lv ⟨(aux_sym_3620.aux_le_lem_7464 95 aux_sym_6506).trans (aux_le_lem_461 G (m := 0) h_step_33566 le_rfl), aux_sym_3644.2.1.trans r1⟩
  have aux_sym_1252 : E 3 R ≤ E 1 (F R) := (aux_le_lem_461 G (m := 0) h_step_33566 le_rfl).trans r2
  have aux_sym_6544 : E 1 (F R) ≤ F^[2] R := aux_le_lem_461 G (m := 1) (h_step_33566.trans r1) le_rfl
  generalize E 1 (F R) = b at r2 al fs aux_sym_1252 aux_sym_6544
  have aux_sym_1749 : 65536 ≤ b := h_step_33566.trans (r1.trans r2)
  have l : E 2 (1 + b) ≤ aux_sym_4729.aux_sym_8270 F R := (aux_le_lem_461 G (m := 3) (le_add_left aux_sym_1749) ((show 1 + b ≤ F b by have := aux_lt_lem_777 G b; omega).trans
    (aux_le_lem_9924 G aux_sym_6544))).trans (aux_le_lem_8743 G (by norm_num) R)
  obtain ⟨j, aux_sym_6436, χ, f, u, v⟩ := aux_lem_11562 a x aux_sym_1524 aux_sym_10648 n D μ₀ p g r B 𝔲 e M _ _ _ Γ _ _ _ b _ aux_sym_1749 al (by omega) (kl.trans r2)
    ((sr n D μ₀ p g r B 𝔲 e R aux_sym_3644).mono aux_sym_1252) fs (AuxNs6561.aux_decl_349 (b := b) x aux_sym_3836 lv.1 aux_sym_9946 (by omega) bs) (fun γ u => ⟨gp.1.1 γ u, gp.2.1 γ u⟩)
    1 le_rfl μ₁ m₁
  exact ⟨j, aux_sym_6436.trans l, χ, f, fun i => ⟨fun c => ⟨((u i).1 c).1.trans l, ((u i).1 c).2.trans l⟩, (u i).2⟩, v⟩
end AuxNs5875.Q.aux_sym_9152
