import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2
import Proofs.CoreArithmetic.CoreArithmeticNs3170WittSubspaceLe

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
namespace PolynomialRingsNs1052
open MvPolynomial TrivSqZeroExt Arithmetic2.V.EffectiveForm
open Fintype (card)

variable {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}

theorem artin_galois_eq_lem_6734 {A ι : Type} [CommRing A] {_ : Algebra ℤ A} (y : ι → A)
    (f : MvPolynomial ι ℤ) :
    aeval y f = eval₂ (Int.castRingHom A) y f := by
  rw [aeval_def, Subsingleton.elim (algebraMap ℤ A) (Int.castRingHom A)]

theorem polynomial_rings_le_lem_1760 (h : MatrixLinearNs188.ArtinGaloisNs2378 w B θ) {k : ℕ} {x y : ℝ} (hxy : θ ^ k * x ≤ y) :
    x ≤ θ⁻¹ ^ k * y := by
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos h.pos k)]
  exact hxy

theorem log_card_sum_le_lem_2 (h : MatrixLinearNs188.ArtinGaloisNs2378 w B θ) {ι : Type} {s : Finset ι} {a : ι → F} {x : ℝ}
    (hs : s.card ≤ B) (hx : 0 ≤ x)
    (ha : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ θ⁻¹ * x := by
  rw [le_inv_mul_iff₀ h.pos]
  exact h.sum ι s a x hs hx ha

theorem val_le_lem_36 (h : MatrixLinearNs188.ArtinGaloisNs2378 w B θ) {n : ℕ} (hn : n ≤ B) : w n ≤ θ⁻¹ := by
  have := log_card_sum_le_lem_2 h (s := Finset.range n) (a := fun _ => (1 : F)) (x := 1)
      (by simpa using hn) zero_le_one
    fun _ _ => by simp
  simpa using this

theorem log_le_lem_14 (h : MatrixLinearNs188.ArtinGaloisNs2378 w B θ) (hB : 2 ≤ B) {a b : F} {x : ℝ} (ha : w a ≤ x) (hb : w b ≤ x) :
    w (a + b) ≤ θ⁻¹ * x := by
  have := log_card_sum_le_lem_2 h (s := Finset.univ) (a := fun i : Bool => if i then a else b) (x := x)
      (by simpa using hB)
    ((w.nonneg a).trans ha) fun i _ => by cases i <;> simpa
  simpa using this

theorem witt_subspace_prop_lem_2 (vector : MatrixLinearNs188.CombinatoricsGraphNs656) {S P : Type} [Fintype S] [DecidableEq S] [Fintype P]
    (h : MatrixLinearNs188.ArtinGaloisNs2378 w B θ) {j : ℕ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (u : S → P → F) (u' : P → F) (s₀ : S) (hS : card S + 2 ≤ B)
        (hS' : card S ^ 2 ≤ B)
    (hP : card P ≤ B) (hu : ∀ p, w (u s₀ p) ≤ 1)
        (hsep : ∀ s, s ≠ s₀ → ∃ p, θ ^ j ≤ w (u s p - u s₀ p))
    (hQ : ∀ (t : P → ℕ) (M : S → ℝ),
        (∀ s, w (∑ p, t p * u s₀ p) ≤ M s ∧ ∀ p, w (t p * u s p) ≤ M s) →
      θ ^ 2 * (w (∑ p, t p * u' p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, t p * (u s p - u s₀ p)))
          ≤ Λ * ∏ s, M s)
    (p : P) : θ ^ (4 + 3 * card S + (2 + j + 3 * card S) * card S) * w (u' p) ≤ Λ := by
  obtain ⟨t, ht, good⟩ := vector F S P w B θ
      (fun s p => if s = s₀ then u' p else u s p - u s₀ p) h hS
  generalize 3 * card S = k at good ⊢
  have hθ := h.pos
  have hκ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 h.le_one
  have h_le_hyp_8596 : 0 ≤ θ⁻¹ := zero_le_one.trans hκ
  set L : S → ℝ := fun s => w (∑ p, t p * (u s p - u s₀ p)) with hL
  have h_step_hyp_58940 : ∀ s, s ≠ s₀ → ∀ p, θ ^ k * w (u s p - u s₀ p) ≤ L s := fun s hs p => by
    simpa only [if_neg hs] using good s p
  have matrix_linear_le_lem_796 : ∀ s, s ≠ s₀ → 1 ≤ θ⁻¹ ^ (j + k) * L s := fun s hs => by
    obtain ⟨p, hp⟩ := hsep s hs
    refine polynomial_rings_le_lem_1760 h (le_trans ?_ (h_step_hyp_58940 s hs p))
    rw [mul_one, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hpos : ∀ s, s ≠ s₀ → 0 < L s := fun s hs =>
    pos_of_mul_pos_left (a := L s) (b := θ⁻¹ ^ (j + k)) (by linarith [matrix_linear_le_lem_796 s hs]) (by positivity)
  have h_step_hyp_57022 : ∀ p, w (t p) ≤ θ⁻¹ := fun p => val_le_lem_36 h ((ht p).trans hS')
  have h_abs_hyp_36 : ∀ p, w (t p * u s₀ p) ≤ θ⁻¹ := fun p => by
    rw [map_mul]
    exact (mul_le_mul (h_step_hyp_57022 p) (hu p) (w.nonneg _) h_le_hyp_8596).trans (mul_one _).le
  have hsum : w (∑ p, t p * u s₀ p) ≤ θ⁻¹ ^ 2 :=
    (log_card_sum_le_lem_2 h (by simpa using hP) h_le_hyp_8596 fun p _ => h_abs_hyp_36 p).trans (sq _).ge
  have key := hQ t (fun s => if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) fun s => by
    by_cases hs : s = s₀
    · subst hs
      simp only [if_true]
      exact ⟨hsum, fun p => (h_abs_hyp_36 p).trans (by nlinarith)⟩
    · simp only [if_neg hs]
      have e : θ⁻¹ ^ (2 + j + k) * L s = θ⁻¹ * (θ⁻¹ * (θ⁻¹ ^ (j + k) * L s)) := by ring
      refine ⟨hsum.trans ?_, fun p => ?_⟩
      · rw [e, ← mul_assoc, ← sq]
        exact le_mul_of_one_le_right (by positivity) (matrix_linear_le_lem_796 s hs)
      · have h₁ : w (u s p - u s₀ p) ≤ θ⁻¹ ^ (j + k) * L s :=
          (polynomial_rings_le_lem_1760 h (h_step_hyp_58940 s hs p)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (Nat.le_add_left k j)) (hpos s hs).le)
        have h₂ := log_le_lem_14 h (by omega) h₁ ((hu p).trans (matrix_linear_le_lem_796 s hs))
        rw [sub_add_cancel] at h₂
        rw [e, map_mul]
        exact mul_le_mul (h_step_hyp_57022 p) h₂ (w.nonneg _) h_le_hyp_8596
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ s ∈ Finset.univ.erase s₀, L s :=
      Finset.prod_pos fun s hs => hpos s (Finset.ne_of_mem_erase hs)
  have hM : (∏ s, if s = s₀ then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s) ≤
      θ⁻¹ ^ (2 + (2 + j + k) * card S) * ∏ s ∈ Finset.univ.erase s₀, L s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), if_pos rfl,
      Finset.prod_congr rfl fun s hs => if_neg (Finset.ne_of_mem_erase hs), Finset.prod_mul_distrib,
      Finset.prod_const, ← pow_mul, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ ?_) mvpoly_poly_tot_deg_le_lem_206.le
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) 2
  have h₃ : θ ^ 2 * w (∑ p, t p * u' p) ≤ θ⁻¹ ^ (2 + (2 + j + k) * card S) * Λ := by
    refine le_of_mul_le_mul_right ?_ mvpoly_poly_tot_deg_le_lem_206
    refine le_trans (le_of_eq (mul_assoc _ _ _)) (key.trans ?_)
    exact (mul_le_mul_of_nonneg_left hM hΛ).trans (le_of_eq (by ring))
  have h₄ : θ ^ k * w (u' p) ≤ w (∑ p, t p * u' p) := by simpa only [if_true] using good s₀ p
  rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ _)] at h₃
  refine le_trans ?_ h₃
  calc _ = θ ^ (2 + (2 + j + k) * card S) * (θ ^ 2 * (θ ^ k * w (u' p))) := by ring
    _ ≤ _ := by gcongr

theorem core_arithmetic_le_lem_104 {G G' : ℕ → ℕ} (h : Lift G G') {g d : ℕ} (hd : d ≤ g) : G ((g + 2) ^ 2) ≤ G' g ∧
    (d * d + 1 + 1) ^ d ^ d ≤ G' g ∧ d.factorial + 2 ≤ G' g ∧ d ^ d + 2 ≤ G' g ∧
        (d ^ d) ^ 2 ≤ G' g ∧
    d * d + 1 ≤ G' g ∧ 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ G' g := by
  have hG := h.1
  have h₀ : d ≤ G^[0] g := hd
  have hc : ∀ {c : ℕ}, c ≤ 1000 → c ≤ G^[2] g := fun hc => hc.trans (hG.core_arithmetic_le_lem_2840 g)
  have hg : (g + 2) ^ 2 ≤ G^[1] g := hG.core_arithmetic_le_lem_5132 (i := 0) le_rfl (by omega)
  have hs : d * d + 1 + 1 ≤ G^[2] g :=
      hG.up (le_trans (by nlinarith [Nat.mul_le_mul hd hd]) hg) (by norm_num)
  have hn : d ^ d ≤ G^[2] g := hG.up (hG.artin_galois_le_of_nat_deg_lem h₀ h₀) (by norm_num)
  have hf : d.factorial ≤ G^[2] g := hG.up (hG.core_arithmetic_le_lem_62 h₀) (by norm_num)
  have h₃ : 3 * d ^ d ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (hc (by norm_num)) hn
  have h₄ : d.factorial + 5 ≤ G^[3] g := hG.log_le_lem_14 hf (hc (by norm_num))
  have h₅ : (d.factorial + 5 + 3 * d ^ d) * d ^ d ≤ G^[5] g :=
      hG.tensor_liouville_le_lem_8 (hG.log_le_lem_14 h₄ h₃) (hG.up hn (by norm_num))
  have h₆ : 4 + 3 * d ^ d ≤ G^[5] g :=
      hG.up (hG.log_le_lem_14 (hG.up (hc (by norm_num)) (by norm_num)) h₃) (by norm_num)
  refine ⟨h.le (hG.abelian_heights_le_lem_2 hg) (by norm_num), h.le (hG.artin_galois_le_of_nat_deg_lem hs hn) (by norm_num),
    h.le (le_trans (by omega) h₄) (by norm_num), h.le (hG.log_le_lem_14 hn (hc (by norm_num)))
        (by norm_num),
    h.le (hG.artin_galois_le_of_nat_deg_lem hn (hc (by norm_num))) (by norm_num), h.le (le_trans (by omega) hs)
        (by norm_num), ?_⟩
  rw [show 2 + (d.factorial + 3) = d.factorial + 5 by omega]
  exact h.le (hG.log_le_lem_14 h₆ h₅) (by norm_num)

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188.PolynomialRingsNs1052

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
open MvPolynomial TrivSqZeroExt Arithmetic2.V.EffectiveForm PolynomialRingsNs1052
open Fintype (card)

theorem polynomial_rings_eq_lem_6018 : MatrixLinearNs188.PolynomialRingsNs1052 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 combinatoricsGraphDef_376 product separation vector G G' h complex_analytic_iff_of_mvpoly_poly_lem_6 g d F _ w θ Λ z β x r hd hx
      core_arithmetic_prop_of_prime_lem_8 hz hΛ hf hr
  obtain ⟨b₁, b₂, b₃, b₄, h_le_hyp_11920, b₆, h_le_hyp_15390⟩ := core_arithmetic_le_lem_104 h hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → Bounded2 a P → Bounded2 b P :=
      fun {a b P} =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) a b P P).1
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
      fun o => o.elim x fun matrixLinearDef_184 => X matrixLinearDef_184.1 - X matrixLinearDef_184.2
  let ρ : Option (Fin d × Fin d) → F := fun o => o.elim r fun matrixLinearDef_184 => (z matrixLinearDef_184.1 - z matrixLinearDef_184.2)⁻¹
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ := fun o => o.elim 1 y
  have hX : ∀ a : Fin d, Bounded2 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx' : ∀ o, Bounded2 ((g + 2) ^ 2) (x' o) := by
    rintro (_ | _ | ⟨a, b⟩)
    · exact (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) _ 0 0 0).2.2.2.1 1 Nat.one_le_two_pow
    · exact mono (by nlinarith) hx
    · have := (witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 1 0 (X a) (-X b)).2.2.2.2.2.1 (hX a)
        ((witt_subspace_eq_of_mvpoly_poly_lem_350 (Fin d) (Fin d) 1 0 (X b) 0).2.2.2.2.1 (hX b))
      rw [← sub_eq_add_neg] at this
      exact mono (by nlinarith) this
  have hcard : card (Fin d → Fin d) = d ^ d := by simp
  obtain ⟨f, hfb, hfv⟩ := complex_analytic_iff_of_mvpoly_poly_lem_6 ((g + 2) ^ 2) d _ x' (by simp; nlinarith [Nat.mul_le_mul hd hd]) hx'
  have key := witt_subspace_prop_lem_2 vector core_arithmetic_prop_of_prime_lem_8 (j := d.factorial + 3) hΛ
      (fun (s : Fin d → Fin d) p => ρ p * aeval (z ∘ s) (y p))
    (fun p => ρ p * mvpolyPolyDerivDef_50 z β (y p)) id (hcard ▸ b₄) (hcard ▸ h_le_hyp_11920) (by simpa using b₆) ?_ ?_ ?_ none
  · rw [hcard] at key
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one core_arithmetic_prop_of_prime_lem_8.pos.le core_arithmetic_prop_of_prime_lem_8.le_one h_le_hyp_15390)
        (w.nonneg _)).trans key
  · rintro (_ | ⟨a, b⟩)
    · exact hr
    · by_cases hab : z a - z b = 0
      · simp [ρ, hab]
      · simp [ρ, y, hab]
  · intro s hs
    obtain ⟨a, b, hab⟩ := separation F w _ d θ z s core_arithmetic_prop_of_prime_lem_8 b₃ hz hs
    refine ⟨some (a, b), hab.trans (le_of_eq ?_)⟩
    simp only [ρ, y, Option.elim_some, map_sub, aeval_X, Function.comp_apply, id_eq, mul_sub]
  · intro t M hM
    have hb := product F (Fin d → Fin d) _ w _ θ Λ (fun s o => aeval (z ∘ s) (x' o))
      (fun s o => mvpolyPolyDerivDef_50 (z ∘ s) (β ∘ s) (x' o))
      (fun o => o.elim (-∑ p, t p * (ρ p * aeval (z ∘ id) (y p))) fun p => t p * ρ p) M id core_arithmetic_prop_of_prime_lem_8
      (by simpa using b₂) hΛ (fun s => (w.nonneg _).trans (hM s).1) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hb
      congr 2
      · congr 1
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, Function.comp_id]
        rw [show mvpolyPolyDerivDef_50 z β (1 : MvPolynomial (Fin d) ℤ) = 0 by simp [mvpolyPolyDerivDef_50], zero_mul, zero_add]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.prod_congr rfl fun s _ => congrArg w ?_
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
        rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    · intro α
      have e : (∏ s : Fin d → Fin d, ∑ o, C (MatrixLinearNs188.det_sum_exists_lem (fun o => aeval (z ∘ s) (x' o))
          (fun o => mvpolyPolyDerivDef_50 (z ∘ s) (β ∘ s) (x' o)) o) * X o).coeff α =
          inl (aeval (MatrixLinearNs188.coeffDef_2 z) (f α)) + inr
              (mvpolyPolyDerivDef_50 (MatrixLinearNs188.coeffDef_2 z) (MatrixLinearNs188.polyCoeffSumDef z β) (f α)) := by
        have val_iff_lem_160 : ∀ (y v : Fin d → F) (P : MvPolynomial (Fin d) ℤ),
            eval₂ (Int.castRingHom _) (MatrixLinearNs188.det_sum_exists_lem y v) P = inl (aeval y P) + inr
                (mvpolyPolyDerivDef_50 y v P) := fun y v P =>
          (artin_galois_eq_lem_6734 _ _).symm.trans ((combinatoricsGraphDef_376 F).1 _ y v P)
        have h₁ := hfv (DualNumber F) (MatrixLinearNs188.det_sum_exists_lem z β) α
        simp only [artin_galois_eq_lem_6734] at h₁
        rw [← val_iff_lem_160, ← (combinatoricsGraphDef_376 F).2, h₁]
        refine congrArg (fun Q : MvPolynomial (Option (Option (Fin d × Fin d)))
            (DualNumber F) => Q.coeff α) ?_
        refine Finset.prod_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
        exact congrArg (fun c => C c * X o) (val_iff_lem_160 (z ∘ s) (β ∘ s) (x' o)).symm
      rw [e]
      simpa using hf _ (mono b₁ (hfb α))
    · rintro s (_ | p)
      · simp only [x', Option.elim_none, map_one, one_mul, AbsoluteValue.map_neg]
        exact (hM s).1
      · refine le_trans (le_of_eq (congrArg w ?_)) ((hM s).2 p)
        simp only [x', Option.elim_some]
        ring
    · rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
      simp only [x', Option.elim_none, Option.elim_some, map_one, one_mul]
      rw [neg_add_eq_zero]
      exact Finset.sum_congr rfl fun p _ => by ring

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
