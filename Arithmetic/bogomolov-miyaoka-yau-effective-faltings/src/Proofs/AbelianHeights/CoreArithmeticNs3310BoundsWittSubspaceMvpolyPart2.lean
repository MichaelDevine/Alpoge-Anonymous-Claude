module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.WittSubspaceNs1084
open Fintype (card)

namespace AbelianHeightsBoundsNs

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_prop_lem_178 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, h0, he⟩

theorem abelian_heights_prop_lem_648 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => artin_galois_prop_lem_3028 h (hP.2.2.1 b), fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem witt_subspace_le_lem_236 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (witt_subspace_le_lem_236 hG x)) c _

theorem mono_eq_lem (hG : CoreArithmeticNs3170 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem abelian_heights_le_lem_2 (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem abelian_heights_le_lem_614 (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [CoreArithmeticNs62.val, h]

theorem artin_galois_mem_lem_24 (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {ι : Type} (z : CoreArithmeticNs62 K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (polynomial_rings_eq_lem_4206 z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, polynomial_rings_eq_lem_4206 z (aeval w' p).2]
  exact h2

end Points

theorem log_height_le_lem_92 {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have core_arithmetic_eq_lem_15176 : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [core_arithmetic_eq_lem_15176, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [core_arithmetic_eq_lem_15176, logHeight_smul_eq_logHeight w hc]

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem abelian_heights_le_of_log_lem_6 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_hyp_3848 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have diff_on_diff_exists_lem_8 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have h_step_hyp_14068 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) h_step_hyp_14068) (mul_nonneg hL core_arithmetic_exists_lem_828.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ core_arithmetic_exists_lem_828.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem abelian_heights_le_lem_130 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R deriv_norm_integral_le_lem_2, m ≤ g → R ≤ G g → m * G (G g + deriv_norm_integral_le_lem_2) + (m + 2) * R ≤ G' (g + deriv_norm_integral_le_lem_2)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (combinatorics_graph_le_lem_1586 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := combinatorics_graph_le_lem_1586 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (abelian_heights_le_lem_614 hG h1 le_rfl).1
    exact (abelian_heights_le_lem_2 hG (abelian_heights_le_lem_2 hG h2)).trans (top 5 g (by norm_num))
  · intro m R deriv_norm_integral_le_lem_2 hm hR
    set b := g + deriv_norm_integral_le_lem_2
    have hg : g ≤ G^[0] b := Nat.le_add_right g deriv_norm_integral_le_lem_2
    have hdn : deriv_norm_integral_le_lem_2 ≤ G^[1] b := (Nat.le_add_left deriv_norm_integral_le_lem_2 g).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 1) b)
    have h_le_hyp_724 : G g ≤ G^[1] b := abelian_heights_le_lem_2 hG hg
    have h2 : G g + deriv_norm_integral_le_lem_2 ≤ G^[2] b := (abelian_heights_le_lem_614 hG h_le_hyp_724 hdn).1
    have h3 : G (G g + deriv_norm_integral_le_lem_2) ≤ G^[3] b := abelian_heights_le_lem_2 hG h2
    have prop_fld_212 : m ≤ G^[3] b := (hm.trans hg).trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + deriv_norm_integral_le_lem_2) ≤ G^[4] b := (abelian_heights_le_lem_614 hG prop_fld_212 h3).2
    have matrix_linear_eq_zero_lem_508 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (witt_subspace_le_lem_236 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (abelian_heights_le_lem_614 hG matrix_linear_eq_zero_lem_508 (hR.trans h_le_hyp_724)).2.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) b)
    exact (abelian_heights_le_lem_614 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem log_height_discr_le_of_mvpoly_poly_lem_2 {G' : ℕ → ℕ} (h_eq_hyp_3940 : IsFinrankAbsSumExistsPred2) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
  have := (h_eq_hyp_3940 P F y).2.1
  have := logHeight_nonneg y
  have := discr_abs_le_lem_22 F
  positivity

end AbelianHeightsBoundsNs

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
