import Proofs.Measure.MeasureComplexDeriv7
import Proofs.Measure.MeasureMvpolyComplex5

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f : Fin n → X → ℂ} {h u H : X → ℂ}

def AuxNs6069 (U : aux_sym_2191 X n) (h φ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (G : X → ℂ), U.AuxNs3221 G ∧ ∀ x ∈ U.Ω, h x ≠ 0 → G x = h x ^ N * φ x

private theorem AuxNs6069.aux_lem_13715 (hu : U.AuxNs3221 u) : AuxNs6069 U h u :=
  ⟨0, u, hu, fun x _ _ => by simp⟩

private theorem AuxNs6069.add {φ ψ : X → ℂ} (hh : U.AuxNs3221 h) (hφ : AuxNs6069 U h φ) (hψ : AuxNs6069 U h ψ) :
    AuxNs6069 U h fun x => φ x + ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, aux_lem_7519 (aux_lem_8303 (aux_lem_28605 hh N') hG) (aux_lem_8303 (aux_lem_28605 hh N) hG'),
    fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

private theorem AuxNs6069.mul {φ ψ : X → ℂ} (hφ : AuxNs6069 U h φ) (hψ : AuxNs6069 U h ψ) :
    AuxNs6069 U h fun x => φ x * ψ x := by
  obtain ⟨N, G, hG, e⟩ := hφ
  obtain ⟨N', G', hG', e'⟩ := hψ
  refine ⟨N + N', _, aux_lem_8303 hG hG', fun x hx h₀ => ?_⟩
  rw [e x hx h₀, e' x hx h₀]
  ring

theorem mvpoly_eval_of_complex_lem_17 (hf : ∀ i, U.AuxNs3221 (f i)) (hh : U.AuxNs3221 h) (Q : MvPolynomial (Fin n) ℂ) :
    AuxNs6069 U h fun x => MvPolynomial.eval (fun i => f i x / h x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using AuxNs6069.aux_lem_13715 (of_complex_lem_250 a)
  | add P Q hP hQ => simpa only [map_add] using hP.add hh hQ
  | mul_X P i hP =>
    have hi : AuxNs6069 U h fun x => f i x / h x := ⟨1, f i, hf i, fun x _ h₀ => by field_simp⟩
    simpa only [map_mul, MvPolynomial.eval_X] using hP.mul hi

theorem mvpoly_eval_of_poly_lem_5 (hf : ∀ i, U.AuxNs3221 (f i)) (hh : U.AuxNs3221 h) (hu : U.AuxNs3221 u)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    AuxNs6069 U h fun x => Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (u x) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hh hQ
  | monomial k P =>
    simpa only [Polynomial.eval₂_monomial] using
      (mvpoly_eval_of_complex_lem_17 hf hh P).mul (AuxNs6069.aux_lem_13715 (aux_lem_28605 hu k))

theorem mvpoly_complex_eq_zero_of_poly_lem_6 (Q : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ (C : ℝ) (M : ℕ), 0 < C ∧
    ∀ (a : AuxStruct22 n) (s : ℂ), Q.eval₂ (MvPolynomial.eval a) s = 0 →
      ‖MvPolynomial.eval a Q.leadingCoeff‖ * ‖s‖ ≤ C * (1 + aux_sym_1914 a) ^ M := by
  choose B hB b using fun k => norm_eval_le_of_complex_lem (Q.coeff k)
  refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), B k, ∑ k ∈ Finset.range (Q.natDegree + 1), (Q.coeff k).totalDegree,
    Finset.sum_pos (fun k _ => hB k) Finset.nonempty_range_add_one, fun a s hs => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range] at hs
  refine (norm_finset_le_of_complex_lem_5 (c := fun k => MvPolynomial.eval a (Q.coeff k)) hs).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => (b k a).trans (mul_le_mul_of_nonneg_left ?_ (hB k).le)
  exact pow_le_pow_right₀ (aux_le_lem_1620 a)
    (Finset.single_le_sum (f := fun k => (Q.coeff k).totalDegree) (fun _ _ => Nat.zero_le _) hk)

def auxDef_11617 (U : aux_sym_2191 X n) (H : X → ℂ) (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ) (t : AuxStruct22 n) (x : X) : Prop :=
  (∀ j, ‖MvPolynomial.eval t D‖ * ‖U.p x j‖ ≤ C * (1 + aux_sym_1914 t) ^ M) ∧
    ‖MvPolynomial.eval t D‖ * ‖(MvPolynomial.eval (U.p x) U.Δ)⁻¹‖ ≤ C * (1 + aux_sym_1914 t) ^ M ∧
      ‖MvPolynomial.eval t D‖ * ‖(H x)⁻¹‖ ≤ C * (1 + aux_sym_1914 t) ^ M

omit [TopologicalSpace X] in
private theorem mvpoly_complex_ne_zero_lem_14 {ι : Type} [Fintype ι] {S : Set X} {t : X → AuxStruct22 n} {v : ι → X → ℂ}
    (aux_sym_6589 : ∀ i, ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ S,
      ‖MvPolynomial.eval (t x) P‖ * ‖v i x‖ ≤ C * (1 + aux_sym_1914 (t x)) ^ M) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ S, ∀ i,
      ‖MvPolynomial.eval (t x) D‖ * ‖v i x‖ ≤ C * (1 + aux_sym_1914 (t x)) ^ M := by
  classical
  choose P C M hP hC b using aux_sym_6589
  choose B hB b' using fun i => norm_eval_le_of_complex_lem (∏ j ∈ Finset.univ.erase i, P j)
  refine ⟨∏ i, P i, ∑ i, B i * C i, ∑ i, ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i),
    Finset.prod_ne_zero_iff.2 fun i _ => hP i, fun x hx i => ?_⟩
  have h₁ := aux_le_lem_1620 (t x)
  have hBi := (hB i).le
  have hpos : ∀ j ∈ Finset.univ, 0 ≤ B j * C j := fun j _ => (mul_pos (hB j) (hC j)).le
  calc _ = ‖MvPolynomial.eval (t x) (∏ j ∈ Finset.univ.erase i, P j)‖ *
        (‖MvPolynomial.eval (t x) (P i)‖ * ‖v i x‖) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, norm_mul]; ring
    _ ≤ B i * (1 + aux_sym_1914 (t x)) ^ (∏ j ∈ Finset.univ.erase i, P j).totalDegree * (C i * (1 + aux_sym_1914 (t x)) ^ M i) :=
        mul_le_mul (b' i _) (b i x hx) (by positivity) (by positivity)
    _ = B i * C i * (1 + aux_sym_1914 (t x)) ^ ((∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i) := by ring
    _ ≤ _ := mul_le_mul (Finset.single_le_sum hpos (Finset.mem_univ i)) (pow_le_pow_right₀ h₁
        (Finset.single_le_sum (f := fun i => (∏ j ∈ Finset.univ.erase i, P j).totalDegree + M i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg hpos)

private theorem norm_lem_19 (al : aux_sym_335) (hU : U.auxDef_10289) (hf : ∀ i, U.AuxNs3221 (f i)) (hh : U.AuxNs3221 h)
    (hi : U.Indep f h) {g g' : X → ℂ} (hg : U.AuxNs3221 g) (hg' : U.AuxNs3221 g') (g₀ : ∃ x ∈ U.Ω, g' x ≠ 0) :
    ∃ (P : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), P ≠ 0 ∧ 0 < C ∧ ∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 →
      ‖MvPolynomial.eval (fun i => f i x / h x) P‖ * ‖g x / g' x‖ ≤ C * (1 + aux_sym_1914 fun i => f i x / h x) ^ M := by
  obtain ⟨Q, hQ, x₀, -, -, -, hQ'⟩ := (al n X U h hU hh).2 f g g' hf hi hg hg' g₀
  obtain ⟨C, M, hC, b⟩ := mvpoly_complex_eq_zero_of_poly_lem_6 Q
  refine ⟨Q.leadingCoeff, C, M, Polynomial.leadingCoeff_ne_zero.2 ?_, hC,
    fun x hx h₀ h₁ => b _ _ (hQ x hx h₀ h₁)⟩
  rintro rfl
  simp at hQ'

theorem mvpoly_complex_ne_zero_lem_28 (al : aux_sym_335) (hU : U.auxDef_10289) (hf : ∀ i, U.AuxNs3221 (f i)) (hh : U.AuxNs3221 h)
    (hi : U.Indep f h) (hH : U.AuxNs3221 H) (H₀ : ∃ x ∈ U.Ω, H x ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (C : ℝ) (M : ℕ), D ≠ 0 ∧ ∀ x ∈ U.Ω, h x ≠ 0 → H x ≠ 0 →
      auxDef_11617 U H D C M (fun i => f i x / h x) x := by
  have one : ∃ x ∈ U.Ω, (1 : ℂ) ≠ 0 := hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩
  obtain ⟨D, C, M, hD, b⟩ := mvpoly_complex_ne_zero_lem_14 (S := {x ∈ U.Ω | h x ≠ 0 ∧ H x ≠ 0}) (t := fun x i => f i x / h x)
    (v := Sum.elim (fun j x => U.p x j)
      (fun c : Bool => cond c (fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹) fun x => (H x)⁻¹)) (by
      rintro (j | _ | _)
      · obtain ⟨P, C, M, hP, hC, b⟩ := norm_lem_19 al hU hf hh hi (mvpoly_eval_of_complex_lem_5 (.X j)) (of_complex_lem_250 1) one
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 one_ne_zero⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := norm_lem_19 al hU hf hh hi (of_complex_lem_250 1) hH H₀
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 hx.2.2⟩
      · obtain ⟨P, C, M, hP, hC, b⟩ := norm_lem_19 al hU hf hh hi (of_complex_lem_250 1) (mvpoly_eval_of_complex_lem_5 U.Δ)
          (hU.2.nonempty.imp fun x hx => ⟨hx, hU.1.2.1 x hx⟩)
        exact ⟨P, C, M, hP, hC, fun x hx => by simpa using b x hx.1 hx.2.1 (hU.1.2.1 x hx.1)⟩)
  exact ⟨D, C, M, hD, fun x hx h₀ h₁ => ⟨fun j => b x ⟨hx, h₀, h₁⟩ (.inl j), b x ⟨hx, h₀, h₁⟩ (.inr true),
    b x ⟨hx, h₀, h₁⟩ (.inr false)⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
