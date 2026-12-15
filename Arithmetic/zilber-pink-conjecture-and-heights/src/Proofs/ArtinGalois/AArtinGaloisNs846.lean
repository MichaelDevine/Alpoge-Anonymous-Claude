import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.A

open Filter Topology MvPolynomial

variable {C : IntermediateField ℚ ℂ} {ι : Type}

inductive ArtinGaloisNs846 (C : IntermediateField ℚ ℂ) {ι : Type} (f : ι → ℂ → ℂ) : (ℂ → ℂ) → Prop
  | const (c : C) : ArtinGaloisNs846 C f fun _ => (c : ℂ)
  | gen (i : ι) : ArtinGaloisNs846 C f (f i)
  | add {g h : ℂ → ℂ} : ArtinGaloisNs846 C f g → ArtinGaloisNs846 C f h → ArtinGaloisNs846 C f fun s => g s + h s
  | mul {g h : ℂ → ℂ} : ArtinGaloisNs846 C f g → ArtinGaloisNs846 C f h → ArtinGaloisNs846 C f fun s => g s * h s
  | inv {g : ℂ → ℂ} : ArtinGaloisNs846 C f g → g 0 ≠ 0 → ArtinGaloisNs846 C f fun s => (g s)⁻¹
  | congr {g h : ℂ → ℂ} : ArtinGaloisNs846 C f g → g =ᶠ[𝓝 0] h → ArtinGaloisNs846 C f h

theorem ArtinGaloisNs846.mvpoly_poly_eq_lem_14 {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ArtinGaloisNs846 C f g) : ArtinGaloisNs846 C f fun s => -g s :=
  ((ArtinGaloisNs846.const (-1)).mul h).congr (Eventually.of_forall fun s => by simp)

theorem ArtinGaloisNs846.core_arithmetic_prop_lem_12 {f : ι → ℂ → ℂ} {g h : ℂ → ℂ} (hg : ArtinGaloisNs846 C f g) (hh : ArtinGaloisNs846 C f h) : ArtinGaloisNs846 C f fun s => g s - h s :=
  (hg.add hh.mvpoly_poly_eq_lem_14).congr (Eventually.of_forall fun s => by simp [sub_eq_add_neg])

theorem ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 {f : ι → ℂ → ℂ} (n : ℕ) : ArtinGaloisNs846 C f fun _ => (n : ℂ) :=
  (ArtinGaloisNs846.const (n : C)).congr (Eventually.of_forall fun s => by simp)

theorem ArtinGaloisNs846.pow {f : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ArtinGaloisNs846 C f g) (n : ℕ) : ArtinGaloisNs846 C f fun s => g s ^ n := by
  induction n with
  | zero => exact (ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 1).congr (Eventually.of_forall fun s => by simp)
  | succ n ih => exact (ih.mul h).congr (Eventually.of_forall fun s => by simp [pow_succ])

theorem ArtinGaloisNs846.aeval {κ : Type} {f : ι → ℂ → ℂ} {g : κ → ℂ → ℂ} (hg : ∀ k, ArtinGaloisNs846 C f (g k)) (H : MvPolynomial κ C) :
    ArtinGaloisNs846 C f fun s => aeval (fun k => g k s) H := by
  induction H using MvPolynomial.induction_on with
  | C c => exact (ArtinGaloisNs846.const c).congr (Eventually.of_forall fun s => by simp)
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun s => by simp)
  | mul_X p k hp => exact (hp.mul (hg k)).congr (Eventually.of_forall fun s => by simp)

theorem ArtinGaloisNs846.matrix_linear_eq_lem_6810 {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) 0) {g : ℂ → ℂ} (h : ArtinGaloisNs846 C f g) :
    AnalyticAt ℂ g 0 := by
  induction h with
  | const c => exact analyticAt_const
  | gen i => exact hf i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h0 a => exact a.inv h0
  | congr _ e a => exact a.congr e

theorem ArtinGaloisNs846.matrix_linear_eq_lem_192 (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ ArtinGaloisNs846 C f (deriv (f i))) {g : ℂ → ℂ}
    (h : ArtinGaloisNs846 C f g) : D (g 0) = deriv g 0 ∧ ArtinGaloisNs846 C f (deriv g) := by
  have matrix_linear_eq_lem_6810 : ∀ {g : ℂ → ℂ}, ArtinGaloisNs846 C f g → ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ g s := fun h =>
    (h.matrix_linear_eq_lem_6810 fun i => (hf i).1).eventually_analyticAt.mono fun _ hs => hs.differentiableAt
  induction h with
  | const c =>
    refine ⟨by simpa using D.map_algebraMap c, (ArtinGaloisNs846.const 0).congr (Eventually.of_forall fun s => by simp)⟩
  | gen i => exact (hf i).2
  | @add g h hg hh a b =>
    have e : (fun s => deriv g s + deriv h s) =ᶠ[𝓝 0] deriv fun s => g s + h s := by
      filter_upwards [matrix_linear_eq_lem_6810 hg, matrix_linear_eq_lem_6810 hh] with s h1 h2 using (deriv_fun_add h1 h2).symm
    exact ⟨by rw [← e.self_of_nhds, map_add, a.1, b.1], (a.2.add b.2).congr e⟩
  | @mul g h hg hh a b =>
    have e : (fun s => deriv g s * h s + g s * deriv h s) =ᶠ[𝓝 0] deriv fun s => g s * h s := by
      filter_upwards [matrix_linear_eq_lem_6810 hg, matrix_linear_eq_lem_6810 hh] with s h1 h2 using (deriv_fun_mul h1 h2).symm
    refine ⟨?_, ((a.2.mul hh).add (hg.mul b.2)).congr e⟩
    rw [← e.self_of_nhds, D.leibniz, a.1, b.1]
    simp only [smul_eq_mul]
    ring
  | @inv g hg h0 a =>
    have e : (fun s => -deriv g s * ((g s)⁻¹ * (g s)⁻¹)) =ᶠ[𝓝 0] deriv fun s => (g s)⁻¹ := by
      filter_upwards [matrix_linear_eq_lem_6810 hg, (hg.matrix_linear_eq_lem_6810 fun i => (hf i).1).continuousAt.eventually_ne h0] with s h1 h2
      rw [deriv_fun_inv'' h1 h2]
      field_simp
    refine ⟨?_, (a.2.mvpoly_poly_eq_lem_14.mul ((hg.inv h0).mul (hg.inv h0))).congr e⟩
    rw [← e.self_of_nhds, D.leibniz_inv, a.1]
    simp only [smul_eq_mul]
    ring
  | @congr g h _ e a => exact ⟨by rw [← e.self_of_nhds, a.1, e.deriv_eq], a.2.congr e.deriv⟩

theorem ArtinGaloisNs846.mvpoly_poly_eq_lem_20 (D : Derivation C ℂ ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) 0 ∧ D (f i 0) = deriv (f i) 0 ∧ ArtinGaloisNs846 C f (deriv (f i))) {g : ℂ → ℂ}
    (h : ArtinGaloisNs846 C f g) (h0 : g 0 = 0) : ∀ᶠ s in 𝓝 (0 : ℂ), g s = 0 := by
  have key : ∀ n : ℕ, ∀ g : ℂ → ℂ, ArtinGaloisNs846 C f g → g 0 = 0 → (n : ℕ∞) ≤ analyticOrderAt g 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => by simp
    | succ n ih =>
      intro g h h0
      obtain ⟨h1, h2⟩ := h.matrix_linear_eq_lem_192 D hf
      have h3 := (h.matrix_linear_eq_lem_6810 fun i => (hf i).1).analyticOrderAt_deriv_add_one
      simp only [h0, sub_zero] at h3
      rw [← h3, Nat.cast_succ]
      exact add_le_add (ih _ h2 (by rw [← h1, h0, map_zero])) le_rfl
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n g h h0)

end ArtinGaloisNs1714.A

namespace ArtinGaloisNs1714

open Filter Topology MvPolynomial ArtinGaloisNs1714.A

theorem artin_galois_eq_lem_3858 : IsSumIffPred26 := by
  intro C D ι f A B h H h0
  refine ArtinGaloisNs846.mvpoly_poly_eq_lem_20 D (f := f) (fun i => ⟨(h i).1, (h i).2.2.1, ?_⟩) (ArtinGaloisNs846.aeval ArtinGaloisNs846.gen H) h0
  have hB := ArtinGaloisNs846.aeval (C := C) (f := f) ArtinGaloisNs846.gen (B i)
  refine ((ArtinGaloisNs846.aeval ArtinGaloisNs846.gen (A i)).mul (hB.inv (h i).2.1)).congr ?_
  filter_upwards [(h i).2.2.2, (hB.matrix_linear_eq_lem_6810 fun i => (h i).1).continuousAt.eventually_ne (h i).2.1] with s h1 h2
  rw [← h1, mul_inv_cancel_right₀ h2]

end ArtinGaloisNs1714
