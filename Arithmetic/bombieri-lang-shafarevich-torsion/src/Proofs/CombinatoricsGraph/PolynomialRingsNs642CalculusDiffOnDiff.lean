import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section

namespace MatrixLinearNs2372.PolynomialRingsNs642

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem diff_on_diff_prod_mem_lem_4 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem diff_on_diff_det_eq_lem {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (diff_on_diff_prod_mem_lem_4 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem diff_on_diff_eq_lem_52 {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem diff_on_diff_eq_lem_12 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((diff_on_diff_det_eq_lem hM).inv hd).mul (diff_on_diff_det_eq_lem fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem diff_on_diff_eq_lem_32 (P Q : ArtinGaloisNs1088 g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : ArtinGaloisNs94)
include hL

private theorem polynomial_rings_mem_lem_578 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem core_arithmetic_eq_lem_24950 (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  have hm : combinatoricsGraphDef_32 (δ * γ).1 = combinatoricsGraphDef_32 δ.1 * combinatoricsGraphDef_32 γ.1 := by
    simpa [combinatoricsGraphDef_32] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem det_ne_zero_lem_134 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem combinatorics_graph_eq_lem_24 (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    den (δ * γ).1 τ = den δ.1 (arithmeticAction γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def detDef (k : ℕ) (h : ArtinGaloisNs1088 g → ℂ) (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) : ℂ :=
  h (arithmeticAction γ.1 τ) / (den γ.1 τ).det ^ k

section h_step_hyp_49184

variable (hL : ArtinGaloisNs94) {k : ℕ} {h : ArtinGaloisNs1088 g → ℂ}
include hL

private theorem det_eq_lem_340 (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    detDef k h γ (arithmeticAction δ.1 τ) = (den δ.1 τ).det ^ k * detDef k h (γ * δ) τ := by
  have h₁ := det_ne_zero_lem_134 hL δ hτ
  have h₂ := det_ne_zero_lem_134 hL γ (polynomial_rings_mem_lem_578 hL δ hτ)
  rw [detDef, detDef, core_arithmetic_eq_lem_24950 hL γ δ hτ, combinatorics_graph_eq_lem_24 hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem combinatorics_graph_eq_lem_2076 {Γ' : Subgroup (IsMultiplicativeSpectrumPoint g)} (hh : IsForm Γ' k h) {η : IsMultiplicativeSpectrumPoint g} (hη : η ∈ Γ')
    (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : detDef k h (η * γ) τ = detDef k h γ τ := by
  have h₁ := det_ne_zero_lem_134 hL γ hτ
  have h₂ := det_ne_zero_lem_134 hL η (polynomial_rings_mem_lem_578 hL γ hτ)
  rw [detDef, detDef, core_arithmetic_eq_lem_24950 hL η γ hτ, hh.inv η hη _ (polynomial_rings_mem_lem_578 hL γ hτ), combinatorics_graph_eq_lem_24 hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem combinatorics_graph_iff_lem_68 {γ : IsMultiplicativeSpectrumPoint g} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    detDef k h γ τ = 0 ↔ h (arithmeticAction γ.1 τ) = 0 := by
  simp [detDef, det_ne_zero_lem_134 hL γ hτ]

private theorem diff_on_diff_abs_mem_lem {Γ' : Subgroup (IsMultiplicativeSpectrumPoint g)} (hh : IsForm Γ' k h) (γ : IsMultiplicativeSpectrumPoint g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => detDef k h γ (of τ))
      {τ | of τ ∈ absDef_314 g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ absDef_314 g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => det_ne_zero_lem_134 hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ absDef_314 g} := fun i j => diff_on_diff_eq_lem_32 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => arithmeticAction γ.1 (of τ) i j)
      {τ | of τ ∈ absDef_314 g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact diff_on_diff_eq_lem_52 (fun a b => diff_on_diff_eq_lem_32 _ _ _ a b)
      (diff_on_diff_eq_lem_12 hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (arithmeticAction γ.1 (of τ)))
      {τ | of τ ∈ absDef_314 g} :=
    hh.holo.comp hact fun τ hτ => polynomial_rings_mem_lem_578 hL γ hτ
  have deriv_coeff_nat_deg_le_lem_6 : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ absDef_314 g} := (diff_on_diff_det_eq_lem hden).pow k
  simp_rw [detDef, div_eq_mul_inv]
  exact hcomp.mul (deriv_coeff_nat_deg_le_lem_6.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem matrix_det_norm_le_lem_8 {Γ' : Subgroup (IsMultiplicativeSpectrumPoint g)} (hh : IsForm Γ' k h) (γ γ₀ : IsMultiplicativeSpectrumPoint g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ absDef_314 g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖detDef k h γ (arithmeticAction γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [combinatorics_graph_eq_lem_24 hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, core_arithmetic_eq_lem_24950 hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (arithmeticAction γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (det_ne_zero_lem_134 hL γ (polynomial_rings_mem_lem_578 hL γ₀ hτ))) k
  rw [detDef, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end h_step_hyp_49184

end MatrixLinearNs2372.PolynomialRingsNs642

open MatrixLinearNs2372 MatrixLinearNs2372.PolynomialRingsNs642 Complex in
theorem MatrixLinearNs2372.PolynomialRingsNs642.combinatorics_graph_eq_lem_2002 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.IsMatrixLinearIffPred134 := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → IsMultiplicativeSpectrumPoint g := fun q => ((Quotient.out q : Γ) : IsMultiplicativeSpectrumPoint g)⁻¹
  have key : ∀ (x : Γ) (τ : ArtinGaloisNs1088 g), τ ∈ absDef_314 g →
      detDef k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = detDef k h (x : IsMultiplicativeSpectrumPoint g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have val_fld_128 : ((η : Γ) : IsMultiplicativeSpectrumPoint g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact combinatorics_graph_eq_lem_2076 hL hh val_fld_128 _ hτ
  refine ⟨fun τ => ∏ q, detDef k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact diff_on_diff_prod_mem_lem_4 _ fun q _ => diff_on_diff_abs_mem_lem hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, detDef k h (rep q) (arithmeticAction δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * detDef k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [det_eq_lem_340 hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, detDef k h (rep q) τ := by
          have h_step_hyp_4030 : ∏ q, detDef k h (rep (d⁻¹ • q)) τ = ∏ q, detDef k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, h_step_hyp_4030]
  · intro γ₀ c hc
    choose C hC using fun q => matrix_det_norm_le_lem_8 hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖detDef k h (rep q) (arithmeticAction γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (combinatorics_graph_iff_lem_68 hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, combinatorics_graph_iff_lem_68 hL hτ]
      simpa using h₀
