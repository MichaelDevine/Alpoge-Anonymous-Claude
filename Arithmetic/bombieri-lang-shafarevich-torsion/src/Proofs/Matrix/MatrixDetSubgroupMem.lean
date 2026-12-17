import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078.AuxNs2023

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem complex_deriv_mem_of_finset_lem_9 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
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

private theorem det_complex_of_matrix_lem_16 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (complex_deriv_mem_of_finset_lem_9 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem complex_deriv_of_matrix_lem_40 {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem complex_deriv_of_matrix_lem_7 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((det_complex_of_matrix_lem_16 hM).inv hd).mul (det_complex_of_matrix_lem_16 fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem complex_deriv_lem_151 (P Q : aux_sym_3628 g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : AuxNs459)
include hL

private theorem aux_sym_9938 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem aux_sym_10662 (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  have hm : aux_sym_345 (δ * γ).1 = aux_sym_345 δ.1 * aux_sym_345 γ.1 := by
    simpa [aux_sym_345] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem det_ne_zero_lem_41 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem aux_lem_296 (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    den (δ * γ).1 τ = den δ.1 (aux_sym_47 γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def aux_decl_446 (k : ℕ) (h : aux_sym_3628 g → ℂ) (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) : ℂ :=
  h (aux_sym_47 γ.1 τ) / (den γ.1 τ).det ^ k

section h_step_43510

variable (hL : AuxNs459) {k : ℕ} {h : aux_sym_3628 g → ℂ}
include hL

private theorem det_eq_lem_73 (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_decl_446 k h γ (aux_sym_47 δ.1 τ) = (den δ.1 τ).det ^ k * aux_decl_446 k h (γ * δ) τ := by
  have h₁ := det_ne_zero_lem_41 hL δ hτ
  have h₂ := det_ne_zero_lem_41 hL γ (aux_sym_9938 hL δ hτ)
  rw [aux_decl_446, aux_decl_446, aux_sym_10662 hL γ δ hτ, aux_lem_296 hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem eq_of_subgroup_lem_16 {Γ' : Subgroup (aux_sym_5458 g)} (hh : AuxNs2025 Γ' k h) {η : aux_sym_5458 g} (hη : η ∈ Γ')
    (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_decl_446 k h (η * γ) τ = aux_decl_446 k h γ τ := by
  have h₁ := det_ne_zero_lem_41 hL γ hτ
  have h₂ := det_ne_zero_lem_41 hL η (aux_sym_9938 hL γ hτ)
  rw [aux_decl_446, aux_decl_446, aux_sym_10662 hL η γ hτ, hh.inv η hη _ (aux_sym_9938 hL γ hτ), aux_lem_296 hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem aux_iff_lem_305 {γ : aux_sym_5458 g} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_decl_446 k h γ τ = 0 ↔ h (aux_sym_47 γ.1 τ) = 0 := by
  simp [aux_decl_446, det_ne_zero_lem_41 hL γ hτ]

private theorem complex_deriv_mem_of_subgroup_lem {Γ' : Subgroup (aux_sym_5458 g)} (hh : AuxNs2025 Γ' k h) (γ : aux_sym_5458 g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => aux_decl_446 k h γ (of τ))
      {τ | of τ ∈ aux_sym_5808 g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ aux_sym_5808 g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => det_ne_zero_lem_41 hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ aux_sym_5808 g} := fun i j => complex_deriv_lem_151 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => aux_sym_47 γ.1 (of τ) i j)
      {τ | of τ ∈ aux_sym_5808 g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact complex_deriv_of_matrix_lem_40 (fun a b => complex_deriv_lem_151 _ _ _ a b)
      (complex_deriv_of_matrix_lem_7 hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (aux_sym_47 γ.1 (of τ)))
      {τ | of τ ∈ aux_sym_5808 g} :=
    hh.holo.comp hact fun τ hτ => aux_sym_9938 hL γ hτ
  have aux_sym_5406 : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ aux_sym_5808 g} := (det_complex_of_matrix_lem_16 hden).pow k
  simp_rw [aux_decl_446, div_eq_mul_inv]
  exact hcomp.mul (aux_sym_5406.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem matrix_det_le_of_subgroup_lem {Γ' : Subgroup (aux_sym_5458 g)} (hh : AuxNs2025 Γ' k h) (γ γ₀ : aux_sym_5458 g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖aux_decl_446 k h γ (aux_sym_47 γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [aux_lem_296 hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, aux_sym_10662 hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (aux_sym_47 γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (det_ne_zero_lem_41 hL γ (aux_sym_9938 hL γ₀ hτ))) k
  rw [aux_decl_446, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end h_step_43510

end aux_sym_9078.AuxNs2023

open aux_sym_9078 aux_sym_9078.AuxNs2023 Complex in
theorem aux_sym_9078.AuxNs2023.aux_lem_11063 : aux_sym_9078.AuxNs459 → aux_sym_9078.auxDef_12942 := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → aux_sym_5458 g := fun q => ((Quotient.out q : Γ) : aux_sym_5458 g)⁻¹
  have key : ∀ (x : Γ) (τ : aux_sym_3628 g), τ ∈ aux_sym_5808 g →
      aux_decl_446 k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = aux_decl_446 k h (x : aux_sym_5458 g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have aux_sym_600 : ((η : Γ) : aux_sym_5458 g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact eq_of_subgroup_lem_16 hL hh aux_sym_600 _ hτ
  refine ⟨fun τ => ∏ q, aux_decl_446 k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact complex_deriv_mem_of_finset_lem_9 _ fun q _ => complex_deriv_mem_of_subgroup_lem hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, aux_decl_446 k h (rep q) (aux_sym_47 δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * aux_decl_446 k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [det_eq_lem_73 hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, aux_decl_446 k h (rep q) τ := by
          have h_step_3546 : ∏ q, aux_decl_446 k h (rep (d⁻¹ • q)) τ = ∏ q, aux_decl_446 k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, h_step_3546]
  · intro γ₀ c hc
    choose C hC using fun q => matrix_det_le_of_subgroup_lem hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖aux_decl_446 k h (rep q) (aux_sym_47 γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (aux_iff_lem_305 hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, aux_iff_lem_305 hL hτ]
      simpa using h₀
