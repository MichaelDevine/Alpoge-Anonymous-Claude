import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixDetTrace7
import Proofs.Matrix.MatrixComplexFinsetEq9
import Proofs.Matrix.MatrixTraceSubmoduleEq2
import Proofs.Matrix.MatrixSubmoduleComplex6
import Proofs.Matrix.MatrixTraceSubmoduleEqZero

set_option autoImplicit false
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma aux_eq_lem_8692 (M : AuxNs196 g ℤ) : toR (aux_sym_345 M) = matrixDef_73 M := by
  ext i j; simp [toR, aux_sym_345, matrixDef_73]

private lemma aux_eq_lem_13430 (A B : AuxNs196 g ℤ) : matrixDef_73 (A * B) = matrixDef_73 A * matrixDef_73 B := by
  ext i j; simp [matrixDef_73, Matrix.mul_apply]

private lemma aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  ext i j; simp [aux_sym_345, Matrix.mul_apply]

private lemma aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma aux_eq_lem_6803 : matrixDef_73 (1 : AuxNs196 g ℤ) = 1 := by
  ext i j; simp [matrixDef_73, Matrix.one_apply]

private lemma aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := by
  ext i j; simp [aux_sym_345, Matrix.one_apply]

private lemma aux_eq_lem_8325 (A : AuxNs196 g ℤ) : matrixDef_73 Aᵀ = (matrixDef_73 A)ᵀ := by
  ext i j; simp [matrixDef_73]

private lemma aux_eq_lem_6949 : matrixDef_73 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [matrixDef_73, Matrix.J, Matrix.one_apply]

private lemma aux_eq_lem_14113 (γ : aux_sym_5458 g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma aux_eq_lem_1484 (γ : aux_sym_5458 g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma aux_lt_lem_75 (q : AuxNs196 g ℚ) : ∃ (d : ℕ) (z : AuxNs196 g ℤ), 0 < d ∧ aux_sym_345 z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [aux_sym_345, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma aux_lem_21216 (𝔷 : Lie g) : ∃ F₀ : Finset (AuxNs196 g ℤ), (∀ z ∈ F₀, matrixDef_73 z ∈ aux_sym_4713 𝔷) ∧
    aux_sym_4713 𝔷 ≤ Submodule.span ℝ (matrixDef_73 '' (F₀ : Set (AuxNs196 g ℤ))) := by
  classical
  let S : Set (AuxNs196 g ℤ) := {z | aux_sym_345 z ∈ 𝔷}
  have hle : aux_sym_4713 𝔷 ≤ Submodule.span ℝ (matrixDef_73 '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := aux_lt_lem_75 q
    have h_step_3067 : z ∈ S := by
      show aux_sym_345 z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : matrixDef_73 z = (d : ℝ) • toR q := by
      rw [← aux_eq_lem_8692, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • matrixDef_73 z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, h_step_3067, rfl⟩)
  have hfg : (Submodule.span ℝ (matrixDef_73 '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', h_step_48698, h_step_30306⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, h_step_2744, h_step_50690⟩ := Finset.subset_set_image_iff.1 h_step_48698
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← aux_eq_lem_8692]; exact Submodule.subset_span ⟨aux_sym_345 z, h_step_2744 hz, rfl⟩
  · rw [← Finset.coe_image, h_step_50690, ← h_step_30306]; exact hle


private lemma aux_eq_lem_10237 (γ : aux_sym_5458 g) :
    J (Fin g) ℝ * matrixDef_73 γ.1 = (matrixDef_73 (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (matrixDef_73 γ.1)ᵀ * J (Fin g) ℝ * matrixDef_73 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixDef_73 hT
    simpa only [aux_eq_lem_13430, aux_eq_lem_8325, aux_eq_lem_6949] using this
  have hGH : matrixDef_73 γ.1 * matrixDef_73 (γ⁻¹).1 = 1 := by rw [← aux_eq_lem_13430, aux_eq_lem_14113, aux_eq_lem_6803]
  calc J (Fin g) ℝ * matrixDef_73 γ.1 = (matrixDef_73 γ.1 * matrixDef_73 (γ⁻¹).1)ᵀ * J (Fin g) ℝ * matrixDef_73 γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (matrixDef_73 (γ⁻¹).1)ᵀ * ((matrixDef_73 γ.1)ᵀ * J (Fin g) ℝ * matrixDef_73 γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma aux_eq_lem_3708 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_822 (aux_sym_47 γ.1 τ) = matrixDef_73 γ.1 * aux_sym_822 τ * matrixDef_73 (γ⁻¹).1 ∧
      aux_sym_9137 (aux_sym_47 γ.1 τ) = (matrixDef_73 (γ⁻¹).1)ᵀ * aux_sym_9137 τ * matrixDef_73 (γ⁻¹).1 := by
  obtain ⟨hact, aux_sym_2720, -, hQ⟩ := aux_lem_15994 g
  have hα := (aux_sym_2720 γ).1
  have hcx : aux_sym_822 (aux_sym_47 γ.1 τ) = matrixDef_73 γ.1 * aux_sym_822 τ * matrixDef_73 (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, aux_eq_lem_8692,
      Matrix.inv_eq_right_inv (by rw [← aux_eq_lem_13430, aux_eq_lem_14113, aux_eq_lem_6803])]
  refine ⟨hcx, ?_⟩
  rw [aux_sym_9137, aux_sym_9137, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_eq_lem_10237]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma trace_lem (G H Q Z : AuxNs196 g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : AuxNs196 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h_step_6764 : ∀ X : AuxNs196 g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', h_step_6764]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma aux_eq_lem_2560 (G H Q Z : AuxNs196 g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : AuxNs196 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem aux_lem_23447 : auxDef_3095 := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have h_step_13602 : τ₀ ∈ aux_sym_5808 g := hN.1
  obtain ⟨-, -, ⟨N, h_step_6393⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := aux_lem_3471 g 𝔩 τ₀ hN
  obtain ⟨-, -, -, h_step_20334, -⟩ := aux_lem_29848 g
  obtain ⟨𝔷, -, h_step_1529⟩ := h_step_20334 (𝔩 : Set (AuxNs196 g ℚ))
  obtain ⟨F₀, h_step_43437, h_step_37227⟩ := aux_lem_21216 𝔷
  have h_step_17211 : ∀ B ∈ 𝔩, toR B ∈ aux_sym_4713 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have h_step_53513 : ∀ Y : AuxNs196 g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (AuxNs196 g ℤ))) → ℝ, ∑ i, b i • matrixDef_73 i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (h_step_37227 ((h_step_1529 Y).2 hY))
  have h_step_49296 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, matrixDef_73 z * toR B = toR B * matrixDef_73 z := fun z hz =>
    (h_step_1529 _).1 (h_step_43437 z hz)
  obtain ⟨a, ha⟩ := h_step_53513 (aux_sym_822 τ₀ - A₀) fun B hB => (hcomm _ (h_step_17211 B hB)).1
  let adj : AuxNs196 g ℤ → AuxNs196 g ℝ := fun z => (aux_sym_9137 τ₀)⁻¹ * (matrixDef_73 z)ᵀ * aux_sym_9137 τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(matrixDef_73 z * adj z).trace|
  have hν : 0 < ν := by positivity
  have h_step_29184 : ∀ z ∈ F₀, (matrixDef_73 z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(matrixDef_73 z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', aux_sym_2784⟩ := aux_lem_11003 g c hc
  obtain ⟨C, hC⟩ := aux_lem_3321 (aux_sym_6975 g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (AuxNs196 g ℤ))) → AuxNs196 g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : aux_sym_6975 g => Set.pi Set.univ fun _ : aux_sym_6975 g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let aux_sym_7879 : ((↑(F₀ : Set (AuxNs196 g ℤ))) → AuxNs196 g ℤ) → AuxNs196 g ℝ := fun e => ∑ i, a i • matrixDef_73 (e i)
  let aux_sym_1443 : Lie g × AuxNs196 g ℝ → Set (aux_sym_3628 g) := fun p => {σ ∈ aux_sym_5808 g | aux_sym_822 σ - p.2 ∈ aux_sym_4713 p.1}
  refine (((aux_lem_8335 g c N hc).prod (hE.image aux_sym_7879)).image aux_sym_1443).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, h_step_49954, rfl⟩, hσ⟩
  have hτ : τ ∈ aux_sym_5808 g := h_step_49954.1
  obtain ⟨hact, aux_sym_2720, -, -⟩ := aux_lem_15994 g
  have hα : aux_sym_345 γ.1 ∈ symplecticGroup (Fin g) ℚ := (aux_sym_2720 γ).1
  have hGH : matrixDef_73 γ.1 * matrixDef_73 (γ⁻¹).1 = 1 := by rw [← aux_eq_lem_13430, aux_eq_lem_14113, aux_eq_lem_6803]
  have hHG : matrixDef_73 (γ⁻¹).1 * matrixDef_73 γ.1 = 1 := by rw [← aux_eq_lem_13430, aux_eq_lem_1484, aux_eq_lem_6803]
  have h_step_33503 : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← aux_sym_2869, aux_eq_lem_14113, aux_eq_lem_9282])
  obtain ⟨h_step_41542, -, h_step_48487⟩ := aux_lem_27086 g (aux_sym_345 γ.1) hα
  obtain ⟨h_step_24355, h_step_16956⟩ := h_step_41542 𝔩
  obtain ⟨-, h_step_31572, h_step_45671⟩ := h_step_48487 𝔩 h_step_24355 h_step_16956
  have hconj : ∀ Y ∈ aux_sym_4713 𝔩, matrixDef_73 γ.1 * Y * matrixDef_73 (γ⁻¹).1 ∈ aux_sym_4713 h_step_24355 := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : aux_sym_345 γ.1 * B * (aux_sym_345 γ.1)⁻¹ ∈ h_step_24355 := (h_step_16956 B).1 hB
      have h2 : toR (aux_sym_345 γ.1 * B * (aux_sym_345 γ.1)⁻¹) = matrixDef_73 γ.1 * toR B * matrixDef_73 (γ⁻¹).1 := by
        rw [aux_eq_lem_4133, aux_eq_lem_4133, h_step_33503, aux_eq_lem_8692, aux_eq_lem_8692]
      show matrixDef_73 γ.1 * toR B * matrixDef_73 (γ⁻¹).1 ∈ aux_sym_4713 h_step_24355
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have h_step_47507 : aux_sym_5787 𝔩 τ := ((aux_lem_17283 g 𝔩 τ₀ hN).2.1 τ h_step_49954).1
  obtain ⟨-, h_step_47587⟩ := aux_eq_lem_3708 γ τ hτ
  have aux_sym_6395 : (aux_sym_9137 τ).det = 1 := ((aux_lem_18853 g).1 τ hτ).2.2.2.1
  have h_step_32657 : (aux_sym_9137 τ)⁻¹ * aux_sym_9137 τ = 1 := Matrix.nonsing_inv_mul _ (by rw [aux_sym_6395]; exact isUnit_one)
  have h_step_9236 : (aux_sym_9137 (aux_sym_47 γ.1 τ))⁻¹ = matrixDef_73 γ.1 * (aux_sym_9137 τ)⁻¹ * (matrixDef_73 γ.1)ᵀ := by
    rw [h_step_47587]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (matrixDef_73 γ.1)ᵀ * (matrixDef_73 (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matrixDef_73 γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (aux_sym_9137 τ)⁻¹, h_step_32657,
      Matrix.one_mul, hGH]
  have aux_sym_5782 : ∀ i : (↑(F₀ : Set (AuxNs196 g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (aux_sym_9137 τ)⁻¹ * (matrixDef_73 i.1)ᵀ * aux_sym_9137 τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := aux_lem_7926 g 𝔩 τ₀ (matrixDef_73 i.1) hN (h_step_49296 i.1 i.2)
      exact ⟨h1, h2 τ h_step_49954⟩
  let 𝒜 : Set (AuxNs196 g ℤ) := Set.range fun i : (↑(F₀ : Set (AuxNs196 g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have h_step_28029 : ∀ z : AuxNs196 g ℤ, matrixDef_73 (γ.1 * z * (γ⁻¹).1) = matrixDef_73 γ.1 * matrixDef_73 z * matrixDef_73 (γ⁻¹).1 :=
    fun z => by rw [aux_eq_lem_13430, aux_eq_lem_13430]
  have aux_sym_6778 : ∀ A ∈ 𝒜, ((matrixDef_73 A)ᵀ * aux_sym_9137 (aux_sym_47 γ.1 τ) * matrixDef_73 A * (aux_sym_9137 (aux_sym_47 γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [h_step_9236, h_step_47587, h_step_28029, trace_lem _ _ _ _ hHG, (aux_sym_5782 i).2]
    exact h_step_29184 i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (aux_sym_9137 (aux_sym_47 γ.1 τ))⁻¹ * (matrixDef_73 A)ᵀ * aux_sym_9137 (aux_sym_47 γ.1 τ) ∈
      Submodule.span ℝ (matrixDef_73 '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [h_step_9236, h_step_47587, h_step_28029, aux_eq_lem_2560 _ _ _ _ hHG, (aux_sym_5782 i).2]
    obtain ⟨b, hb⟩ := h_step_53513 (adj i.1) (aux_sym_5782 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← h_step_28029]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(h_step_24355, aux_sym_7879 fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨h_step_31572 γ rfl N h_step_6393, aux_sym_47 γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (h_step_45671 τ hτ).1 h_step_47507
  · intro i _ p q
    have aux_sym_7917 := hC (aux_sym_9137 (aux_sym_47 γ.1 τ)) _ ν 𝒜 (aux_sym_2784 _ hσ).1 hν aux_sym_6778 _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (aux_sym_7917.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : aux_sym_7879 (fun i => γ.1 * i.1 * (γ⁻¹).1) = matrixDef_73 γ.1 * (aux_sym_822 τ₀ - A₀) * matrixDef_73 (γ⁻¹).1 := by
      simp only [aux_sym_7879, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h_step_28029]
    have h_step_5657 : aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ₀ = aux_sym_179 h_step_24355 (complexDef_601 (aux_sym_345 γ.1) τ₀) := by
      rw [← (h_step_45671 τ₀ h_step_13602).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨h_step_29041, -⟩ := aux_eq_lem_3708 γ τ₀ h_step_13602
    have h_step_7416 : aux_sym_822 (complexDef_601 (aux_sym_345 γ.1) τ₀) = matrixDef_73 γ.1 * aux_sym_822 τ₀ * matrixDef_73 (γ⁻¹).1 := by
      rw [← hact]; exact h_step_29041
    have hA' := hconj A₀ hA₀
    rw [h_step_5657]
    ext σ'
    simp only [aux_sym_1443, aux_sym_179, Set.mem_ofPred_eq, hW, h_step_7416]
    have hsplit : aux_sym_822 σ' - matrixDef_73 γ.1 * (aux_sym_822 τ₀ - A₀) * matrixDef_73 (γ⁻¹).1 =
        (aux_sym_822 σ' - matrixDef_73 γ.1 * aux_sym_822 τ₀ * matrixDef_73 (γ⁻¹).1) + matrixDef_73 γ.1 * A₀ * matrixDef_73 (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (aux_sym_4713 h_step_24355).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (aux_sym_4713 h_step_24355).add_mem h2 hA'⟩

end aux_sym_9078
