import Mathlib
import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.MvPolynomial.MvpolyMatrixFinrank21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68

abbrev auxDef_3457 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) : AuxStruct54 := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem aux_eq_lem_7892 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) : (auxDef_3457 D y hy).X = D.X := by
  show connectedComponentIn (aux_sym_8060 D.L) y = connectedComponentIn (aux_sym_8060 D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem of_complex_lem_621 (D : AuxStruct54) (f g : aux_sym_3583 D.n ℝ → ℂ) (hf : D.aux_sym_8435 f) (hg : D.aux_sym_8435 g) :
    D.aux_sym_8435 (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, h_step_13064⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, h_step_13064 y hy]⟩

theorem of_complex_lem_12 (D : AuxStruct54) (f : aux_sym_3583 D.n ℝ → ℂ) (hf : D.aux_sym_8435 f) (k : ℕ) : D.aux_sym_8435 (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem aux_eq_lem_2114 {n : ℕ} (A B : aux_sym_5046 n ℚ) : aux_sym_1372 (A * B) = aux_sym_1372 A * aux_sym_1372 B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [aux_sym_1372] using h

theorem eq_of_matrix_lem_665 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem eq_of_matrix_lem_153 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : aux_sym_3583 b ℚ) :
    aux_sym_8218 (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ aux_sym_8218 x := by
  ext i
  simp [aux_sym_8218, Matrix.mulVec, dotProduct]

theorem aux_eq_lem_6022 (D : AuxStruct54) (ω : aux_sym_5046 D.n ℚ) (hω : ω ∈ auxDef_2239 D) (x : aux_sym_3583 D.n ℝ) :
    aux_sym_1372 ω * ad D.L ℝ x = ad D.L ℝ x * aux_sym_1372 ω := by
  have key : ∀ i, aux_sym_1372 ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * aux_sym_1372 ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : aux_sym_5046 D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [eq_of_matrix_lem_665, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem eq_of_submodule_lem_55 (D : AuxStruct54) (P : aux_sym_5046 D.n ℝ) (hP : P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)) (x : aux_sym_3583 D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact aux_eq_lem_6022 D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem eq_of_submodule_lem_3 (D : AuxStruct54) (T : aux_sym_5046 D.n ℝ) (hT : ∀ ω ∈ auxDef_2239 D, aux_sym_1372 ω * T = T * aux_sym_1372 ω) (Q : aux_sym_5046 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem submodule_eq_of_matrix_lem_4 (D D' : AuxStruct54) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ auxDef_2239 D', ∃ ω' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), g * aux_sym_1372 ω = ω' * g) (P : aux_sym_5046 D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D')) : ∃ Q ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_step_30217, hQa, aux_sym_10896⟩ := ha
    obtain ⟨aux_sym_4014, hQb, aux_sym_8738⟩ := hb
    exact ⟨h_step_30217 + aux_sym_4014, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, aux_sym_10896, aux_sym_8738, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨h_step_30217, hQa, aux_sym_10896⟩ := ha
    exact ⟨r • h_step_30217, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, aux_sym_10896, Matrix.smul_mul]⟩

theorem eq_of_matrix_lem_304 {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have aux_sym_6589 : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (aux_sym_6589 (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem exists_of_matrix_lem {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, matrixDef_334 B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem eq_of_matrix_submodule_lem_10 (D₀ D D' : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : aux_sym_5046 D₀.n ℚ) (t : aux_sym_5046 D.n ℚ) (t' : aux_sym_5046 D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ auxDef_2239 D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (h_step_51739 : ∀ ω ∈ auxDef_2239 D', ω * t' = t' * ω)
    (h_step_37648 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ auxDef_2239 D', ∃ ω' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), g * aux_sym_1372 ω = ω' * g)
    (aux_sym_2720 : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : aux_sym_5046 D'.n ℚ) (x : aux_sym_3583 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * aux_sym_1372 t' = aux_sym_1372 t * g := by
  have h_step_13241 : ∀ Q ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), Q * aux_sym_1372 t = aux_sym_1372 t * Q := by
    intro Q hQ
    exact eq_of_submodule_lem_3 D (aux_sym_1372 t) (fun ω hω => by rw [← aux_eq_lem_2114, ← aux_eq_lem_2114, htc ω hω]) Q hQ
  have hι : aux_sym_1372 t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * aux_sym_1372 t₀ := by
    simp only [aux_sym_1372]; rw [← eq_of_matrix_lem_665, ← eq_of_matrix_lem_665, ht]
  have hι' : aux_sym_1372 t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * aux_sym_1372 t₀ := by
    simp only [aux_sym_1372]; rw [← eq_of_matrix_lem_665, ← eq_of_matrix_lem_665, ht']
  have hgen : ∀ v : aux_sym_3583 D'.n ℚ, g *ᵥ (aux_sym_1372 t' *ᵥ aux_sym_8218 v) = aux_sym_1372 t *ᵥ (g *ᵥ aux_sym_8218 v) := by
    intro v
    have aux_sym_6589 : v ∈ Submodule.span ℚ {v | ∃ (ω : aux_sym_5046 D'.n ℚ) (x : aux_sym_3583 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := aux_sym_2720 Submodule.mem_top
    induction aux_sym_6589 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', h_step_22505, e⟩ := hg ω hω
      have h1 : aux_sym_8218 (ω *ᵥ ι' *ᵥ x) = aux_sym_1372 ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ aux_sym_8218 x) := by
        rw [eq_of_matrix_lem_153, eq_of_matrix_lem_153] <;> rfl
      have hc : aux_sym_1372 t' * aux_sym_1372 ω = aux_sym_1372 ω * aux_sym_1372 t' := by rw [← aux_eq_lem_2114, ← aux_eq_lem_2114, h_step_51739 ω hω]
      have key : g * (aux_sym_1372 t' * (aux_sym_1372 ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          aux_sym_1372 t * (g * (aux_sym_1372 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (aux_sym_1372 t' * (aux_sym_1372 ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (aux_sym_1372 ω * (aux_sym_1372 t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (aux_sym_1372 t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * aux_sym_1372 t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (aux_sym_1372 t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [h_step_37648, ← hι]
          _ = aux_sym_1372 t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, h_step_13241 ω' h_step_22505, Matrix.mul_assoc]
          _ = aux_sym_1372 t * (g * (aux_sym_1372 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← h_step_37648, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have h_step_9736 : aux_sym_8218 (0 : aux_sym_3583 D'.n ℚ) = 0 := by ext i; simp [aux_sym_8218]
      simp [h_step_9736]
    | add a b _ _ ha hb =>
      have h_step_9736 : aux_sym_8218 (a + b) = aux_sym_8218 a + aux_sym_8218 b := by ext i; simp [aux_sym_8218]
      simp only [h_step_9736, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have h_step_9736 : aux_sym_8218 (r • a) = (r : ℝ) • aux_sym_8218 a := by ext i; simp [aux_sym_8218]
      simp only [h_step_9736, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : aux_sym_8218 (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [aux_sym_8218, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem submodule_eq_of_det_lem (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (hα : D.AuxNs199 D α) (aux_sym_6395 : IsUnit α.det) (Q : aux_sym_5046 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)) : ∃ Q' ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), Q' * aux_sym_1372 α = aux_sym_1372 α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α aux_sym_6395
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α aux_sym_6395
  have h_step_7355 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := h_step_7355 (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨aux_sym_1372 (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← aux_eq_lem_2114, ← aux_eq_lem_2114]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_step_30217, hQa, aux_sym_10896⟩ := ha
    obtain ⟨aux_sym_4014, hQb, aux_sym_8738⟩ := hb
    exact ⟨h_step_30217 + aux_sym_4014, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, aux_sym_10896, aux_sym_8738]⟩
  | smul r a _ ha =>
    obtain ⟨h_step_30217, hQa, aux_sym_10896⟩ := ha
    exact ⟨r • h_step_30217, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, aux_sym_10896]⟩

theorem det_lem_39 (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) (hu : IsUnit (aux_sym_1372 α).det) : IsUnit α.det := by
  have h : (aux_sym_1372 α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [aux_sym_1372, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem aux_lem_26809 (D : AuxStruct54) (Z Z' : ℕ) (y : aux_sym_3583 D.n ℝ) (h : AuxNs5263 D Z y) (aux_sym_5944 : Z ≤ Z') : AuxNs5263 D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a)) := h1
    _ ≤ Z' * (aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ D.aux_sym_6532 y *ᵥ aux_sym_8218 (aux_sym_7755 a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_5944) hq

def complexDef_36 (c : ℕ) (D : AuxStruct54) (X : ℕ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ), 0 < k → D.aux_sym_8435 f → ∀ l, aux_sym_10258 D B (t i) l → ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l),
    (∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k f y ≤ 1) → AuxNs5263 D Z x →
      ∃ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D ((X + 2) ^ c) y ∧ aux_sym_2804 D k f x ≤ (X + Z + 2) ^ (c * k) * aux_sym_2804 D k f y

theorem aux_lem_15229 (c c' : ℕ) (hc : c ≤ c') (D : AuxStruct54) (X : ℕ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (i : Fin 2)
    (h : complexDef_36 c D X t i) : complexDef_36 c' D X t i := by
  intro B Z k f hk hf l hl x hx aux_sym_7917 h_step_7003
  obtain ⟨y, hy, h_step_19009, aux_sym_7472⟩ := h B Z k f hk hf l hl x hx aux_sym_7917 h_step_7003
  refine ⟨y, hy, aux_lem_26809 D _ _ y h_step_19009 (Nat.pow_le_pow_right (by omega) hc), aux_sym_7472.trans ?_⟩
  have h0 : 0 ≤ aux_sym_2804 D k f y := by unfold aux_sym_2804; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have aux_sym_5944 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem eq_of_matrix_submodule_lem_6 (hTR : aux_sym_10769) (h_step_11496 : aux_sym_8323) (hFI : auxDef_8510) (h_step_22190 : aux_sym_3402)
    (D₀ : AuxStruct54) (t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ) (h_step_11691 : auxDef_194 D₀)
    (D' : AuxStruct54) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → aux_sym_5046 D'.n ℚ) (hS' : auxDef_194 D')
    (hbc' : aux_sym_8415 D₀ D' ι' X' X') (hex' : aux_sym_2678 D' ι' t₀ t') (i : Fin 2) (y' : aux_sym_3583 D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : aux_sym_4497 D' (aux_sym_1372 (t' i))) (h_step_36891 : t' i * t' i = 1) (h_step_40749 : aux_sym_816 (t' i) y' = y')
    (P : aux_sym_5046 D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D')) (hP0 : P ≠ 0) (h_step_40482 : P * P = P)
    (hW : ∀ W : Submodule ℝ (aux_sym_3583 D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', aux_sym_816 (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, auxDef_194 D → D'.n = D.n → aux_sym_8415 D₀ D ι X X → aux_sym_2678 D ι t₀ t → complexDef_36 c D X t i := by
  have hX₁ : (auxDef_3457 D' y' hy').X = D'.X := aux_eq_lem_7892 D' y' hy'
  have h_step_23092 : aux_sym_4497 (auxDef_3457 D' y' hy') (aux_sym_1372 (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have h_step_47185 : aux_sym_1372 (t' i) * aux_sym_1372 (t' i) = 1 := by
    rw [← aux_eq_lem_2114, h_step_36891]
    ext a b
    by_cases h : a = b <;> simp [aux_sym_1372, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := h_step_22190 (auxDef_3457 D' y' hy') (aux_sym_1372 (t' i)) P h_step_23092 h_step_47185 h_step_40749 hW hP0 h_step_40482
    (fun x => eq_of_submodule_lem_55 D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx aux_sym_7917 h_step_7003
  obtain ⟨g, h_step_54539, h_step_37648, h_step_34011⟩ := hFI D₀ D' ι' D ι X' X' X X h_step_11691 hS' hS hbc' hbc hdim
  obtain ⟨h_step_49987, -⟩ := hTR D' D g h_step_54539
  obtain ⟨hgr, hgn, h_step_9826, -⟩ := h_step_54539
  obtain ⟨α, ⟨h_step_41949, h_step_20156, -⟩, h_step_16656⟩ := hl
  have h_step_35547 : aux_sym_4497 D (aux_sym_1372 α) := connectedComponentIn_subset {g : aux_sym_5046 D.n ℝ | aux_sym_4497 D g} 1 h_step_20156
  have h_step_24507 : IsUnit (aux_sym_1372 α) := (Matrix.isUnit_iff_isUnit_det _).2 h_step_35547.1.1
  have hconj : g * aux_sym_1372 (t' i) = aux_sym_1372 (t i) * g :=
    eq_of_matrix_submodule_lem_10 D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 h_step_37648 h_step_34011
      hbc'.2.2.2.2.2
  have h_step_54262 : aux_sym_1372 l * aux_sym_1372 α = aux_sym_1372 α * aux_sym_1372 (t i) := by rw [← aux_eq_lem_2114, ← aux_eq_lem_2114, h_step_16656]
  have h_step_38439 : (aux_sym_1372 α * g) * aux_sym_1372 (t' i) = aux_sym_1372 l * (aux_sym_1372 α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← h_step_54262, Matrix.mul_assoc]
  have hRI' : aux_sym_10481 (auxDef_3457 D' y' hy') D (aux_sym_1372 α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ h_step_35547.1.1]
      exact hgr
    · intro z
      show aux_sym_1372 α * g * ad D'.L ℝ z = ad D.L ℝ ((aux_sym_1372 α * g) *ᵥ z) * (aux_sym_1372 α * g)
      rw [Matrix.mul_assoc, h_step_9826 z, ← Matrix.mul_assoc, h_step_35547.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (aux_sym_1372 α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact h_step_35547.2 _ (h_step_49987.1 hy')
  obtain ⟨hbij, -, -, h_step_50921, j, hjm, h_step_37666, h_step_52986, -⟩ := hTR (auxDef_3457 D' y' hy') D (aux_sym_1372 α * g) hRI'
  have h_step_8739 : ∀ z ∈ (auxDef_3457 D' y' hy').X, aux_decl_156 (auxDef_3457 D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((h_step_11496 (auxDef_3457 D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : aux_sym_3583 D'.n ℝ → ℂ := fun z => f ((aux_sym_1372 α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have h_step_14260 : ∀ z ∈ (auxDef_3457 D' y' hy').X, aux_sym_2804 (auxDef_3457 D' y' hy') k f₁ z = aux_sym_2804 D k f ((aux_sym_1372 α * g) *ᵥ z) := by
    intro z hz
    have h_step_14654 := (h_step_52986 z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply h_step_8739 z hz
      rw [← h_step_14654, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ aux_decl_156 D ((aux_sym_1372 α * g) *ᵥ z) := norm_nonneg _
    simp only [aux_sym_2804, hf₁]
    rw [← h_step_14654, show (‖j z‖ ^ 2 * aux_decl_156 D ((aux_sym_1372 α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * aux_decl_156 D ((aux_sym_1372 α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have h_step_41909 : (auxDef_3457 D' y' hy').aux_sym_8435 f₁ :=
    of_complex_lem_621 _ _ _ ((h_step_50921 f).1 hf) (of_complex_lem_12 _ _ h_step_37666.1 k)
  have aux_sym_5060 : ∀ z ∈ aux_sym_4831 (auxDef_3457 D' y' hy') (aux_sym_1372 (t' i)), (aux_sym_1372 α * g) *ᵥ z ∈ aux_sym_4831 D (aux_sym_1372 l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← h_step_38439, ← Matrix.mulVec_mulVec, hz.2]
  have h_step_54354 : ∀ z ∈ aux_sym_4831 (auxDef_3457 D' y' hy') (aux_sym_1372 (t' i)), aux_sym_2804 (auxDef_3457 D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [h_step_14260 z hz.1]
    exact aux_sym_7917 _ (aux_sym_5060 z hz)
  have aux_sym_4296 : ∀ ω : aux_sym_5046 D.n ℝ, ω * (aux_sym_1372 α * g) = (aux_sym_1372 α * g) * P → ω ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D) := by
    intro ω hω
    obtain ⟨Q, hQ, h_step_12339⟩ := submodule_eq_of_matrix_lem_4 D D' g h_step_34011 P hPs
    obtain ⟨Q', hQ', h_step_13649⟩ := submodule_eq_of_det_lem D α h_step_41949 (det_lem_39 D α h_step_35547.1.1) Q hQ
    have e1 : (ω * aux_sym_1372 α) * g = (Q' * aux_sym_1372 α) * g := by
      calc (ω * aux_sym_1372 α) * g = ω * (aux_sym_1372 α * g) := Matrix.mul_assoc _ _ _
        _ = aux_sym_1372 α * g * P := hω
        _ = aux_sym_1372 α * (g * P) := Matrix.mul_assoc _ _ _
        _ = aux_sym_1372 α * (Q * g) := by rw [h_step_12339]
        _ = (aux_sym_1372 α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * aux_sym_1372 α) * g := by rw [h_step_13649]
    have e2 := eq_of_matrix_lem_304 g (hgr.trans hgn) _ _ e1
    have h_step_56181 : (aux_sym_1372 α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ h_step_24507, Fintype.card_fin]
    have aux_sym_7858 := eq_of_matrix_lem_304 (aux_sym_1372 α) h_step_56181 _ _ e2
    rw [aux_sym_7858]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (aux_sym_1372 α * g) *ᵥ x₁ = x := hgx
  have h_step_24786 : x₁ ∈ aux_sym_4831 (auxDef_3457 D' y' hy') (aux_sym_1372 (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (h_step_23092.2 x₁ hx₁) hx₁
    show (aux_sym_1372 α * g) *ᵥ (aux_sym_1372 (t' i) *ᵥ x₁) = (aux_sym_1372 α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, h_step_38439, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, h_step_19009, aux_sym_7472⟩ := hc D (aux_sym_1372 α * g) X Z k f₁ hS hRI' aux_sym_4296 hbc.2.2.2.2.1 hk h_step_41909 h_step_54354 x₁ h_step_24786
    ((congrArg (AuxNs5263 D Z) hgx').mpr h_step_7003)
  refine ⟨(aux_sym_1372 α * g) *ᵥ y₁, aux_sym_5060 y₁ hy₁, h_step_19009, ?_⟩
  have e1 := h_step_14260 x₁ hx₁
  have e2 := h_step_14260 y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq aux_sym_7472 (congrArg _ e2)

theorem aux_lem_23880 (hTR : aux_sym_10769) (h_step_11496 : aux_sym_8323) (hFI : auxDef_8510) (h_step_22190 : aux_sym_3402) (hBC : submoduleDef_12) (hHK : auxDef_5151) : auxDef_13433 := by
  intro D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_519, τB, -, hB⟩ := hBC D₀ y₀ t₀ h_step_26491 n
  obtain ⟨cH, hH⟩ := hHK n
  have h_step_11691 : auxDef_194 D₀ := h_step_26491.aux_sym_10990.1
  have hy₀ : y₀ ∈ D₀.X := h_step_26491.aux_sym_10990.2.2.2
  have aux_sym_3246 : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, auxDef_194 D → D.n ≤ n → D.n = m → aux_sym_8415 D₀ D ι X X →
      aux_sym_2678 D ι t₀ t → complexDef_36 c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : AuxStruct54) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → aux_sym_5046 D'.n ℚ),
        auxDef_194 D' ∧ D'.n ≤ n ∧ D'.n = m ∧ aux_sym_8415 D₀ D' ι' X' X' ∧ aux_sym_2678 D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨h_step_37681, h_step_36891, h_step_40749, ⟨P, hPs, hP0, h_step_40482, hW⟩, -⟩ := hBi i
      have hy' : aux_sym_816 ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := exists_of_matrix_lem (t' i)
      have hRA : aux_sym_4497 D' (aux_sym_1372 (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (aux_sym_816 ι' y₀) 0 h_step_37681 hB₀).1
      obtain ⟨c, hc⟩ := eq_of_matrix_submodule_lem_6 hTR h_step_11496 hFI h_step_22190 D₀ t₀ h_step_11691 D' ι' X' t' hS' hbc' hex' i (aux_sym_816 ι' y₀) hy' hRA h_step_36891 h_step_40749
        P hPs hP0 h_step_40482 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using aux_sym_3246
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx aux_sym_7917 h_step_7003
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact aux_lem_15229 _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx aux_sym_7917 h_step_7003

end aux_sym_6671.aux_sym_6529
