import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.Matrix.MatrixTraceDerivLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)

theorem aux_eq_lem_10504 {n : ℕ} (A : aux_sym_5046 n ℝ) (z : aux_sym_3583 n ℝ) : A.map ofReal *ᵥ aux_sym_135 z = aux_sym_135 (A *ᵥ z) := by
  ext i
  simp [aux_sym_135, Matrix.mulVec, dotProduct]

theorem aux_eq_lem_3565 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_905 y = (ad D.L ℝ y).map ofReal := by
  ext i j
  simp [AuxStruct54.aux_sym_905, ad, aux_sym_135, Matrix.sum_apply]

theorem aux_eq_zero_lem_884 (D : AuxStruct54) : ad D.L ℝ (0 : aux_sym_3583 D.n ℝ) = 0 := by
  simp [ad]

theorem eq_zero_of_complex_lem_138 (D : AuxStruct54) (t : aux_sym_5046 D.n ℝ)
    (ht : ∀ x, t * ad D.L ℝ x = ad D.L ℝ (t *ᵥ x) * t) (h_step_40749 : t *ᵥ D.y₀ = D.y₀)
    (h0 : ∀ ξ : aux_sym_3583 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0)
    (v : aux_sym_3583 D.n ℝ) (aux_sym_6589 : v ∈ D.pp D.y₀) (htv : t *ᵥ v = v) : v = 0 := by
  have h3 : ad D.L ℝ D.y₀ ^ 3 = -ad D.L ℝ D.y₀ := D.mem.1
  have hc : t * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ * t := by
    have := ht D.y₀
    rwa [h_step_40749] at this
  rw [AuxStruct54.pp, LinearMap.mem_range] at aux_sym_6589
  obtain ⟨w, hw⟩ := aux_sym_6589
  simp only [Matrix.mulVecLin_apply] at hw
  have hAv : ad D.L ℝ D.y₀ *ᵥ (ad D.L ℝ D.y₀ *ᵥ v) = -v := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_three', h3, Matrix.neg_mulVec]
  set u := ad D.L ℝ D.y₀ *ᵥ v with hu
  have aux_sym_4153 : D.aux_sym_905 D.y₀ *ᵥ aux_sym_135 v = aux_sym_135 u := by rw [aux_eq_lem_3565, aux_eq_lem_10504]
  have aux_sym_2090 : D.aux_sym_905 D.y₀ *ᵥ aux_sym_135 u = -aux_sym_135 v := by
    rw [aux_eq_lem_3565, aux_eq_lem_10504, hAv]
    ext i
    simp [aux_sym_135]
  have htu : t *ᵥ u = u := by
    rw [hu, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, htv]
  set ξ : aux_sym_3583 D.n ℂ := (2 : ℂ)⁻¹ • (I • aux_sym_135 u + aux_sym_135 v) with hξ
  have h_step_68 : D.aux_sym_905 D.y₀ *ᵥ ξ = (2 : ℂ)⁻¹ • (-(I • aux_sym_135 v) + aux_sym_135 u) := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, aux_sym_4153, aux_sym_2090]
    simp
  have h_step_50925 : D.aux_sym_905 D.y₀ *ᵥ (D.aux_sym_905 D.y₀ *ᵥ ξ) = -ξ := by
    rw [h_step_68, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, aux_sym_4153, aux_sym_2090, hξ]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have aux_sym_6094 : D.pm D.y₀ *ᵥ ξ = ξ := by
    rw [AuxStruct54.pm, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
      h_step_50925, h_step_68]
    ext i
    simp only [hξ, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 4 : ℂ) * aux_sym_135 v i) * Complex.I_sq
  have hT : t.map ofReal *ᵥ ξ = ξ := by
    rw [hξ, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, aux_eq_lem_10504, aux_eq_lem_10504, htu, htv]
  have hz := h0 ξ aux_sym_6094 hT
  ext i
  have hi := congrFun hz i
  simp [hξ, aux_sym_135] at hi
  have aux_sym_8919 := congrArg Complex.re hi
  simpa using aux_sym_8919

theorem eq_of_matrix_lem_502 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : aux_sym_5046 n ℝ) (w : Fin j → ℝ) :
    (B *ᵥ w) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem eq_zero_of_matrix_submodule_lem_2 (D : AuxStruct54) (t P : aux_sym_5046 D.n ℝ) (hI : AuxNs262 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c : ℕ) (β : (Fin 0 → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ) (χ : (Fin 0 → ℂ) → aux_sym_3583 D.n ℝ)
    (hch : AuxStruct76 c D t D.y₀ (d := 0) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * aux_sym_9261 D.L ℝ * B = 0) (hA : ∃ A : aux_sym_5046 j ℝ, P * B = B * A) : P * B = 0 := by
  have h0 : ∀ ξ : aux_sym_3583 D.n ℂ, D.pm D.y₀ *ᵥ ξ = ξ → t.map ofReal *ᵥ ξ = ξ → ξ = 0 := by
    intro ξ h1 h2
    obtain ⟨a, rfl⟩ := (hch.aux_sym_4391 ξ).2 ⟨h1, h2⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hfix : ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → v = 0 := fun v aux_sym_6589 htv =>
    eq_zero_of_complex_lem_138 D t hI.1.1.2 hI.2.2.1 h0 v aux_sym_6589 htv
  obtain ⟨A, hA⟩ := hA
  have h_step_39649 := hW (LinearMap.range (P * B).mulVecLin) (by
    intro x hx
    obtain ⟨u, rfl⟩ := hx
    simp only [Matrix.mulVecLin_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP]
    · rw [hA, ← Matrix.mulVec_mulVec, eq_of_matrix_lem_502, hB]
      simp
    · intro v aux_sym_6589 htv
      rw [hfix v aux_sym_6589 htv, aux_eq_zero_lem_884, Matrix.zero_mulVec]
      exact Submodule.zero_mem _)
  have hz : ∀ u, (P * B) *ᵥ u = 0 := fun u => by
    have hm : (P * B) *ᵥ u ∈ LinearMap.range (P * B).mulVecLin := ⟨u, rfl⟩
    rw [h_step_39649] at hm
    exact (Submodule.mem_bot ℝ).1 hm
  ext i k
  have := congrFun (hz (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem lt_of_matrix_submodule_lem_2 (D : AuxStruct54) (t P : aux_sym_5046 D.n ℝ) (hI : AuxNs262 D t D.y₀)
    (hW : ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥)
    (hP : P * P = P) (c d : ℕ) (β : (Fin d → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ) (χ : (Fin d → ℂ) → aux_sym_3583 D.n ℝ)
    (hch : AuxStruct76 c D t D.y₀ (d := d) β χ) (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ)
    (hB : Bᵀ * aux_sym_9261 D.L ℝ * B = 0) (hA : ∃ A : aux_sym_5046 j ℝ, P * B = B * A) (h_step_55255 : P * B ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact absurd (eq_zero_of_matrix_submodule_lem_2 D t P hI hW hP c β χ hch j B hB hA) h_step_55255
  · exact hd


theorem eq_of_matrix_lem_273 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (K : aux_sym_5046 n ℝ) (v w : Fin j → ℝ) :
    (B *ᵥ v) ⬝ᵥ (K *ᵥ (B *ᵥ w)) = v ⬝ᵥ ((Bᵀ * K * B) *ᵥ w) := by
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem trace_lem_6 (D : AuxStruct54) (i j : Fin D.n) :
    ((D.L.c i).map (Int.cast : ℤ → ℝ) * (D.L.c j).map (Int.cast : ℤ → ℝ)).trace =
      (((D.L.c i * D.L.c j).trace : ℤ) : ℝ) := by
  have h := Matrix.map_mul (L := D.L.c i) (M := D.L.c j) (f := Int.castRingHom ℝ)
  simp only [Int.coe_castRingHom] at h
  rw [← h]
  simp [Matrix.trace, Matrix.diag]

theorem trace_eq_lem_72 (D : AuxStruct54) (x y : aux_sym_3583 D.n ℝ) :
    x ⬝ᵥ (aux_sym_9261 D.L ℝ *ᵥ y) = (ad D.L ℝ x * ad D.L ℝ y).trace := by
  have rhs : (ad D.L ℝ x * ad D.L ℝ y).trace =
      ∑ i, ∑ j, x i * (y j * (((D.L.c i * D.L.c j).trace : ℤ) : ℝ)) := by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, trace_lem_6]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [rhs]
  simp only [dotProduct, Matrix.mulVec, aux_sym_9261, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem aux_eq_lem_14485 (D : AuxStruct54) (g : aux_sym_5046 D.n ℝ) (hg : N.AuxNs120 D g) : gᵀ * aux_sym_9261 D.L ℝ * g = aux_sym_9261 D.L ℝ := by
  obtain ⟨hu, hc⟩ := hg
  have hinv : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hinv' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hu
  have aux_sym_5150 : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g⁻¹ := by
    intro x
    calc ad D.L ℝ (g *ᵥ x) = ad D.L ℝ (g *ᵥ x) * (g * g⁻¹) := by rw [hinv, mul_one]
      _ = (ad D.L ℝ (g *ᵥ x) * g) * g⁻¹ := by rw [mul_assoc]
      _ = g * ad D.L ℝ x * g⁻¹ := by rw [← hc x]
  have aux_sym_4336 : ∀ x y, x ⬝ᵥ ((gᵀ * aux_sym_9261 D.L ℝ * g) *ᵥ y) = x ⬝ᵥ (aux_sym_9261 D.L ℝ *ᵥ y) := by
    intro x y
    rw [← eq_of_matrix_lem_273, trace_eq_lem_72, trace_eq_lem_72, aux_sym_5150, aux_sym_5150]
    have e : g * ad D.L ℝ x * g⁻¹ * (g * ad D.L ℝ y * g⁻¹) = g * (ad D.L ℝ x * ad D.L ℝ y) * g⁻¹ := by
      simp only [mul_assoc]
      rw [← mul_assoc g⁻¹ g, hinv', one_mul]
    rw [e, Matrix.trace_mul_cycle, hinv', one_mul]
  ext a b
  have := aux_sym_4336 (Pi.single a 1) (Pi.single b 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem aux_eq_lem_5685 (D : AuxStruct54) (g : aux_sym_5046 D.n ℝ) (hg : N.AuxNs120 D g) (y : aux_sym_3583 D.n ℝ) :
    gᵀ * D.aux_sym_6532 (g *ᵥ y) * g = D.aux_sym_6532 y := by
  have hk := aux_eq_lem_14485 D g hg
  have aux_sym_5150 : ad D.L ℝ (g *ᵥ y) * g = g * ad D.L ℝ y := (hg.2 y).symm
  have hA2 : ad D.L ℝ (g *ᵥ y) ^ 2 * g = g * ad D.L ℝ y ^ 2 := by
    calc ad D.L ℝ (g *ᵥ y) ^ 2 * g = ad D.L ℝ (g *ᵥ y) * (ad D.L ℝ (g *ᵥ y) * g) := by rw [pow_two, mul_assoc]
      _ = ad D.L ℝ (g *ᵥ y) * (g * ad D.L ℝ y) := by rw [aux_sym_5150]
      _ = (ad D.L ℝ (g *ᵥ y) * g) * ad D.L ℝ y := by rw [mul_assoc]
      _ = (g * ad D.L ℝ y) * ad D.L ℝ y := by rw [aux_sym_5150]
      _ = g * ad D.L ℝ y ^ 2 := by rw [mul_assoc, pow_two]
  have h2 : (1 + (2 : ℝ) • ad D.L ℝ (g *ᵥ y) ^ 2) * g = g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hA2]
  simp only [AuxStruct54.aux_sym_6532, mul_neg, neg_mul, neg_inj, mul_assoc]
  rw [h2]
  simp only [← mul_assoc]
  rw [hk]


theorem le_of_matrix_lem_144 (hG : auxDef_879) (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) (hx : x ∈ D.X) (hx' : N.aux_sym_5344 D D.y₀ *ᵥ x ∈ D.X)
    (j : ℕ) (B : Matrix (Fin D.n) (Fin j) ℝ) (hB : B.rank = j) :
    aux_sym_1573 (D.aux_sym_6532 D.y₀) B ^ 2 ≤ aux_sym_1573 (D.aux_sym_6532 x) B * aux_sym_1573 (D.aux_sym_6532 (N.aux_sym_5344 D D.y₀ *ᵥ x)) B ∧
    (aux_sym_1573 (D.aux_sym_6532 x) B * aux_sym_1573 (D.aux_sym_6532 (N.aux_sym_5344 D D.y₀ *ᵥ x)) B ≤ aux_sym_1573 (D.aux_sym_6532 D.y₀) B ^ 2 →
      ∃ A : aux_sym_5046 j ℝ, (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x) * B = B * A) := by
  have hy : D.y₀ ∈ aux_sym_8060 D.L := D.mem
  have hxp : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx
  have h_step_43898 : N.aux_sym_5344 D D.y₀ *ᵥ x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx'
  have aux_sym_10652 : (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x) * (L.aux_sym_2332 D.L x * L.aux_sym_2332 D.L D.y₀) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc (L.aux_sym_2332 D.L x) (L.aux_sym_2332 D.L x), L.aux_eq_lem_5418 hxp.1, one_mul, L.aux_eq_lem_5418 hy.1]
  have hinv : (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x)⁻¹ = L.aux_sym_2332 D.L x * L.aux_sym_2332 D.L D.y₀ := Matrix.inv_eq_right_inv aux_sym_10652
  have h1 : D.aux_sym_6532 D.y₀ * (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x) = D.aux_sym_6532 x := by
    have q := aux_sym_2962.AuxNs2770.aux_sym_154 (L := D.L) (x := x) (y := D.y₀) hxp
    show L.aux_sym_9137 D.L D.y₀ * (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x) = L.aux_sym_9137 D.L x
    rw [← q]
    simp only [mul_assoc]
    rw [← mul_assoc (L.aux_sym_2332 D.L D.y₀) (L.aux_sym_2332 D.L D.y₀), L.aux_eq_lem_5418 hy.1, one_mul, L.aux_eq_lem_5418 hxp.1, mul_one]
  have htx : L.aux_sym_2332 D.L (L.aux_sym_2332 D.L D.y₀ *ᵥ x) = L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x * L.aux_sym_2332 D.L D.y₀ :=
    L.aux_sym_10576.aux_sym_2332 (L.aux_lem_19859 hy.1) (L.aux_eq_lem_5418 hy.1)
  have h2 : D.aux_sym_6532 D.y₀ * (L.aux_sym_2332 D.L x * L.aux_sym_2332 D.L D.y₀) = D.aux_sym_6532 (N.aux_sym_5344 D D.y₀ *ᵥ x) := by
    have q := aux_sym_2962.AuxNs2770.aux_sym_154 (L := D.L) (x := N.aux_sym_5344 D D.y₀ *ᵥ x) (y := D.y₀) h_step_43898
    show L.aux_sym_9137 D.L D.y₀ * (L.aux_sym_2332 D.L x * L.aux_sym_2332 D.L D.y₀) = L.aux_sym_9137 D.L (L.aux_sym_2332 D.L D.y₀ *ᵥ x)
    have q' : L.aux_sym_9137 D.L (L.aux_sym_2332 D.L D.y₀ *ᵥ x) * (L.aux_sym_2332 D.L (L.aux_sym_2332 D.L D.y₀ *ᵥ x) * L.aux_sym_2332 D.L D.y₀) =
      L.aux_sym_9137 D.L D.y₀ := q
    rw [← q', htx]
    simp only [mul_assoc]
    rw [← mul_assoc (L.aux_sym_2332 D.L D.y₀) (L.aux_sym_2332 D.L D.y₀), L.aux_eq_lem_5418 hy.1, one_mul,
      ← mul_assoc (L.aux_sym_2332 D.L x) (L.aux_sym_2332 D.L x), L.aux_eq_lem_5418 hxp.1, one_mul, L.aux_eq_lem_5418 hy.1, mul_one]
  have hQ : (D.aux_sym_6532 D.y₀).PosDef := hy.2
  have h_step_22712 : (D.aux_sym_6532 D.y₀ * (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x)).PosDef := by rw [h1]; exact hxp.2
  have g := hG D.n j (D.aux_sym_6532 D.y₀) (L.aux_sym_2332 D.L D.y₀ * L.aux_sym_2332 D.L x) B hQ h_step_22712 hB
  rw [hinv, h1, h2] at g
  exact g

end aux_sym_6671.aux_sym_10278
