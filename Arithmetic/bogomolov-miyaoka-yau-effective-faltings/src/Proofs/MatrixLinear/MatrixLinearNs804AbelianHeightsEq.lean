import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs804

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem abelian_heights_eq_lem_140 {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem sum_eq_of_matrix_lem_150 {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem det_ne_zero_of_lin_indep_matrix_lem {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem det_ne_zero_of_lin_indep_submodule_lem {m : ℕ} (h_step_hyp_54660 : MatrixDetSumStruct4) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : MatrixLinearNs1310 b ν E) (hF : MatrixLinearNs1310 b ν' F) (h_step_hyp_53932 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν u) - matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν' u) + matrixLinearDef_900 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have h_le_hyp_1368 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    MatrixLinearNs1310.submodule_mem_lem_4 (u i) (h_step_hyp_53932 ▸ hu i)
  have constantH : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    MatrixLinearNs1310.submodule_mem_lem_4 (u i) (hFs ▸ hu i)
  choose g hg using h_le_hyp_1368
  choose h hh using constantH
  have h_eq_hyp_9086 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply abelian_heights_eq_lem_140 hF.nat_deg_eq_of_lin_indep_deriv_lem
    rw [← sum_eq_of_matrix_lem_150 F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have h_le_hyp_5604 : convex_measure_eq_lem_7024 Ω ν u = b (Matrix.of g).det := by
    rw [← h_step_hyp_54660 Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have h_step_hyp_31844 : convex_measure_eq_lem_7024 Ω ν' u = b (Matrix.of h).det := by
    rw [← h_step_hyp_54660 Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := det_ne_zero_of_lin_indep_matrix_lem (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [h_eq_hyp_9086, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have val_fld_4070 : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [h_le_hyp_5604, h_step_hyp_31844, hm, map_mul, artin_galois_le_lem_1172 hg0 val_fld_4070]
  ring

theorem det_ne_zero_of_submodule_matrix_lem {m : ℕ} (h_step_hyp_54660 : MatrixDetSumStruct4) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : MatrixLinearNs1310 b ν E) (hF : MatrixLinearNs1310 b ν' F) (h_step_hyp_53932 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + matrixLinearDef_900 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := AbelianHeightsNs22.finrank_matrix_eq_lem hE h_step_hyp_53932
  have : FiniteDimensional Ω W := AbelianHeightsNs22.matrix_linear_eq_lem_48 ⟨m, E, h_step_hyp_53932, hE⟩
  obtain ⟨hli, -⟩ := lin_indep_submodule_eq_lem_10 W
  have hmem := core_arithmetic_mem_lem_1252 W
  unfold drop
  revert hli hmem
  generalize ArtinGaloisStruct12 W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact det_ne_zero_of_lin_indep_submodule_lem h_step_hyp_54660 hE hF h_step_hyp_53932 hFs N hN u hmem hli

theorem matrix_linear_prop_lem_1202 {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : MatrixLinearNs1310 b ν (Fin.append e e')) : MatrixLinearNs1310 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem det_card_le_of_matrix_lem {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs804

namespace Arithmetic2.CoreArithmeticNs3662

open Module MatrixLinearNs804
open scoped NNReal

theorem matrix_linear_eq_lem_9208 : IsArtinGaloisEqPred110 := by
  intro hSub h_step_hyp_54660 _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, h_step_hyp_49826⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, h_step_hyp_29778⟩ := hSub Ω V b ν' W W' hν' hle
  have h_eq_hyp_944 := matrix_linear_prop_lem_1202 h_step_hyp_49826
  have h_eq_hyp_5726 := matrix_linear_prop_lem_1202 h_step_hyp_29778
  have hr : r₁ = r := by
    rw [← AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_5726 hf, AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_944 he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_29778 hF, AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_49826 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with h_step_hyp_46612
  set F := Fin.append f f' with h_step_hyp_33128
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    MatrixLinearNs1310.submodule_mem_lem_4 (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have val_fld_4070 : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := MatrixLinearNs1310.submodule_mem_lem_4 (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply abelian_heights_eq_lem_140 h_step_hyp_29778.nat_deg_eq_of_lin_indep_deriv_lem
      rw [← hN]
      simp only [h_step_hyp_46612, h_step_hyp_33128, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using val_fld_4070 i j
  have diff_det_eq_of_matrix_lem_6 : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [h_step_hyp_46612, h_step_hyp_33128, Fin.sum_univ_add, Fin.append_left, Fin.append_right, val_fld_4070, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := det_ne_zero_of_submodule_matrix_lem h_step_hyp_54660 h_step_hyp_49826 h_step_hyp_29778 hE hF N hN
  obtain ⟨hW', -⟩ := det_ne_zero_of_submodule_matrix_lem h_step_hyp_54660 h_eq_hyp_944 h_eq_hyp_5726 he hf A hA
  rw [diff_det_eq_of_matrix_lem_6] at hd hW
  have h_ne_zero_hyp_1368 : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, artin_galois_le_lem_1172 h_ne_zero_hyp_1368 hD0] at hW
  have h_step_hyp_1538 : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [h_step_hyp_46612]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [h_step_hyp_46612] using h_step_hyp_49826.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [h_step_hyp_46612, Fin.append_right] at this
      rw [this]
      exact h_step_hyp_29778 _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : matrixLinearDef_900 (c⁻¹ ^ s₁) ≤ matrixLinearDef_900 (b D.det) := log_sum_prod_ne_zero_lem (pos_iff_ne_zero.mpr hD0) (det_card_le_of_matrix_lem D _ h_step_hyp_1538)
  rw [card_eq_lem_550, log_le_lem_40] at supp_coeff_le_of_mvpoly_poly_lem_80
  rw [AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_49826 hE, AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_944 he]
  push_cast
  linarith

end Arithmetic2.CoreArithmeticNs3662
