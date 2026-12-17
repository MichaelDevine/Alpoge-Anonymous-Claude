import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.ValuationMatrixNs3

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem aux_eq_lem_901 {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem sum_eq_of_matrix_lem_40 {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem det_ne_zero_of_matrix_lin_indep_lem {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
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

theorem of_submodule_lin_indep_lem_4 {m : ℕ} (h_step_48409 : valuationMatrixDetDef_4) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : AuxNs3290 b ν E) (hF : AuxNs3290 b ν' F) (h_step_47734 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    aux_sym_6360 (aux_sym_10069 Ω ν u) - aux_sym_6360 (aux_sym_10069 Ω ν' u) + aux_sym_6360 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have h_step_5022 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    AuxNs3290.aux_sym_143 (u i) (h_step_47734 ▸ hu i)
  have aux_sym_3576 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    AuxNs3290.aux_sym_143 (u i) (hFs ▸ hu i)
  choose g hg using h_step_5022
  choose h hh using aux_sym_3576
  have h_step_51965 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply aux_eq_lem_901 hF.lin_indep_lem
    rw [← sum_eq_of_matrix_lem_40 F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have h_step_20144 : aux_sym_10069 Ω ν u = b (Matrix.of g).det := by
    rw [← h_step_48409 Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have h_step_28090 : aux_sym_10069 Ω ν' u = b (Matrix.of h).det := by
    rw [← h_step_48409 Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := det_ne_zero_of_matrix_lin_indep_lem (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [h_step_51965, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have aux_sym_6804 : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [h_step_20144, h_step_28090, hm, map_mul, aux_lem_10854 hg0 aux_sym_6804]
  ring

theorem det_ne_zero_of_matrix_submodule_lem {m : ℕ} (h_step_48409 : valuationMatrixDetDef_4) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : AuxNs3290 b ν E) (hF : AuxNs3290 b ν' F) (h_step_47734 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + aux_sym_6360 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := AuxNs420.finrank_eq_lem hE h_step_47734
  have : FiniteDimensional Ω W := AuxNs420.aux_lem_142 ⟨m, E, h_step_47734, hE⟩
  obtain ⟨hli, -⟩ := submodule_lin_indep_eq_lem_5 W
  have hmem := aux_sym_10392 W
  unfold drop
  revert hli hmem
  generalize aux_sym_363 W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact of_submodule_lin_indep_lem_4 h_step_48409 hE hF h_step_47734 hFs N hN u hmem hli

theorem aux_lem_16420 {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : AuxNs3290 b ν (Fin.append e e')) : AuxNs3290 b ν e := by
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

theorem aux_le_lem_104 {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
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

end aux_sym_5167.AuxNs6291.ValuationMatrixNs3

namespace aux_sym_5167.AuxNs6291

open Module ValuationMatrixNs3
open scoped NNReal

theorem aux_lem_21715 : auxDef_949 := by
  intro hSub h_step_48409 _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, h_step_44102⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, h_step_26312⟩ := hSub Ω V b ν' W W' hν' hle
  have h_step_5554 := aux_lem_16420 h_step_44102
  have h_step_32915 := aux_lem_16420 h_step_26312
  have hr : r₁ = r := by
    rw [← AuxNs420.finrank_eq_lem h_step_32915 hf, AuxNs420.finrank_eq_lem h_step_5554 he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← AuxNs420.finrank_eq_lem h_step_26312 hF, AuxNs420.finrank_eq_lem h_step_44102 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with h_step_41183
  set F := Fin.append f f' with h_step_29193
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    AuxNs3290.aux_sym_143 (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have aux_sym_6804 : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := AuxNs3290.aux_sym_143 (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply aux_eq_lem_901 h_step_26312.lin_indep_lem
      rw [← hN]
      simp only [h_step_41183, h_step_29193, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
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
    simpa [N] using aux_sym_6804 i j
  have aux_sym_6395 : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [h_step_41183, h_step_29193, Fin.sum_univ_add, Fin.append_left, Fin.append_right, aux_sym_6804, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := det_ne_zero_of_matrix_submodule_lem h_step_48409 h_step_44102 h_step_26312 hE hF N hN
  obtain ⟨hW', -⟩ := det_ne_zero_of_matrix_submodule_lem h_step_48409 h_step_5554 h_step_32915 he hf A hA
  rw [aux_sym_6395] at hd hW
  have h_step_37854 : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, aux_lem_10854 h_step_37854 hD0] at hW
  have h_step_1308 : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [h_step_41183]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [h_step_41183] using h_step_44102.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [h_step_41183, Fin.append_right] at this
      rw [this]
      exact h_step_26312 _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have aux_sym_7917 : aux_sym_6360 (c⁻¹ ^ s₁) ≤ aux_sym_6360 (b D.det) := aux_sym_6850 (pos_iff_ne_zero.mpr hD0) (aux_le_lem_104 D _ h_step_1308)
  rw [aux_lem_27474, aux_eq_lem_503] at aux_sym_7917
  rw [AuxNs420.finrank_eq_lem h_step_44102 hE, AuxNs420.finrank_eq_lem h_step_5554 he]
  push_cast
  linarith

end aux_sym_5167.AuxNs6291
