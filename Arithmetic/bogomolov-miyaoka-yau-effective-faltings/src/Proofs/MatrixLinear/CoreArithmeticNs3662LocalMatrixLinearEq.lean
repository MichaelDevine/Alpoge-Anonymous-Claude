import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

namespace MatrixLinearLocalNs8

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem matrix_linear_eq_lem_12482 {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem sum_eq_lem_46 (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem matrix_linear_mem_of_submodule_lem_150 {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem matrix_linear_eq_lem_10252 (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem matrix_linear_eq_zero_lem_742 (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem matrix_linear_prop_lem_1202 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : MatrixLinearNs1310 b ν (Fin.append e₀ e₁)) : MatrixLinearNs1310 b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_eq_lem_46, matrix_linear_eq_lem_10252, matrix_linear_eq_zero_lem_742] at h1
  simpa using h1

theorem sum_eq_of_submodule_lem_22 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem core_arithmetic_eq_lem_15176 (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [sum_eq_lem_46, hx, sub_add_cancel]⟩

theorem sum_eq_of_submodule_lem_2 (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    coreArithmeticDef_68 ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have h_eq_hyp_678 : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (matrix_linear_mem_of_submodule_lem_150 hk i)).1
  have core_arithmetic_exists_lem_758 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (matrix_linear_mem_of_submodule_lem_150 hk i)).2
  unfold coreArithmeticDef_68
  congr 1
  ext s
  constructor
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := sum_eq_of_submodule_lem_22 hk hc a core_arithmetic_eq_lem_15176 hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [sum_eq_lem_46]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (h_eq_hyp_678 i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [sum_eq_lem_46, map_add, map_sum, map_smul, core_arithmetic_exists_lem_758]

theorem matrix_linear_eq_of_submodule_lem_40 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : MatrixLinearNs1310 b ν (Fin.append k c)) : MatrixLinearNs1310 b (coreArithmeticDef_68 ν f W) fun j => f (c j) := by
  intro a
  show coreArithmeticDef_68 ν f W (∑ j, a j • f (c j)) = _
  rw [sum_eq_of_submodule_lem_2 ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, matrix_linear_eq_lem_10252]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [matrix_linear_eq_zero_lem_742]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem sum_exists_lem (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := lin_indep_submodule_eq_lem_10 (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := lin_indep_submodule_eq_lem_10 (W.map f)
  choose c h_step_hyp_42952 hcf using fun j => Submodule.mem_map.mp (core_arithmetic_mem_lem_1252 (W.map f) j)
  have he : (fun j => f (c j)) = ArtinGaloisStruct12 (W.map f) := funext hcf
  exact ⟨_, _, ArtinGaloisStruct12 (W ⊓ LinearMap.ker f), c, core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272, h_step_hyp_42952, he ▸ hy1, he ▸ hy2⟩

theorem lin_indep_prop_of_submodule_lem_2 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have core_arithmetic_exists_lem_758 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (matrix_linear_mem_of_submodule_lem_150 hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), sum_eq_lem_46] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, core_arithmetic_exists_lem_758] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem submodule_eq_lem_440 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (matrix_linear_mem_of_submodule_lem_150 hk i)).1
    | right j => simpa using hc j
  · intro v core_arithmetic_eq_lem_15176
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem core_arithmetic_eq_lem_15176
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := sum_eq_of_submodule_lem_22 hk hc a core_arithmetic_eq_lem_15176 ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem det_ne_zero_of_fin_place_matrix_lem {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem matrix_linear_eq_of_lin_indep_submodule_lem_32 (hN : ArtinGaloisStruct36) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (h_step_hyp_2712 : MatrixLinearNs1310 b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν (Fin.append k c)) = matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν k) + matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (matrix_linear_mem_of_submodule_lem_150 he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using matrix_linear_mem_of_submodule_lem_150 he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ matrix_linear_mem_of_submodule_lem_150 hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : convex_measure_eq_lem_7024 Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).matrix_prod_eq_lem_10 ν n e₀ (Matrix.of g₁) (matrix_linear_prop_lem_1202 h_step_hyp_2712)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).matrix_prod_eq_lem_10 (coreArithmeticDef_68 ν f W) m (fun j => f (e₁ j)) h (matrix_linear_eq_of_submodule_lem_40 he₀ he1 h_step_hyp_2712)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : convex_measure_eq_lem_7024 Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).matrix_prod_eq_lem_10 ν (n + m) (Fin.append e₀ e₁) G h_step_hyp_2712
  have diff_det_eq_of_matrix_lem_6 : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have h_ne_zero_hyp_1506 : G.det ≠ 0 := det_ne_zero_of_fin_place_matrix_lem G (hG ▸ hi)
  rw [diff_det_eq_of_matrix_lem_6] at h_ne_zero_hyp_1506
  rw [v1, v2, v3, diff_det_eq_of_matrix_lem_6, map_mul, artin_galois_le_lem_1172]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul h_ne_zero_hyp_1506)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul h_ne_zero_hyp_1506)

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem matrix_linear_eq_of_submodule_lem_64 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : WittSubspaceNs60 N ν (Fin.append k c)) :
    WittSubspaceNs60 N (fun b => coreArithmeticDef_68 (ν b) f W) fun j => f (c j) := by
  intro γ b b' h_cont_hyp_126 a
  show coreArithmeticDef_68 (ν b') f W (∑ j, a j • f (c j)) = coreArithmeticDef_68 (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [sum_eq_of_submodule_lem_2 (ν b') hk hc a, sum_eq_of_submodule_lem_2 (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_cont_hyp_126 (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [matrix_linear_eq_lem_12482 (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_cont_hyp_126 (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [matrix_linear_eq_lem_12482 (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end IsPrimeSpectrumIdealNormIdealExistsPred50

end MatrixLinearLocalNs8

open Module MatrixLinearLocalNs8

theorem matrix_linear_eq_lem_6412 : IsArtinGaloisEqPred1804 := by
  intro hN hM hSub h_step_hyp_6928 _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, matrix_eq_lem_1888⟩ := sum_exists_lem f W
  have hi := lin_indep_prop_of_submodule_lem_2 hk hki hfi
  have hs := submodule_eq_lem_440 hk hc matrix_eq_lem_1888
  have h_analytic_hyp_30 : MatrixLinearLocalNs ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, log_le_fld_16⟩, val_fld_5760⟩ := h_step_hyp_6928 L Ω t hB V V' V'' ν _ _ h_analytic_hyp_30 hi
  have hq : MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).prop_fld_1910 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), matrix_eq_lem_1888,
      matrix_linear_eq_of_submodule_lem_64 hk hc log_le_fld_16, ?_⟩
    obtain ⟨a, ha, hp⟩ := val_fld_5760
    exact ⟨a, ha, fun b hb => matrix_linear_eq_of_submodule_lem_40 hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : MatrixLinearLocalNs ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : MatrixLinearLocalNs (fun b => coreArithmeticDef_68 (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [matrix_eq_lem_1888]; exact hq
  obtain ⟨hK1, hK2, -⟩ := h_step_hyp_6928 L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨h_step_hyp_9322, h_le_hyp_5894, -⟩ := h_step_hyp_6928 L Ω t hB V' V' V' (fun b => coreArithmeticDef_68 (ν b) f W) m _ hq' hfi
  have matrix_linear_exists_lem_288 : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (Fin.append k c))) =
      (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) k)) + fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, h_step_hyp_2712⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := AbelianHeightsNs22.finrank_matrix_eq_lem (matrix_linear_prop_lem_1202 h_step_hyp_2712) h₀
    have norm_le_lem_480 : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_2712 h₁
    have det_eq_lem_132 : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : s = m := by omega
    subst hrn polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact matrix_linear_eq_of_lin_indep_submodule_lem_32 hN h₀ h₁ h_step_hyp_2712 hk hc hi
  have e1 : submoduleDef_78 ν W = integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : submoduleDef_78 ν (W ⊓ LinearMap.ker f) = integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) k) := by
    rw [← hK2, hk]
  have matrix_linear_eq_lem_9940 : submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) f W) (W.map f) =
      integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (coreArithmeticDef_68 (ν b) f W) fun j => f (c j)) := by
    rw [← h_le_hyp_5894, matrix_eq_lem_1888]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_exists_lem_288, (hM L Ω t hB).val_fld_2324.add _ _ hK1 h_step_hyp_9322]
  ring

end Arithmetic2.CoreArithmeticNs3662
