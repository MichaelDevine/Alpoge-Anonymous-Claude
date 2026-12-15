import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2408

open Module IntermediateField
open scoped NNReal

section ConvexMeasureNs240

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

def matrixMatrixDef_2 (b : Valuation Ω ℝ≥0) (x : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun i => b (x i)

theorem sum_eq_lem_1778 (a : Fin r → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin r) i = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem lin_indep_sum_exists_lem_10 (b : Valuation Ω ℝ≥0) : MatrixLinearNs1310 b (matrixMatrixDef_2 (r := r) b) (Pi.basisFun Ω (Fin r)) := by
  intro a
  rw [sum_eq_lem_1778]
  rfl

theorem convex_measure_eq_lem_4896 {e : Fin r → V} (he : LinearIndependent Ω e) :
    ∃ C : V →ₗ[Ω] (Fin r → Ω), ∀ a : Fin r → Ω, C (∑ i, a i • e i) = a := by
  obtain ⟨C, hC⟩ := LinearMap.exists_extend (Basis.span he).equivFun.toLinearMap
  refine ⟨C, fun a => ?_⟩
  have h1 : ∑ i, a i • e i = ((∑ i, a i • Basis.span he i : Submodule.span Ω (Set.range e)) : V) := by
    simp [Basis.span_apply]
  have h2 : (Basis.span he).equivFun (∑ i, a i • Basis.span he i) = a := by
    rw [← Basis.equivFun_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  calc C (∑ i, a i • e i)
      = (C ∘ₗ (Submodule.span Ω (Set.range e)).subtype) (∑ i, a i • Basis.span he i) := by rw [h1]; rfl
    _ = a := by rw [hC]; exact h2

theorem sum_eq_lem_346 {V' : Type} [AddCommGroup V'] [Module Ω V'] (c : Fin r → Ω) (x : Fin r → V)
    (y : Fin r → V') : ∑ i, c i • (x i, y i) = (∑ i, c i • x i, ∑ i, c i • y i) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem matrix_linear_eq_lem_8202 : MatrixLinearLocalNs (fun (b : ArtinGaloisDefsNs6 L t) (x : Fin r → Ω) => matrixMatrixDef_2 b.1 x) ⊤ := by
  refine ⟨fun b => ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, lin_indep_sum_exists_lem_10 b.1⟩,
    CoreArithmeticNs172.IsWittSubspaceLePred2, r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, ?_, 1, one_ne_zero,
    fun b _ => lin_indep_sum_exists_lem_10 b.1⟩
  intro γ b b' hm a
  simp only [sum_eq_lem_1778]
  unfold matrixMatrixDef_2
  simp only [hm _]

theorem matrix_linear_eq_zero_lem_34 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L t) :
    submoduleDef_78 (fun (b : ArtinGaloisDefsNs6 L t) (x : Fin r → Ω) => matrixMatrixDef_2 b.1 x) ⊤ = 0 := by
  have hD := (hA.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).basis (fun b x => matrixMatrixDef_2 b.1 x) r
    (Pi.basisFun Ω (Fin r)) (by rw [(Pi.basisFun Ω (Fin r)).span_eq]; exact matrix_linear_eq_lem_8202)
    (Pi.basisFun Ω (Fin r)).linearIndependent
  rw [(Pi.basisFun Ω (Fin r)).span_eq] at hD
  rw [hD.2.1]
  have core_arithmetic_eq_lem_15176 : ∀ b : ArtinGaloisDefsNs6 L t, convex_measure_eq_lem_7024 Ω (matrixMatrixDef_2 b.1) (Pi.basisFun Ω (Fin r)) = 1 := by
    intro b
    have h := (hA.norm Ω (Fin r → Ω) (Fin r → Ω) b.1).matrix_prod_eq_lem_10 (matrixMatrixDef_2 b.1) r (Pi.basisFun Ω (Fin r)) 1
      (lin_indep_sum_exists_lem_10 b.1)
    have he : (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • Pi.basisFun Ω (Fin r) j) =
        Pi.basisFun Ω (Fin r) := by
      funext i
      simp [Matrix.one_apply]
    rw [he, Matrix.det_one, map_one] at h
    exact h
  simp only [core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_146]
  exact (hA.mean L Ω t hB).val_fld_2324.mvpoly_poly_eq_lem_20

end ConvexMeasureNs240

section PolynomialRingsNs2126

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0} {e : Fin r → V}

theorem sum_le_lem_1388 (hM : ArtinGaloisStruct332 L t) (hT : PolynomialRingsNs2126 N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) (b : ArtinGaloisDefsNs6 L t) (a : Fin r → Ω)
    (i : Fin r) : b.1 (a i) ≤ ν' b (∑ l, a l • j (e l)) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  have hs : ∑ l, a l • j (e l) = j (∑ l, σ.symm (a l) • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT.mvpoly_poly_eq_lem_416, AlgEquiv.apply_symm_apply]
  rw [hs, hT.conj b b' hb']
  calc b.1 (a i) = b'.1 (σ.symm (a i)) := by rw [hb' (σ.symm (a i)), AlgEquiv.apply_symm_apply]
    _ ≤ _ := hH b' (fun l => σ.symm (a l)) i

theorem artin_galois_mem_lem_718 (N : CoreArithmeticNs172 L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem exp_le_lem_412 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (c : L) : σ (algebraMap L Ω c) = algebraMap L Ω c :=
  σ.commutes ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem exp_le_lem_52 (hM : ArtinGaloisStruct332 L t) (b : ArtinGaloisDefsNs6 L t) {d : Ω} (hd : d ∈ N.1) (h1 : b.1 d < 1) :
    (b.1 d : ℝ) ≤ Real.exp (-b.tensor_liouville_prop_lem_2 N) := by
  by_cases h0 : d = 0
  · simp only [h0, Valuation.map_zero, NNReal.coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨-, -, hn⟩ := hM.deriv_norm_eventually_lem N b
  obtain ⟨n, hn⟩ := hn d hd
  have h_lt_hyp_1746 : (0 : ℝ) < b.1 d :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h0))
  have hlt : (b.1 d : ℝ) < 1 := by exact_mod_cast h1
  have hlg : 0 < matrixLinearDef_900 (b.1 d) := by
    unfold matrixLinearDef_900
    have := Real.log_neg h_lt_hyp_1746 hlt
    linarith
  have hpos := (hM.deriv_norm_eventually_lem N b).1
  rw [hn] at hlg
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Int.cast_pos.mp core_arithmetic_le_lem_1142
    exact_mod_cast this
  have IsSumExistsPred28 : b.tensor_liouville_prop_lem_2 N ≤ matrixLinearDef_900 (b.1 d) := by
    rw [hn]
    nlinarith
  unfold matrixLinearDef_900 at IsSumExistsPred28
  calc (b.1 d : ℝ) = Real.exp (Real.log (b.1 d)) := (Real.exp_log h_lt_hyp_1746).symm
    _ ≤ Real.exp (-b.tensor_liouville_prop_lem_2 N) := Real.exp_le_exp.mpr (by linarith)

theorem exp_le_lem_238 (hM : ArtinGaloisStruct332 L t) (b : ArtinGaloisDefsNs6 L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {g : Ω}
    (hg : g ∈ N.1) (h1 : b.1 g ≤ 1) : (b.1 (g - σ g) : ℝ) ≤ Real.exp (-b.tensor_liouville_prop_lem_2 N) := by
  obtain ⟨c, hc⟩ := hM.residue b g h1
  have hd : g - algebraMap L Ω c ∈ N.1 := N.1.sub_mem hg (artin_galois_mem_lem_718 N c)
  have artin_galois_eq_lem_3870 : σ (g - algebraMap L Ω c) = σ g - algebraMap L Ω c := by rw [map_sub, exp_le_lem_412]
  have he : g - σ g = (g - algebraMap L Ω c) - σ (g - algebraMap L Ω c) := by rw [artin_galois_eq_lem_3870]; ring
  have h3 := exp_le_lem_52 hM b hd hc
  have h2 : (b.1 (σ (g - algebraMap L Ω c)) : ℝ) ≤ Real.exp (-b.tensor_liouville_prop_lem_2 N) := by rw [hcol _ hd]; exact h3
  rw [he]
  have := Valuation.map_sub b.1 (g - algebraMap L Ω c) (σ (g - algebraMap L Ω c))
  calc (b.1 ((g - algebraMap L Ω c) - σ (g - algebraMap L Ω c)) : ℝ)
      ≤ ((max (b.1 (g - algebraMap L Ω c)) (b.1 (σ (g - algebraMap L Ω c))) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
    _ ≤ _ := by rw [NNReal.coe_max]; exact max_le h3 h2

variable (N σ) in
def expDef_38 (b : ArtinGaloisDefsNs6 L t) : ℝ≥0 := ⟨Real.exp (-IsMatrixLinearMemPred78 N σ b), (Real.exp_pos _).le⟩

theorem exp_eq_lem_116 (b : ArtinGaloisDefsNs6 L t) : (expDef_38 N σ b : ℝ) = Real.exp (-IsMatrixLinearMemPred78 N σ b) := rfl

theorem matrix_linear_lt_lem_272 (b : ArtinGaloisDefsNs6 L t) : matrixLinearDef_900 (expDef_38 N σ b) = IsMatrixLinearMemPred78 N σ b := by
  simp [matrixLinearDef_900, exp_eq_lem_116]

theorem exp_sum_le_lem_22 (b : ArtinGaloisDefsNs6 L t) : 0 < expDef_38 N σ b :=
  NNReal.coe_pos.mp (Real.exp_pos _)

theorem matrix_linear_le_of_sum_lem (hM : ArtinGaloisStruct332 L t) (hT : PolynomialRingsNs2126 N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : ArtinGaloisDefsNs6 L t) (p : V × V') (hp : p ∈ core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) (i : Fin r) :
    b.1 ((C p.1 - C' p.2) i) ≤ expDef_38 N σ b := by
  rw [← NNReal.coe_le_coe, exp_eq_lem_116]
  rcases hp with ⟨⟨g, h_le_hyp_7400, hg⟩, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have hp2 : p.2 = ∑ l, σ (g l) • j (e l) := by
      rw [h2, hg, map_sum]
      exact Finset.sum_congr rfl fun l _ => hT.mvpoly_poly_eq_lem_416 _ _
    have hb1 : b.1 (g i) ≤ 1 := (hH b g i).trans (hg ▸ h3)
    have hb2 : b.1 (σ (g i)) ≤ 1 := (sum_le_lem_1388 hM hT hH b (fun l => σ (g l)) i).trans (hp2 ▸ h4)
    rw [hp2, hg, hC, hC' (fun l => σ (g l)), Pi.sub_apply]
    unfold IsMatrixLinearMemPred78
    split_ifs with hcol
    · exact exp_le_lem_238 hM b hcol (h_le_hyp_7400 i) hb1
    · rw [neg_zero, Real.exp_zero]
      have := Valuation.map_sub b.1 (g i) (σ (g i))
      exact_mod_cast this.trans (max_le hb1 hb2)
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    simp only [Function.comp_apply] at ha'
    have hb1 : b.1 (a i) ≤ ν b p.1 := ha ▸ hH b a i
    have hb2 : b.1 (a' i) ≤ ν' b p.2 := ha' ▸ sum_le_lem_1388 hM hT hH b a' i
    rw [← ha, ← ha', hC, hC', Pi.sub_apply]
    have := (Valuation.map_sub b.1 (a i) (a' i)).trans (max_le_max hb1 hb2)
    exact le_trans (by exact_mod_cast this) h3

theorem matrix_linear_le_of_submodule_sum_lem (hM : ArtinGaloisStruct332 L t) (hG : IsSubadditiveTensorNorm) (hT : PolynomialRingsNs2126 N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : ArtinGaloisDefsNs6 L t) (h_mem_hyp_2074 : Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e) (v : V × V')
    (core_arithmetic_eq_lem_15176 : v ∈ both Ω j e) :
    matrixMatrixDef_2 b.1 ((C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V') v) ≤
      expDef_38 N σ b * matrixLinearDef_206 N σ j ν ν' e b v := by
  refine (hG Ω (V × V') (Fin r → Ω) (Fin r → Ω) b.1 (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b)).1 (matrixMatrixDef_2 b.1) ⊤ _
    (expDef_38 N σ b) ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, lin_indep_sum_exists_lem_10 b.1⟩
    (fun p hp => ⟨Submodule.mem_top, Finset.sup_le fun i _ => ?_⟩) v (h_mem_hyp_2074 ▸ core_arithmetic_eq_lem_15176)
  exact matrix_linear_le_of_sum_lem hM hT hH hC hC' b p hp i

end PolynomialRingsNs2126

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2408
