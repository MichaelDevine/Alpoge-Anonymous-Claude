module
public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct26

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety

variable {F : Type} [Field F]

private def mvpolyPolyDef_444 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma schemes_curves_eq_lem_2774 {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue P U s = mvpolyPolyDef_444 P U hP s := by
  simp only [sectionValue, hP, ↓reduceDIte]
  rfl

private lemma schemes_curves_eq_of_scheme_lem_626 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    sectionValue P W (Y.presheaf.map (homOfLE hWU).op s) = sectionValue P U s := by
  rw [schemes_curves_eq_lem_2774 P W hW, schemes_curves_eq_lem_2774 P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [mvpolyPolyDef_444, ← hc]
  rfl

private def schemesCurvesDef_446 (A : AbelianVariety F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma schemes_curves_eq_lem_1384 (A : AbelianVariety F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (schemesCurvesDef_446 A W a) =
      algebraMap F A.SchemesCurvesStruct8 a := by
  rw [schemesCurvesDef_446, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma schemes_curves_eq_lem_2170 (A : AbelianVariety F) {σ : F →+* ℂ}
    (P : specOver σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : sectionValue P.left W (schemesCurvesDef_446 A W a) = σ a := by
  rw [schemesCurvesDef_446, schemes_curves_eq_of_scheme_lem_626 _ _ hW, schemes_curves_eq_lem_2774 _ ⊤ le_top]
  have hw := Over.w P
  simp only [mvpolyPolyDef_444, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma schemes_curves_le_of_scheme_lem_88 {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma schemes_curves_eq_lem_30 (A : AbelianVariety F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma schemes_curves_prop_of_sum_lem_8 (A : AbelianVariety F) {σ : F →+* ℂ} {m : ℕ}
    (Q : specOver σ ⟶ A.toOver) {f : A.SchemesCurvesStruct8} {e : Fin m → A.SchemesCurvesStruct8}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.SchemesCurvesStruct8 (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {IsComplexAnalyticMemPred2 : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (IsComplexAnalyticMemPred2 k)] {matrixLinearDef_1370 : ∀ k, Γ(A.toOver.left, IsComplexAnalyticMemPred2 k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (IsComplexAnalyticMemPred2 k) (matrixLinearDef_1370 k) = e k)
    (h_coeff_mem_hyp_6 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ IsComplexAnalyticMemPred2 k) :
    sectionValue Q.left U s = ∑ k, σ (a k) * sectionValue Q.left (IsComplexAnalyticMemPred2 k) (matrixLinearDef_1370 k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf IsComplexAnalyticMemPred2
  have hWU : W ≤ U := inf_le_left
  have h_mem_hyp_1310 : ∀ k, W ≤ IsComplexAnalyticMemPred2 k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (schemes_curves_le_of_scheme_lem_88 _ _ _ fun k _ => h_coeff_mem_hyp_6 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, schemesCurvesDef_446 A W (a k) * A.toOver.left.presheaf.map (homOfLE (h_mem_hyp_1310 k)).op (matrixLinearDef_1370 k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, schemes_curves_eq_lem_30, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, schemes_curves_eq_lem_1384, schemes_curves_eq_lem_30, hss]
  have core_arithmetic_eq_lem_15176 := congrArg (mvpolyPolyDef_444 Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at core_arithmetic_eq_lem_15176
  rw [← schemes_curves_eq_of_scheme_lem_626 Q.left hWU hQW, schemes_curves_eq_lem_2774 Q.left W hQW, core_arithmetic_eq_lem_15176]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← schemes_curves_eq_lem_2774 _ _ hQW, ← schemes_curves_eq_lem_2774 _ _ hQW,
    schemes_curves_eq_of_scheme_lem_626 _ _ hQW, schemes_curves_eq_lem_2170 _ _ _ hQW]

private lemma sum_eq_lem_2094 (A : AbelianVariety F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.points_2 σ) {V : Set (Fin n → ℂ)} {f : A.SchemesCurvesStruct8}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.SchemesCurvesStruct8} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.SchemesCurvesStruct8 (a k) * e k)
    (IsDiffOnDiffNormMemPred : A.SchemesCurvesConeNs ψ f h V) (MatrixLinearNs2648 : ∀ k, A.SchemesCurvesConeNs ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, artin_galois_eq_lem_4258⟩ := IsDiffOnDiffNormMemPred
  choose IsComplexAnalyticMemPred2 hUs matrixLinearDef_1370 hss h_step_hyp_2912 using MatrixLinearNs2648
  rw [(artin_galois_eq_lem_4258 z hz).2]
  simp only [fun k => (h_step_hyp_2912 k z hz).2]
  exact schemes_curves_prop_of_sum_lem_8 A (Additive.toMul (ψ z)) a hf hs (artin_galois_eq_lem_4258 z hz).1 hss
    fun k => (h_step_hyp_2912 k z hz).1

end AbelianVariety

open AbelianVariety

private lemma artin_galois_prop_lem_224 (hI : MatrixDetStruct42) (F : Type)
    [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : SchemesCurvesStruct122 t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.SchemesCurvesStruct8) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV coeff_ne_zero_of_val_lem hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV coeff_ne_zero_of_val_lem hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.SchemesCurvesStruct8 (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := sum_eq_lem_2094 A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV coeff_ne_zero_of_val_lem hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem schemes_curves_eq_lem_1214 : IsSchemesCurvesEqPred136 :=
  fun hI F _ A σ U t u N M hM hu hN => artin_galois_prop_lem_224 hI F A σ U t u N M hM hu hN

end Arithmetic2.AbelianHeights
