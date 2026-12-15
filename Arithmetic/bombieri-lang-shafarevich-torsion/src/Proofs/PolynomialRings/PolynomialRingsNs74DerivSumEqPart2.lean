module
public import Proofs.ArtinGalois.PolynomialRingsNs74PolynomialRingsNs1412
public import Proofs.PolynomialRings.PolynomialRingsNs74DerivSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66

namespace PolynomialRingsNs282

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (abelianHeightsDef_36 c x f) = abelianHeightsDef_36 (φ ∘ c) (φ ∘ x) f := by
  unfold abelianHeightsDef_36
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem poly_deriv_eq_of_mvpoly_lem_32 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (deriv_sum_eq_of_mvpoly_poly_lem_70 φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem witt_subspace_eq_lem_1732 (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.polynomialRingsDef_630 c t ϑ z l) = 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [MatrixLinearNs598.polynomialRingsDef_630, MatrixLinearNs598.MatrixLinearNs108, map_sub, map_div₀, map_mul, map_sum, poly_deriv_eq_of_mvpoly_lem_32, Function.comp_apply]

def mvpolyPolyDerivDef_40 (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  mvpolyPolyDef_1352 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative f) *
    mvpolyPolyDef_1352 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_of_mvpoly_poly_lem_48 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.MatrixLinearNs108 c t ϑ z f = ∑ k, z k * mvpolyPolyDerivDef_40 𝒮 c t ϑ k f := by
  simp only [MatrixLinearNs598.MatrixLinearNs108, mvpolyPolyDerivDef_40, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_216 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ z l = ∑ k, z k * (mvpolyPolyDerivDef_40 𝒮 c t ϑ k (𝒮.A l) / mvpolyPolyDef_1352 c t ϑ (𝒮.A l) -
      mvpolyPolyDerivDef_40 𝒮 c t ϑ k 𝒮.B / mvpolyPolyDef_1352 c t ϑ 𝒮.B) := by
  simp only [MatrixLinearNs598.polynomialRingsDef_630, sum_eq_of_mvpoly_poly_lem_48, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_660 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.polynomialRingsDef_630 c t ϑ (w b) l := by
  simp only [sum_eq_lem_216, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem polynomial_rings_eq_lem_6026 (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular2 c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.artinGaloisDef_50 c t ϑ l) / 𝒮.artinGaloisDef_50 c t ϑ l = 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hA : mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [MatrixLinearNs598.artinGaloisDef_50, h0])
  have hxl := hx l
  have key : 𝒮.artinGaloisDef_50 c t ϑ l * mvpolyPolyDef_1352 c t ϑ 𝒮.B = mvpolyPolyDef_1352 c t ϑ (𝒮.A l) := by
    simp [MatrixLinearNs598.artinGaloisDef_50, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [MatrixLinearNs598.polynomialRingsDef_630, ← polynomial_rings_eq_lem_3750 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end PolynomialRingsNs282

theorem polynomial_rings_eq_lem_5450 : IsArtinGaloisEqPred1702 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have val_fld_2606 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let h_step_hyp_49074 : κ := ⟨ϑ, val_fld_2606⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have h_step_hyp_3914 : φ h_step_hyp_49074 = ϑ := rfl
  have zmodDef_48 : ∀ f, φ (mvpolyPolyDef_1352 c' t' h_step_hyp_49074 f) = mvpolyPolyDef_1352 c t ϑ f := fun f => by
    rw [PolynomialRingsNs282.poly_deriv_eq_of_mvpoly_lem_32]; rfl
  have h_step_hyp_46074 : ∀ l, φ (𝒮.artinGaloisDef_50 c' t' h_step_hyp_49074 l) = 𝒮.artinGaloisDef_50 c t ϑ l := fun l => by
    simp only [MatrixLinearNs598.artinGaloisDef_50, map_div₀, zmodDef_48]
  obtain ⟨h1, h2, h3⟩ := hreg
  have h_step_hyp_34394 : 𝒮.Regular2 c' t' h_step_hyp_49074 := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [zmodDef_48, h1, map_zero]
    · rw [← zmodDef_48, h, map_zero]
    · rw [← h_step_hyp_46074, h, map_zero]
  let x : σ → κ := fun i => 𝒮.artinGaloisDef_50 c' t' h_step_hyp_49074 (.inl i)
  have h_step_hyp_57838 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact h_step_hyp_46074 (.inl i))
  have h_step_hyp_32398 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := h_step_hyp_57838.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset h_step_hyp_32398.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => h_step_hyp_34394.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (h_step_hyp_57838.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, PolynomialRingsNs282.sum_eq_lem_660]
  have matrix_linear_le_lem_796 : ∀ b, 𝒮.polynomialRingsDef_630 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← h_step_hyp_3914, ← PolynomialRingsNs282.witt_subspace_eq_lem_1732]
    have h := PolynomialRingsNs282.polynomial_rings_eq_lem_6026 𝒮 ((D b).restrictScalars ℤ) c' t' h_step_hyp_49074 h_step_hyp_34394 (.inl i)
    change (D b) (x i) / x i = 𝒮.polynomialRingsDef_630 c' t' h_step_hyp_49074 (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [matrix_linear_le_lem_796, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
