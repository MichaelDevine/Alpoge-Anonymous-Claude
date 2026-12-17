module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58
public import Proofs.Derivation.DerivationMvpolyPolyEq3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391

namespace AuxNs960

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem of_mvpoly_lem_168 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (aux_sym_636 c x f) = aux_sym_636 (φ ∘ c) (φ ∘ x) f := by
  unfold aux_sym_636
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem eq_of_mvpoly_poly_lem_26 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (mvpolyPolyEvalDef_14 c x Θ a) = mvpolyPolyEvalDef_14 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (of_mvpoly_lem_168 φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_16064 (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.auxDef_7086 c t ϑ z l) = 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [AuxNs1544.auxDef_7086, AuxNs1544.AuxNs336, map_sub, map_div₀, map_mul, map_sum, eq_of_mvpoly_poly_lem_26, Function.comp_apply]

def mvpolyDef_165 (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  mvpolyPolyEvalDef_14 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative f) *
    mvpolyPolyEvalDef_14 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_of_mvpoly_poly_lem_3 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.AuxNs336 c t ϑ z f = ∑ k, z k * mvpolyDef_165 𝒮 c t ϑ k f := by
  simp only [AuxNs1544.AuxNs336, mvpolyDef_165, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_62 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ z l = ∑ k, z k * (mvpolyDef_165 𝒮 c t ϑ k (𝒮.A l) / mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) -
      mvpolyDef_165 𝒮 c t ϑ k 𝒮.B / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B) := by
  simp only [AuxNs1544.auxDef_7086, sum_eq_of_mvpoly_poly_lem_3, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_223 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.auxDef_7086 c t ϑ (w b) l := by
  simp only [sum_eq_lem_62, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem eq_of_derivation_lem_643 (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.AuxNs315 c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.aux_sym_271 c t ϑ l) / 𝒮.aux_sym_271 c t ϑ l = 𝒮.auxDef_7086 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [AuxNs1544.aux_sym_271, h0])
  have hA : mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [AuxNs1544.aux_sym_271, h0])
  have hxl := hx l
  have key : 𝒮.aux_sym_271 c t ϑ l * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B = mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) := by
    simp [AuxNs1544.aux_sym_271, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [AuxNs1544.auxDef_7086, ← aux_lem_16938 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end AuxNs960

theorem aux_lem_24454 : auxDef_10907 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have aux_sym_4395 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let h_step_43419 : κ := ⟨ϑ, aux_sym_4395⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have h_step_3447 : φ h_step_43419 = ϑ := rfl
  have aux_sym_1515 : ∀ f, φ (mvpolyPolyEvalDef_14 c' t' h_step_43419 f) = mvpolyPolyEvalDef_14 c t ϑ f := fun f => by
    rw [AuxNs960.eq_of_mvpoly_poly_lem_26]; rfl
  have h_step_40667 : ∀ l, φ (𝒮.aux_sym_271 c' t' h_step_43419 l) = 𝒮.aux_sym_271 c t ϑ l := fun l => by
    simp only [AuxNs1544.aux_sym_271, map_div₀, aux_sym_1515]
  obtain ⟨h1, h2, h3⟩ := hreg
  have h_step_30317 : 𝒮.AuxNs315 c' t' h_step_43419 := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [aux_sym_1515, h1, map_zero]
    · rw [← aux_sym_1515, h, map_zero]
    · rw [← h_step_40667, h, map_zero]
  let x : σ → κ := fun i => 𝒮.aux_sym_271 c' t' h_step_43419 (.inl i)
  have h_step_51184 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact h_step_40667 (.inl i))
  have h_step_28557 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := h_step_51184.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset h_step_28557.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => h_step_30317.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (h_step_51184.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, AuxNs960.sum_eq_lem_223]
  have aux_sym_3753 : ∀ b, 𝒮.auxDef_7086 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← h_step_3447, ← AuxNs960.aux_lem_16064]
    have h := AuxNs960.eq_of_derivation_lem_643 𝒮 ((D b).restrictScalars ℤ) c' t' h_step_43419 h_step_30317 (.inl i)
    change (D b) (x i) / x i = 𝒮.auxDef_7086 c' t' h_step_43419 (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [aux_sym_3753, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
