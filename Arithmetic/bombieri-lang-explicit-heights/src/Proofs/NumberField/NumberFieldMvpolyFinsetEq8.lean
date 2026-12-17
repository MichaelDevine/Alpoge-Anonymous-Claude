import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section
namespace aux_sym_5167.AuxNs409
open NumberField Height MvPolynomial Module AuxNs2565

private def split {τ : Type} [DecidableEq τ] (D : Finset τ) : {s // s ∉ D} ⊕ D ≃ τ where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun l := if h : l ∈ D then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  left_inv := by rintro (⟨l, h⟩ | ⟨l, h⟩) <;> simp [h]
  right_inv l := by by_cases h : l ∈ D <;> simp [h]

private lemma aux_eq_lem_8657 {ι ι' M : Type} [AddCommMonoid M] (f : ι → ι') (w : ι' → M) (u : ι →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index, add_smul]

private lemma of_mvpoly_lem_327 {ι ι' B : Type} [DecidableEq B] {β : ι → B} {β' : ι' → B} {n : ℕ} {f : ι → ι'}
    (hf : Function.Injective f) (hβ : ∀ l, β' (f l) = β l) {P : MvPolynomial ι ℤ} (hP : aux_sym_270 β n P) :
    aux_sym_270 β' n (rename f P) := by
  classical
  obtain ⟨⟨k, hk⟩, aux_sym_8921, hc⟩ := hP
  refine ⟨⟨k, fun {d} hd => ?_⟩, ?_, fun α => ?_⟩
  · rw [← MvPolynomial.mem_support_iff, support_rename_of_injective hf, Finset.mem_image] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    rw [aux_eq_lem_8657]
    convert hk (MvPolynomial.mem_support_iff.mp hu) using 3
    funext l
    simp [hβ]
  · exact (totalDegree_rename_le f P).trans aux_sym_8921
  · by_cases hα : α ∈ (rename f P).support
    · rw [support_rename_of_injective hf, Finset.mem_image] at hα
      obtain ⟨u, -, rfl⟩ := hα
      rw [coeff_rename_mapDomain f hf]
      exact hc u
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp

section Transport
variable {τ ι F : Type} [Field F]

private lemma mvpoly_aeval_lem_67 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) (l : ι) :
    aeval (x ∘ g) (pderiv l (rename g.symm P)) = aeval x (pderiv (g l) P) := by
  conv_lhs => rw [← g.symm_apply_apply l]
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [pderiv_rename g.symm.injective, aeval_rename, hx]

private lemma aeval_eq_of_mvpoly_lem_123 (g : ι ≃ τ) (x : τ → F) (P : MvPolynomial τ ℤ) :
    aeval (x ∘ g) (rename g.symm P) = aeval x P := by
  have hx : (x ∘ g) ∘ g.symm = x := by
    funext t
    simp
  rw [aeval_rename, hx]

private lemma aux_eq_lem_5691 {σ : Type} [Fintype σ] [DecidableEq σ] (g : ι → τ) (Λ : Set τ) (x : τ → F)
    (w : σ → τ → F) (I J : σ → ι) :
    matrixDef_211 (g ⁻¹' Λ) (x ∘ g) (fun s => w s ∘ g) I J = matrixDef_211 Λ x w (g ∘ I) (g ∘ J) := rfl

variable [NumberField F]

private lemma aux_eq_lem_7933 {B : Type} (g : ι ≃ τ) (β : τ → B) (x : τ → F) (b : B) :
    numberFieldDef_113 (β ∘ g) (x ∘ g) b = numberFieldDef_113 β x b := by
  unfold numberFieldDef_113
  exact logHeight_comp_equiv (g.subtypeEquiv fun _ => Iff.rfl) (fun l : {l // β l = b} => x l)

private lemma aux_eq_lem_12388 {B : Type} (g : ι ≃ τ) (β : τ → B) (Λ : Set τ) (x : τ → F) :
    numberFieldIdealLogDef_6 (β ∘ g) (g ⁻¹' Λ) (x ∘ g) = numberFieldIdealLogDef_6 β Λ x := by
  unfold numberFieldIdealLogDef_6
  congr! 3 with w
  constructor
  · rintro ⟨l, hl, l', h1, h2⟩
    exact ⟨g l, hl, g l', h1, h2⟩
  · rintro ⟨l, hl, l', h1, h2⟩
    refine ⟨g.symm l, by simpa using hl, g.symm l', by simpa using h1, by simpa using h2⟩

end Transport

theorem aux_lem_8751 : numberFieldMvpolyFinrankDef_49 := by
  intro aux_sym_889 𝒟 e B C hG τ F _ _ _ _ β x n S v Λ aux_sym_6589 hp hcard aux_sym_8921 hΛ
  let g := split S.D
  have hG' := hG n {s // s ∉ S.D} S.D Bool (β ∘ g) (fun i => rename g.symm (S.R i.1)) (g ⁻¹' Λ)
    (hp.imp_right fun h => by simp [h]) (by rw [Fintype.card_congr g]; exact hcard)
    (fun i => of_mvpoly_lem_327 g.symm.injective (fun l => by simp) (S.small i.1 i.2)) F (x ∘ g)
    (fun s => v s.1 ∘ g) aux_sym_8921 (fun l hl => hΛ _ hl) (fun i => by rw [aeval_eq_of_mvpoly_lem_123]; exact S.zero i.1 i.2)
    (by
      convert S.jacobian using 2
      funext i j
      exact mvpoly_aeval_lem_67 g x _ _)
    (fun s t => by
      have := (aux_sym_6589 s.1 s.2).1 t.1 t.2
      simpa [g, split, Subtype.ext_iff] using this)
    (fun s i => by
      simp only [Function.comp_apply, mvpoly_aeval_lem_67]
      exact (Equiv.sum_comp g (fun l => v s.1 l * aeval x (pderiv l (S.R i.1)))).trans ((aux_sym_6589 s.1 s.2).2 i.1 i.2))
  rcases hG' with ⟨H, h_step_8519, hHs, h_step_39941⟩ | hle
  · refine Or.inl ⟨rename Subtype.val H, fun h => h_step_8519 (rename_injective _ Subtype.val_injective (by simpa using h)),
      of_mvpoly_lem_327 Subtype.val_injective (fun _ => rfl) hHs, fun l hl => ?_, by rw [aeval_rename]; exact h_step_39941⟩
    obtain ⟨s, -, rfl⟩ := mem_vars_rename _ _ hl
    exact s.2
  · refine Or.inr ?_
    let E : {p : ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) × ({s // s ∉ S.D} → {s // s ∉ S.D} ⊕ S.D) //
        (β ∘ g) ∘ p.1 = (β ∘ g) ∘ .inl ∧ (β ∘ g) ∘ p.2 = (β ∘ g) ∘ .inl} ≃
        {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) // β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} :=
      ((Equiv.arrowCongr (.refl _) g).prodCongr (Equiv.arrowCongr (.refl _) g)).subtypeEquiv fun _ => Iff.rfl
    have h_step_31574 : ∑ s, numberFieldDef_113 (β ∘ g) (x ∘ g) ((β ∘ g) (.inl s)) =
        ∑ s : {s // s ∉ S.D}, numberFieldDef_113 β x (β s.1) :=
      Finset.sum_congr rfl fun s _ => aux_eq_lem_7933 g β x _
    have aux_sym_3246 : ∑ b, numberFieldDef_113 (β ∘ g) (x ∘ g) b = ∑ b, numberFieldDef_113 β x b :=
      Finset.sum_congr rfl fun b _ => aux_eq_lem_7933 g β x b
    rw [h_step_31574, aux_sym_3246, aux_eq_lem_12388] at hle
    rw [← logHeight_comp_equiv E]
    exact hle

end aux_sym_5167.AuxNs409
