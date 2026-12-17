module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

private theorem aeval_of_mvpoly_lem_47 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 b (f i)) : aux_sym_388 (a + a * b) (aeval f P) :=
  (aux_lem_31905 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem aux_sym_6714 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : aux_sym_388 a P) :
    aux_sym_388 b P :=
  (aux_lem_31905 σ σ a b P P).1 hab hP

private theorem mvpoly_lem_226 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : aux_sym_388 b (X i : MvPolynomial σ ℤ) :=
  aux_sym_6714 hb ((aux_lem_31905 σ σ b b (X i) (X i)).2.2.1 i)

private theorem aeval_eq_of_mvpoly_lem_95 {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem alg_hom_aeval_of_mvpoly_lem {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem aux_lem_6323 {g M : ℕ} {θ : S.k} (hS : S.AuxNs3915 g θ) (h_step_56129 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, aux_sym_388 M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (aux_sym_10624 e aux_sym_8218 v : Fin (S.r + 1) → S.E)
    (h_step_9736 : ∀ i, aux_sym_8218 i = aeval (Sum.elim e aux_sym_10624) (S.G.law j₀ i))
    (aux_sym_6589 : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e aux_sym_8218) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim aux_sym_10624 e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, aux_sym_388 (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ aux_sym_2916 : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, aux_sym_388 (5 * M ^ 4) aux_sym_2916 ∧
        aeval W aux_sym_2916 = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (aux_sym_8218 i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq h_step_12378 using hL
  let aux_sym_10993 : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let h_step_60 : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (aux_sym_10993 none) (Sum.elim u w)) (q j l)
  let aux_sym_1384 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => aux_sym_10993 (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => aux_sym_10993 (some (Sum.inr (Sum.inl l)))
  let h_step_15001 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_step_60 j₀ l aux_sym_1384 xU
  let aux_sym_8046 : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => aux_sym_10993 (some (Sum.inl i))) (A m)
  let aux_sym_10412 := aux_sym_8046 fun l => h_step_60 j₁ l aux_sym_1384 h_step_15001
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_step_60 j₂ l (aux_sym_8046 fun l' => h_step_60 j₁ l' (fun i => X (Sum.inl i)) h_step_15001) aux_sym_10412
  have hq' : ∀ j l, aux_sym_388 M (q j l) := fun j l => aux_sym_6714 h_step_56129 (hq j l)
  have h_step_25479 : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, aux_sym_388 b (u i)) → (∀ i, aux_sym_388 b (w i)) →
      aux_sym_388 (M + M * b) (h_step_60 j l u w) := by
    intro b hb j l u w hu hw
    refine aeval_of_mvpoly_lem_47 (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact mvpoly_lem_226 hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, aux_sym_388 b (u i)) → ∀ m, aux_sym_388 (M + M * b) (aux_sym_8046 u m) := by
    intro b hb u hu m
    refine aeval_of_mvpoly_lem_47 (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact mvpoly_lem_226 hb _
  have h_step_28655 : ∀ i, aux_sym_388 (M + M * 1) (h_step_15001 i) := fun i =>
    h_step_25479 le_rfl j₀ i aux_sym_1384 xU (fun _ => mvpoly_lem_226 le_rfl _) fun _ => mvpoly_lem_226 le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, aux_sym_388 (M + M * (M + M * 1)) (h_step_60 j₁ i aux_sym_1384 h_step_15001) := fun i =>
    h_step_25479 hb1 j₁ i aux_sym_1384 h_step_15001 (fun _ => mvpoly_lem_226 hb1 _) h_step_28655
  have h_step_48525 : ∀ i, aux_sym_388 (M + M * (M + M * 1)) (h_step_60 j₁ i (fun i => X (Sum.inl i)) h_step_15001) := fun i =>
    h_step_25479 hb1 j₁ i _ h_step_15001 (fun _ => mvpoly_lem_226 hb1 _) h_step_28655
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, aux_sym_388 (M + M * (M + M * (M + M * 1))) (aux_sym_10412 m) := haU hb2 _ h1
  have h2' : ∀ m, aux_sym_388 (M + M * (M + M * (M + M * 1))) (aux_sym_8046 (fun l' => h_step_60 j₁ l' (fun i => X (Sum.inl i)) h_step_15001) m) :=
    haU hb2 _ h_step_48525
  have h_step_52102 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, aux_sym_388 (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => h_step_25479 h_step_52102 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => aux_sym_6714 hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (aux_lem_31905 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (aux_sym_6714 hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set h_step_46092 := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : h_step_46092 (aux_sym_10993 none) = algebraMap S.k R θ := by
      simp [h_step_46092, aux_sym_10993, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        h_step_46092 (h_step_60 j l u w) = aeval (Sum.elim (fun i => h_step_46092 (u i)) fun i => h_step_46092 (w i)) (S.G.law j l) := by
      intro j l u w
      rw [alg_hom_aeval_of_mvpoly_lem S (h_step_12378 j l)]
      change h_step_46092 (aeval _ (q j l)) = _
      rw [aeval_eq_of_mvpoly_lem_95]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, h_step_46092 (aux_sym_8046 u m) = aeval (Sum.elim (fun i => h_step_46092 (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change h_step_46092 (aeval _ (A m)) = _
      rw [aeval_eq_of_mvpoly_lem_95]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [h_step_46092, aux_sym_10993, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have h_step_16497 : ∀ i, h_step_46092 (h_step_15001 i) = algebraMap S.E R (aux_sym_8218 i) := by
      intro i
      rw [hF, h_step_9736 i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [h_step_46092, aux_sym_1384, xU, aux_sym_10993, hW]
    have hv' : ∀ m, h_step_46092 (aux_sym_10412 m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, aux_sym_6589 m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_step_46092, aux_sym_1384, aux_sym_10993, hW]
        · exact h_step_16497 i
      · rfl
    change h_step_46092 (h_step_60 j₂ l _ aux_sym_10412) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_step_46092]
        · exact h_step_16497 i
      · rfl
    · exact hv' m

end AuxNs3019.AuxNs3294.AuxNs3869
