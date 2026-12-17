module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1449
open MvPolynomial NumberField Module

section h_step_23099
variable {k : Type} [Field k] {r : ℕ}

def aux_decl_431 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def mvpolyDef_99 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  aux_decl_431 (pderiv (Sum.inl m) (lam i)) * aux_decl_431 (lam o) - aux_decl_431 (lam i) * aux_decl_431 (pderiv (Sum.inl m) (lam o))

def mvpolyAevalSumDef_3 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (mvpolyDef_99 lam o i m) * D (x m)

def auxDef_4309 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def auxDef_5287 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def AuxNs499 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous auxDef_4309 d ∧ p.IsWeightedHomogeneous auxDef_5287 e

def mvpoly_aux_2 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent auxDef_5287 e (weightedHomogeneousComponent auxDef_4309 d p)

variable {ι₁ : Type} {m : ℕ}

def mvpolyDef_190 (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => aux_decl_431 (law j o) ^ 2 * X b ^ (2 * g - 2 * (aux_decl_431 (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def aux_sym_257 (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (aux_decl_431 (law j o)).totalDegree)

def mvpolySumDef_43 [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, aux_sym_257 g o law a j * mvpolyDef_99 (law j) o i l


theorem aeval_eq_of_mvpoly_lem_111 {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (aux_decl_431 p) = aeval (Sum.elim x x) p := by
  unfold aux_decl_431
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem mvpoly_le_lem_186 {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (aux_decl_431 p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold aux_decl_431
  rw [hh]
  exact totalDegree_rename_le _ _

theorem AuxNs499.aux_lem_515 {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : AuxNs499 p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [auxDef_4309, auxDef_5287]

theorem AuxNs499.of_mvpoly_lem_264 {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : AuxNs499 p d e) :
    (aux_decl_431 p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : aux_decl_431 p = rename (Sum.elim id id) p := by
    unfold aux_decl_431
    rw [hh]
  rw [this]
  exact hp.aux_lem_515.rename_isHomogeneous

end h_step_23099

def AuxNs2706 {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ aux_decl_970 p ≤ C * s

section Laws
variable (S : AuxNs1802) {m n : ℕ}

def mvpolyAevalDef_22 (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.AuxStruct13 S.E, P.AuxNs346 y

def mvpolyAevalDef_47 {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.AuxStruct13 S.E) x y, P.aux_sym_7508 σ → Q.aux_sym_7508 σ → P.AuxNs346 x → Q.AuxNs346 y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l)

end Laws
end AuxNs3019.AuxNs3294.AuxNs1449
