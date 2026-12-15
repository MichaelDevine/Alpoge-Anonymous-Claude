import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_414 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_458 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P) = ExplicitBounds.mvpolyPolyDef_56 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize, ExplicitBounds.mvpolyPolyDef_56]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize, ExplicitBounds.mvpolyPolyDef_56]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize, ExplicitBounds.mvpolyPolyDef_56]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_184 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P) = ExplicitBounds.mvpolyPolyDef_56 c y P := by
  exact polynomial_rings_eq_of_mvpoly_poly_lem_458 (RingHom.id S) c y P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_600 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P) = ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (ExplicitBounds.mvpolyPolyDef_56 c x P) = ExplicitBounds.mvpolyPolyDef_56 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.mvpolyPolyDef_56]
  | add P Q hP hQ => simp_all [ExplicitBounds.mvpolyPolyDef_56]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.mvpolyPolyDef_56]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_540 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (rename (Sum.map id k) P) = rename k (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P) := by
  simp only [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize, aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_414]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_98 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]
  | mul_X P i hP => simp_all [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]

end Substitution

section PolynomialRingsNs2322
variable {γ α β σ μ R : Type} [CommRing R]

def mvpolyPolyAbsDef_70 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1220 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (mvpolyPolyAbsDef_70 den num e u a E mon q) =
      ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8 (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c den) (fun l => ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ) = X v := fun v => by
    simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (P - Q) = ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P - ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c Q :=
    fun P Q => map_sub _ P Q
  have matrix_linear_le_lem_250 : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (P + Q) = ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P + ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (P * Q) = ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P * ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c Q :=
    fun P Q => map_mul _ P Q
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (P : MvPolynomial (γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) ℤ) (m : ℕ), ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c (P ^ m) = ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, hsub, hmul, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · cases b <;> simp only [mvpolyPolyAbsDef_70, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, hsub, hmul, deriv_coeff_nat_deg_le_lem_6, hX, polynomial_rings_eq_of_mvpoly_poly_lem_540]
  · simp only [mvpolyPolyAbsDef_70, ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, hsub, matrix_linear_le_lem_250, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      polynomial_rings_eq_of_mvpoly_poly_lem_98]
    simp

def IsMvpolyPolyAbsEqPred2 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_176 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (IsMvpolyPolyAbsEqPred2 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, eval_rename, IsMvpolyPolyAbsEqPred2, Function.comp_def]
  · simp [ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.mvpolyPolyAbsDef_8, eval_rename, IsMvpolyPolyAbsEqPred2, Function.comp_def]

end PolynomialRingsNs2322

end Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
