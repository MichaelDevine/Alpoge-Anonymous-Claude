import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
open SmoothCurve MvPolynomial

variable {A B A' B' : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing A'] [CommRing B'] [Algebra A' B']

theorem MatrixLinearNs66 : AbelianHeightsStateNs.MatrixLinearNs724 := AbelianHeightsStateNs.core_arithmetic_eq_lem_1518 (AbelianHeightsStateNs.core_arithmetic_eq_lem_1570 submodulePrimeDef_10
  (core_arithmetic_prop_lem_216.core_arithmetic_eq_lem_136 (SmoothCurve.core_arithmetic_prop_lem_2590.before core_arithmetic_eq_lem_15968)) MilnorWood.MatrixLinearNs110.WittSubspaceNs592)

theorem polynomial_rings_eq_lem_1872 {δ : Derivation A B B} (h : IsDualising δ) {M : Type} [AddCommGroup M] [Module A' M] [Module B' M]
    (D : Derivation A' B' M) (ρ : B →+* B') (zero : ∀ a, D (ρ (algebraMap A B a)) = 0) (u f : B) :
    ρ (δ u) • D (ρ f) = ρ (δ f) • D (ρ u) := by
  let _ : Module B M := Module.compHom M ρ
  let _ : Module A M := Module.compHom M (ρ.comp (algebraMap A B))
  have : IsScalarTower A B M := ⟨fun a b x => by
    change ρ (a • b) • x = ρ (algebraMap A B a) • ρ b • x
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let l : B →ₗ[A] M :=
    { toFun b := D (ρ b)
      map_add' a b := by simp
      map_smul' a b := by
        change D (ρ (a • b)) = ρ (algebraMap A B a) • D (ρ b)
        rw [Algebra.smul_def, map_mul, D.leibniz, zero, smul_zero, add_zero] }
  exact MatrixLinearNs66 A B δ h M (Derivation.mk' l fun a b => by
    change D (ρ (a * b)) = ρ a • D (ρ b) + ρ b • D (ρ a)
    rw [map_mul, D.leibniz]) u f

theorem polynomial_rings_eq_of_mvpoly_poly_lem_936 {n : ℕ} (e : A →+* A') (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) :
    jacobianWith (fun i => map e (f i)) (map e p) = map e (jacobianWith f p) := by
  rw [jacobianWith, jacobianWith, RingHom.map_det]
  congr 1
  ext1 i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [pderiv_map]

theorem convex_measure_le_lem_14 (e : A ≃+* A') (f : B ≃+* B') (h : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a))
    {δ : Derivation A B B} (hd : IsDualising δ) (hn : IsNodal δ) :
    ∃ δ' : Derivation A' B' B', IsDualising δ' ∧ IsNodal δ' ∧ ∀ b, δ' (f b) = f (δ b) := by
  obtain ⟨n, P, hP⟩ := hd
  have ev : ∀ p, aeval (fun i => f (P.val i)) (map (e : A →+* A') p) = f (aeval P.val p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [h]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]
  have artin_galois_eq_of_matrix_lem : Function.Surjective (map (σ := Fin (n + 1)) (e : A →+* A')) := map_surjective _ e.surjective
  let P' : Algebra.Presentation A' B' (Fin (n + 1)) (Fin n) :=
    { toGenerators := .ofSurjective (fun i => f (P.val i)) fun b => by
        obtain ⟨b, rfl⟩ := f.surjective b
        exact ⟨_, (ev (P.σ b)).trans (congrArg f (P.aeval_val_σ b))⟩
      relation i := map (e : A →+* A') (P.relation i)
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        refine le_antisymm (Ideal.span_le.2 ?_) fun q hq => ?_
        · rintro _ ⟨i, rfl⟩
          exact (ev _).trans (by rw [P.aeval_val_relation, map_zero])
        · obtain ⟨q, rfl⟩ := artin_galois_eq_of_matrix_lem q
          have : q ∈ Ideal.span (Set.range P.relation) := by
            rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
            exact f.injective (((ev q).symm.trans hq).trans (map_zero f).symm)
          have := Ideal.mem_map_of_mem (map (e : A →+* A')) this
          rwa [Ideal.map_span, ← Set.range_comp] at this }
  obtain ⟨δ', h'⟩ := (AbelianHeightsStateNs.core_arithmetic_eq_lem_2052.val_fld_5958 A' B').1 n P'
  have key : ∀ b, δ' (f b) = f (δ b) := fun b => by
    rw [← P.aeval_val_σ b, hP, ← ev, ← ev, ← polynomial_rings_eq_of_mvpoly_poly_lem_936]
    exact h' _
  refine ⟨δ', ⟨n, P', h'⟩, ?_, key⟩
  let _ : Algebra A A' := (e : A →+* A').toAlgebra
  let _ : Algebra A B' := ((algebraMap A' B').comp (e : A →+* A')).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq fun _ => rfl
  let g : B →ₐ[A] B' := { (f : B →+* B') with commutes' := h }
  have le : Ideal.span (Set.range δ) ≤ (Ideal.span (Set.range δ')).comap g := Ideal.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact Ideal.subset_span ⟨f b, key b⟩)
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ)) := hn
  have : Algebra.FormallyUnramified A (B' ⧸ Ideal.span (Set.range δ')) :=
    .of_surjective (Ideal.quotientMapₐ _ g le) (Ideal.quotientMap_surjective (H := le) f.surjective)
  exact .of_restrictScalars A A' _

end Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
