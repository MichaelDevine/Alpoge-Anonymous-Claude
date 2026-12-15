import Proofs.PolynomialRings.GeneralTypeCaseLocal2
import Proofs.CoreArithmetic.DCoreArithmeticStruct316

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.G

def CoreArithmeticNs2390 {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def CoreArithmeticNs2030 : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = Local2 K x O ∧ CoreArithmeticNs2390 B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, CoreArithmeticNs2390 B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def IsTensorLiouvilleExistsPred34 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (CombinatoricsGraphNs8 N K)), SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    IsFunctionField I x

def IsChart {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ Local2 K x O) ∧ IsDerivExistsPred14 D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ Local2 K x O) → O.valuation (IsDerivExistsPred14 D u') ≤ O.valuation (IsDerivExistsPred14 D u)

def IsPolynomialRingsPropPred32 (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), IsTensorLiouvilleExistsPred34 (K := K) n x → UniformBounds.ArtinGaloisNs1316 z D → Over K O → Q N n K R x D O

def IsMvpolyPolyPropPred138 : Prop := IsPolynomialRingsPropPred32 fun _ _ K R _ _ _ x D O => (∃ u, IsChart x D O u ∧
  ∀ m g, GT.Regular2 D m g → g / IsDerivExistsPred14 D u ^ m ∈ Local2 K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, Local2 K x O ⊆ O' → a ∈ O') → a ∈ Local2 K x O

def IsValLePred4 : Prop := IsPolynomialRingsPropPred32 fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  Generate K n x' ψ → IsChart x D O u → (∀ j, u' j ∈ Local2 K x' O) → O.valuation (IsDerivExistsPred14 D u') ≤ O.valuation (IsDerivExistsPred14 D u)

def IsPolynomialRingsEqPred1116 : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), IsTensorLiouvilleExistsPred34 (K := K) n x → IsTensorLiouvilleExistsPred34 (K := K) n x' → Generate K n x ψ → Generate K n x' ψ' →
  SameModel K x' ψ' → ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O

def PolyValStruct : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), UniformBounds.ArtinGaloisNs1316 z D → UniformBounds.IsMvpolyPolyValNeZeroPred K O w 0 → UniformBounds.MatrixLinearNs1134 O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (IsDerivExistsPred14 D u) < O.valuation (IsDerivExistsPred14 D w)

def IsPolyValExistsPred : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), CoreArithmeticNs2390 B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, CoreArithmeticNs2390 B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def IsPolynomialRingsEqPred1490 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), IsTensorLiouvilleExistsPred34 (K := K) 2 x → IsTensorLiouvilleExistsPred34 (K := K) 2 x' → Generate K 2 x' ψ' →
    ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O

def IsIdealEqPred8 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (CombinatoricsGraphNs8 N K)),
  IsCanonicallyPolarised n d I → IsGeneral n d I

def WittSubspaceNs224 : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (CombinatoricsGraphNs8 N K))) (T : Finset (Ideal (CombinatoricsGraphNs8 N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, Birational K I J) → ∃ T' : Finset (Ideal (CombinatoricsGraphNs8 N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), IsFunctionField I x ∧ IsFunctionField J x'

structure PolynomialRingsStruct178 : Prop extends D.CoreArithmeticStruct100 where
  wittDef_14 : IsPolynomialRingsNeZeroPred6
  val_fld_4908 : IsArtinGaloisLtPred80

structure AbelianHeightsStruct66 : Prop where
  val_fld_304 : PolynomialRingsStruct178 → CoreArithmeticNs2030
  chartAt : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138
  val_fld_4218 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4
  val_fld_2326 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4 → IsPolynomialRingsEqPred1116
  val_fld_1488 : PolynomialRingsStruct178 → PolyValStruct
  val_fld_2774 : PolynomialRingsStruct178 → IsPolyValExistsPred
  val_fld_5298 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4 → PolyValStruct → IsPolyValExistsPred → IsPolynomialRingsEqPred1490
  val_fld_2568 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsIdealEqPred8
  pick : PolynomialRingsStruct178 → WittSubspaceNs224
  inst : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → GeneralTypeCase.IsMvpolyPolyIdealLtPred

theorem ideal_prop_lem_46 (a : IsPolynomialRingsEqPred1116) (s : IsPolynomialRingsEqPred1490) (g : IsIdealEqPred8) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (CombinatoricsGraphNs8 N K), IsRigid n d I → IsGeneral n d I) ∧ ∀ (I J : Ideal (CombinatoricsGraphNs8 N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), IsRigid n d I → IsRigid n d J → IsFunctionField I x → IsFunctionField J x' → SameModel K x x' := by
  have gen : ∀ I : Ideal (CombinatoricsGraphNs8 N K), IsRigid n d I → IsGeneral n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (CombinatoricsGraphNs8 N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsRigid n d I → IsFunctionField I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (CombinatoricsGraphNs8 N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), IsRigid n d I → IsRigid n d J →
      IsFunctionField I x → IsFunctionField J x' → ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : IsTensorLiouvilleExistsPred34 (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : IsTensorLiouvilleExistsPred34 (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem matrix_linear_prop_lem_2180 (o : PolynomialRingsStruct178) (q : AbelianHeightsStruct66) : (FieldCase.General → Count2) ∧ (CoreArithmeticNs3902.General → ArtinGaloisNs2364) := by
  have h_eq_hyp_2768 := q.val_fld_304 o
  have h_eq_hyp_3590 := q.chartAt o h_eq_hyp_2768
  have h_eq_hyp_4364 := q.val_fld_4218 o h_eq_hyp_2768 h_eq_hyp_3590
  have h_eq_hyp_9070 := q.val_fld_2326 o h_eq_hyp_2768 h_eq_hyp_3590 h_eq_hyp_4364
  have h_eq_hyp_1796 := q.val_fld_1488 o
  have h_eq_hyp_2592 := q.val_fld_2774 o
  have h_eq_hyp_556 := q.val_fld_5298 o h_eq_hyp_2768 h_eq_hyp_3590 h_eq_hyp_4364 h_eq_hyp_1796 h_eq_hyp_2592
  have h_eq_hyp_1412 := q.val_fld_2568 o h_eq_hyp_2768
  have h_eq_hyp_9284 := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := ideal_prop_lem_46 h_eq_hyp_9070 h_eq_hyp_556 h_eq_hyp_1412 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := h_eq_hyp_9284 N K {I | IsRigid n d I ∧ GoodOutside n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := h_eq_hyp_9284 N K {I | IsRigid n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      SmoothCase.IsMvpolyPolyExistsPred292 n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end ProjectiveVarieties.G
