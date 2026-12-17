module
public import Proofs.MvPolynomial.MvpolyMatrixDet82

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev subalgebraDef_35 (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def subringDef_8 (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev aux_decl_31 (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def aux_sym_124 (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (aux_decl_31 w).map (aux_sym_1546 k) ⊔ Ideal.span {aux_sym_1546 k u - C ω}

structure AuxNs400 (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, aux_sym_388 g (base k)) ∧ aux_sym_388 g prim ∧
    (∀ l, AuxNs4315 g (eqn l) ∧ AuxNs4315 g (num l)) ∧ AuxNs4315 g minimal ∧ aux_sym_388 g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  fld_1134 : 0 < lead
  poly_fld_4 : ∀ l, (eqn l).Monic
  aeval_eval_fld_3 : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ aux_decl_31 w
  poly_fld_13 : minimal.Monic
  mvpoly_poly_fld : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ aux_decl_31 w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ aux_decl_31 w
end

def AuxNs5196 (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ aux_sym_388 g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def auxDef_520 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.AuxStruct302 g w →
  Nonempty (AuxNs400 (G g) w)

def AuxNs110 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.AuxStruct302 g w →
  AuxNs5196 (G g) (aux_decl_31 w)

def AuxNs5668 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.AuxStruct302 g w → E.AuxStruct302 g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    aux_sym_270 (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def AuxNs112 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.AuxStruct302 g w → E.AuxStruct302 g v → E.AuxStruct302 g x → card κ ≤ g →
  (∃ a : κ → subalgebraDef_35 w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, aux_sym_388 (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def auxDef_277 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.AuxStruct302 g w → E.AuxStruct302 g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, aux_sym_388 (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → subringDef_8 N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → subringDef_8 N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def auxDef_8685 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.AuxStruct302 g w → E.AuxStruct302 g z → Algebra.FormallySmooth (subalgebraDef_35 w) (Algebra.adjoin (subalgebraDef_35 w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (subringDef_8 N w) (Algebra.adjoin (subringDef_8 N w) (Set.range z))

def mvpolyPolyComplexDef_35 : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → AuxNs4315 g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def mvpolyPolyIdealDef_8 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.AuxStruct302 g w → aux_sym_388 g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ aux_decl_31 w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (aux_sym_124 w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (aux_sym_124 w u ω).IsPrime ∧
    ∀ h, aux_sym_388 g h → h ∉ aux_decl_31 w → aux_sym_1546 k h ∉ aux_sym_124 w u ω ∧ ∀ h', aux_sym_388 g h' →
      (∀ x ∈ subalgebraDef_35 w, aeval w h' * x / aeval w h ∈ subalgebraDef_35 w → x / aeval w h ∈ subalgebraDef_35 w) →
        ∀ x, aux_sym_1546 k h' * x ∈ aux_sym_124 w u ω ⊔ Ideal.span {aux_sym_1546 k h} → x ∈ aux_sym_124 w u ω ⊔ Ideal.span {aux_sym_1546 k h}

def AuxNs101 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.AuxStruct302 g w →
  ∃ z : Fin (G g) → E.K, E.AuxStruct302 (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (subalgebraDef_35 w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (subalgebraDef_35 w) x → x ∈ Submodule.span (subalgebraDef_35 w) (Set.range z)

section AuxNs6470
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def aux_sym_6159 (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def mvpolySubalgebraDef (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def aux_decl_480 (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end AuxNs6470

def mvpolyLocalizationSubalgebraDef (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def mvpolyTraceLocalizationDef : Prop := mvpolyLocalizationSubalgebraDef fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ mvpolySubalgebraDef O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def mvpolySubalgebraDef_3 : Prop := mvpolyLocalizationSubalgebraDef fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = aux_decl_480 (mvpolySubalgebraDef O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (aux_sym_6159 O.toSubmodule → aux_sym_6159 O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def mvpolySubmoduleLinIndepDef : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, aux_sym_6159 (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def mvpolySubmoduleSubringDef : Prop := ∀ (E : AuxNs1828) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.AuxStruct302 g z → aux_sym_388 g D → D ≠ 0 → (O : Set E.K) = Submodule.span (subalgebraDef_35 E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (subalgebraDef_35 E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.AuxStruct302 (G g) z' ∧ (Submodule.span (subalgebraDef_35 E.y) (Set.range z') : Set E.K) =
    aux_decl_480 {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def AuxNs934 : Prop := AuxNs110 G ∧ AuxNs112 G ∧ auxDef_277 G ∧ auxDef_8685 G ∧ mvpolyPolyIdealDef_8 G ∧ AuxNs101 G

def AuxNs6858 : Prop := AuxNs32.AuxNs263 G ∧ AuxNs32.AuxNs990 G

def sumDef_178 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.AuxStruct302 g c → E.AuxStruct302 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.AuxStruct302 (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def intermediateFieldSumDef_2 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.AuxStruct302 g c → E.AuxStruct302 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def mvpolyCardAevalDef : Prop := ∀ (E : AuxNs1828) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  aux_sym_9536 g E.y (aeval E.y q) → aux_sym_388 (G g) q

def auxDef_14091 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs2804 G → AuxNs32.AuxNs595 G → sumDef_178 G'
def auxDef_12454 : Prop := ∀ G G', Lift G G' → AuxNs32.aux_sym_309 G → AuxNs32.AuxNs595 G → intermediateFieldSumDef_2 G'
def auxDef_3215 : Prop := ∀ G G', Lift G G' → mvpolyCardAevalDef G'
def AuxNs691 : Prop := ∀ G G', Lift G G' → AuxNs6858 G → sumDef_178 G → intermediateFieldSumDef_2 G → mvpolyCardAevalDef G →
  auxDef_520 G'
def auxDef_5113 : Prop := ∀ G G', Lift G G' → AuxNs403 G → auxDef_520 G → AuxNs110 G'
def auxDef_12797 : Prop := ∀ G G', Lift G G' → AuxNs6858 G → AuxNs5668 G'
def auxDef_14124 : Prop := ∀ G G', Lift G G' → AuxNs403 G → AuxNs110 G → AuxNs5668 G → AuxNs112 G'
def AuxNs2456 : Prop := ∀ G G', Lift G G' → AuxNs403 G → AuxNs110 G → AuxNs5668 G → auxDef_277 G'
def auxDef_441 : Prop := ∀ G G', Lift G G' → AuxNs403 G → AuxNs110 G → auxDef_8685 G'
def auxDef_4908 : Prop := ∀ G G', Lift G G' → auxDef_4815 G → mvpolyPolyComplexDef_35 G'
def auxDef_11584 : Prop := ∀ G G', Lift G G' → AuxNs6858 G → AuxNs403 G → auxDef_520 G → AuxNs110 G → AuxNs112 G →
  mvpolyPolyComplexDef_35 G → mvpolyPolyIdealDef_8 G'
def auxDef_1650 : Prop := mvpolyTraceLocalizationDef → ∀ G G', Lift G G' → AuxNs6858 G → auxDef_277 G → mvpolySubmoduleSubringDef G'
def auxDef_6484 : Prop := mvpolySubalgebraDef_3 → mvpolySubmoduleLinIndepDef → ∀ G G', AuxNs156 1 G G' → AuxNs6858 G → auxDef_520 G → mvpolySubmoduleSubringDef G →
  AuxNs101 G'

def auxDef_11990 : ℕ → ℕ := aux_sym_1727^[6] fun b => (b + 2) ^ (b + 2)

def AuxNs210 : Prop := mvpolyMatrixCardDef_8 ∧ aux_sym_8606 auxDef_11990 ∧ Computable auxDef_11990 ∧ (∀ g, auxDef_11990 g ≤ ack 11 (g + 5)) ∧
  AuxNs5983 auxDef_11990 fun G => AuxNs6858 G ∧ AuxNs403 G ∧ AuxNs934 G

end aux_sym_5167.AuxNs2876
