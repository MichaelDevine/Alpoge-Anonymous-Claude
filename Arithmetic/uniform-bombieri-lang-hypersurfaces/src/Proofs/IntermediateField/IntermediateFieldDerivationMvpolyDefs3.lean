module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037
open MvPolynomial

structure AuxNs1828 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] AuxNs1828.field AuxNs1828.charZero AuxNs1828.fintype

def AuxNs1828.AuxStruct302 (E : AuxNs1828) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, aux_sym_9536 g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace AuxNs32
variable (G : ℕ → ℕ)

def AuxNs2804 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (a b : E.K), aux_sym_9536 g E.y a → aux_sym_9536 g E.y b →
  aux_sym_9536 (G g) E.y (a + b) ∧ aux_sym_9536 (G g) E.y (a * b) ∧ aux_sym_9536 (G g) E.y (-a) ∧ aux_sym_9536 (G g) E.y a⁻¹ ∧
    (∀ i, aux_sym_9536 (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → aux_sym_9536 (G g) E.y (m : E.K)

def aux_sym_309 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, aux_sym_9536 g E.y (w l)) → AuxNs6360 g w x → aux_sym_9536 (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, aux_sym_9536 g E.y (M i j)) →
    aux_sym_9536 (G g) E.y M.det

def AuxNs20 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.AuxStruct302 g z →
  Fintype.card E.τ < Fintype.card ι → aux_sym_6190 (G g) z

def auxDef_230 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.AuxStruct302 g z →
  ¬ AlgebraicIndependent ℚ z → aux_sym_6190 (G g) z

def AuxNs595 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.AuxStruct302 g c → E.AuxStruct302 g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_388 (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def AuxNs5065 : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → AuxNs4315 g W → W.eval q = 0 → aux_sym_388 (G g) q

def AuxNs4068 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → aux_sym_9536 g E.y x →
  AuxNs6360 (G g) E.y x

def AuxNs1834 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ aux_sym_9536 g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ aux_sym_9536 g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ aux_sym_9536 (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def intermediateFieldSubmoduleSumDef : Prop := ∀ (E : AuxNs1828) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.AuxStruct302 g z → aux_sym_9536 g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ aux_sym_9536 (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.AuxStruct302 g w →
  aux_sym_9536 g E.y x → x ∈ gen w → AuxNs6360 (G g) w x

def Span : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.AuxStruct302 g c → E.AuxStruct302 g z → aux_sym_9536 g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ aux_sym_9536 (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def AuxNs46 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (x : E.K), aux_sym_9536 g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  aux_sym_388 (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def derivationDef_3 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.AuxStruct302 g (fun i => D (E.y i)) →
  aux_sym_9536 g E.y x → aux_sym_9536 (G g) E.y (D x)

def auxDef_13 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, aux_sym_9536 g E.y (w l)) → aux_sym_388 g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ aux_sym_388 (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), AuxNs3351 w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def mvpolyCardOptionDef_2 : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, aux_sym_388 g (f o)) → aux_sym_6190 (G g) f

def mvpolyDef_202 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), mvpolyFinsetAevalDef_14 T ρ x →
  aux_sym_6190 g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    aux_sym_9536 g (fun t : T => x t) (aeval x h)

def AuxNs454 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, aux_sym_388 g (ρ i)) → mvpolyFinsetAevalDef_14 T ρ x →
    ∀ l, aux_sym_9536 (G g) (fun t : T => x t) (x l)

def AuxNs990 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.AuxStruct302 g c → E.AuxStruct302 g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.AuxStruct302 (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def mvpolyPolyCoeffDef_6 : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.AuxStruct302 g c → E.AuxStruct302 g z → aux_sym_9536 g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, aux_sym_9536 (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def AuxNs294 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.AuxStruct302 g c → E.AuxStruct302 g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, aux_sym_9536 (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def AuxNs263 : Prop := AuxNs2804 G ∧ aux_sym_309 G ∧ auxDef_230 G ∧ AuxNs595 G ∧ Quot G ∧ Span G ∧ AuxNs46 G ∧ derivationDef_3 G ∧
  auxDef_13 G ∧ AuxNs454 G ∧ Integral G ∧ AuxNs294 G

def auxDef_8281 : Prop := ∀ G G', Lift G G' → AuxNs2804 G'
def auxDef_13418 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs2804 G → aux_sym_309 G'
def auxDef_9069 : Prop := ∀ G G', Lift G G' → AuxNs20 G'
def AuxNs5993 : Prop := ∀ G G', Lift G G' → AuxNs2804 G → AuxNs20 G → auxDef_230 G'
def auxDef_2146 : Prop := ∀ G G', Lift G G' → auxDef_230 G → AuxNs595 G'
def auxDef_8845 : Prop := ∀ G G', Lift G G' → AuxNs5065 G'
def auxDef_7526 : Prop := ∀ G G', Lift G G' → AuxNs5065 G → AuxNs4068 G'
def auxDef_11076 : Prop := ∀ G G', Lift G G' → AuxNs2804 G → aux_sym_309 G → AuxNs1834 G'
def auxDef_7725 : Prop := ∀ G G', Lift G G' → AuxNs2804 G → AuxNs1834 G → intermediateFieldSubmoduleSumDef G'
def auxDef_9021 : Prop := ∀ G G', Lift G G' → aux_sym_309 G → auxDef_230 G → AuxNs4068 G → intermediateFieldSubmoduleSumDef G → Quot G'
def auxDef_8127 : Prop := ∀ G G', Lift G G' → AuxNs2804 G → aux_sym_309 G → auxDef_230 G → AuxNs1834 G → intermediateFieldSubmoduleSumDef G → Quot G → Span G'
def auxDef_5659 : Prop := ∀ G G', Lift G G' → AuxNs46 G'
def auxDef_7993 : Prop := ∀ G G', Lift G G' → AuxNs2804 G → aux_sym_309 G → AuxNs46 G → derivationDef_3 G'
def auxDef_1486 : Prop := ∀ G G', Lift G G' → aux_sym_309 G → auxDef_13 G'
def auxDef_2145 : Prop := ∀ G G', Lift G G' → AuxNs20 G → mvpolyCardOptionDef_2 G'
def auxDef_6195 : Prop := ∀ G G', Lift G G' → mvpolyDef_202 → mvpolyCardOptionDef_2 G → AuxNs454 G'
def auxDef_12386 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs2804 G → AuxNs595 G → AuxNs990 G'
def auxDef_14075 : Prop := ∀ G G', Lift G G' → mvpolyPolyCoeffDef_6 → aux_sym_309 G → AuxNs595 G → Span G →
  AuxNs990 G → Integral G'
def auxDef_10449 : Prop := ∀ G G', Lift G G' → aux_sym_309 G → AuxNs595 G → AuxNs294 G'

def auxDef_12623 : Prop := auxDef_8281 → auxDef_13418 → auxDef_9069 → AuxNs5993 → auxDef_2146 → auxDef_8845 → auxDef_7526 →
  auxDef_11076 → auxDef_7725 → auxDef_9021 → auxDef_8127 → auxDef_5659 → auxDef_7993 → auxDef_1486 → auxDef_2145 → mvpolyDef_202 → auxDef_6195 →
  auxDef_12386 → mvpolyPolyCoeffDef_6 → auxDef_14075 → auxDef_10449 → ∀ G G', AuxNs156 3 G G' → AuxNs263 G'

end AuxNs32
end aux_sym_5167.V.aux_sym_7037
