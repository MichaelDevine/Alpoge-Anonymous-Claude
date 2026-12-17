import Proofs.Scheme.SchemeNumberFieldMvpolyDefs2
import Proofs.Scheme.SchemeNumberFieldValuation2
import Proofs.NumberField.NumberFieldMvpolyMatrix70

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open NumberField CategoryTheory AlgebraicGeometry MvPolynomial Matrix TensorProduct

def schemeNumberFieldDef {K : intermediateFieldDef_13} [NumberField K] (A : SchemeStruct7 K) (w : auxDef_10727 K) :
    Prop :=
  ∃ G : Grp (Over (Spec (.of (aux_sym_5398 w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (schemeRingHomDef_6 (aux_sym_5398 w).subtype)).mapGrp.obj G)

def numberFieldDef_214 (S : ℕ → Prop) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (w : auxDef_10727 K) (E : aux_decl_879 w),
  S E.p → auxDef_2373 A w → schemeNumberFieldDef A w

def AuxNs48 {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure AuxNs5432 {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {ι F : Type} [Field F]
    (c : AuxNs6103 A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : AuxNs3789 A i) x y, c.AuxNs2941 P.schemeRingHomDef x →
    c.AuxNs2941 Q.schemeRingHomDef y → AuxNs48 R x 1 →
    AuxNs48 R y 1 → ∃ z, c.AuxNs2941 (P - Q).schemeRingHomDef z ∧ AuxNs48 R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : algHomDef_172 A) y, c.AuxNs2941 P.schemeRingHomDef y →
      aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : AuxNs3789 A i) x, c.AuxNs2941 P.schemeRingHomDef x → AuxNs48 R x 1 →
      eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def localRingAlgHomSubringDef {K : intermediateFieldDef_13} {A : SchemeStruct7 K} {ι : Type} (c : AuxNs6103 A.X ι)
    (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] aux_sym_7787)] (R : Subring F)
    [IsLocalRing R],
    R.comap (algebraMap K F) = O → AuxNs5432 c O π (algebraMap K F) R

def numberFieldDef_120 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (w : auxDef_10727 K) (ι : Type)
  [Fintype ι]
  (c : AuxNs6103 A.X ι) π, Irreducible π → localRingAlgHomSubringDef c (aux_sym_5398 w).toSubring π → schemeNumberFieldDef A w

def numberFieldLocalRingRingHomDef : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (w : auxDef_10727 K) (E : aux_decl_879 w)
  (e : aux_sym_7787 →+* ℂ)
  (ι : Type) (c : AuxNs6103 A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R],
    R.comap e = (aux_decl_438 E.e).toSubring →
    AuxNs5432 c (aux_sym_5398 w).toSubring π (e.comp (algebraMap K aux_sym_7787)) R) →
      localRingAlgHomSubringDef c (aux_sym_5398 w).toSubring π

def numberFieldDef_27 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A B : SchemeStruct7 K) (w : auxDef_10727 K), AuxNs6453 A B →
  schemeNumberFieldDef B w → schemeNumberFieldDef A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def matrixLinearMapComplexDef_7 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ)
    (T : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, matrixComplexDef_131 W (T a) = M *ᵥ matrixComplexDef_131 Ω a) ∧ ∀ a, ∃ b,
      T (aux_sym_10426 a) = aux_sym_10426 b

structure AuxNs3983.AuxNs2878 (X : AuxNs3983 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin h)) (Q : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114
      (Fin g)) (q n : ℕ) : Prop where
  aux_sym_5808 : AuxNs628 W
  aux_sym_1762 : matrixLinearMapComplexDef_7 X.Ω W N ∧ matrixLinearMapComplexDef_7 X.Ω W Q' ∧ matrixLinearMapComplexDef_7 W X.Ω Q
  retract : ∀ a, Q (N a) = a
  aux_sym_10976 : ∀ l ∈ X.lattice, ∃ m, N (aux_sym_10426 l) = aux_sym_1429 m
  aux_sym_1139 : ∀ m, ∃ l ∈ X.lattice, Q (aux_sym_1429 m) = aux_sym_10426 l
  ne_zero : q ≠ 0
  pullback : ∀ a b, auxDef_850 (N a) (N b) = q * auxDef_850 a b
  adjoint : ∀ a b, auxDef_850 (Q' a) b = q * auxDef_850 a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def AuxNs154 (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, complexExpDef_7 t ∈ R) ∧ ∀ a : auxDef_12653 (Fin h),
    AuxNs48 R (fun b : auxDef_246 (Fin h) r =>
      κ * matrixComplexDef_110 W (aux_sym_10426 (a + auxDef_8180 b))) 1

def AuxNs3983.AuxNs5239 (X : AuxNs3983 g k Γ) (r : ℕ) (R : Subring ℂ) (F : auxDef_5114 (Fin g) →
    ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (aux_sym_10426 a) ∈ R

structure AuxNs3983.AuxNs4343 (X : AuxNs3983 g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type}
    [Fintype ι]
    (ψ : ι → auxDef_5114 (Fin g) → ℂ) : Prop where
  form : ∀ i, AuxNs3529 X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.AuxNs5239 r R (ψ i)
  aux_sym_2770 : ∀ F, AuxNs3529 X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧
    (X.AuxNs5239 r R F → ∀ i, c i ∈ R)

def AuxNs3983.AuxNs354 (X : AuxNs3983 g k Γ) (r : ℕ) (e : aux_sym_7787 →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : aux_sym_7787 →+* PadicAlgCl p) : Prop :=
      ∀ (σ : Γ) (s : RingAut aux_sym_7787), (∀ z, σ.1 (e z) = e (s z)) → ringHomPrimeNormDef_6 ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def AuxNs3983.ringHomComplexFinsetDef (X : AuxNs3983 g k Γ) (e : aux_sym_7787 →+* ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ S : Finset aux_sym_7787, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def matrixLocalRingSubringDef (r : ℕ) : Prop :=
  ∀ g h k Γ (X : AuxNs3983 g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → auxDef_5114 (Fin g) → ℂ),
    X.AuxNs2878 W N Q' Q q n →
  AuxNs154 r W κ R₀ → R₀ ≤ R → X.AuxNs4343 r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ,
    AuxNs48 R (ψ · a) μ →
    (∀ b ν, AuxNs48 R (ψ · b) ν → ∃ ξ, AuxNs48 R (ψ · (a - b)) ξ) ∧ ∀ d F,
      AuxNs3529 X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.AuxNs5239 r R₀ F → F a / μ ^ d ∈ R

def numberFieldMatrixRingHomDef (r : ℕ) : Prop := ∀ (K : intermediateFieldDef_13) [NumberField K] (e : aux_sym_7787 →+* ℂ) g k
  (X : AuxNs3983 g k (ringHomSubgroupDef (e '' K))) (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.AuxNs354 r e ι → X.ringHomComplexFinsetDef e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.AuxNs2878 W N Q' Q q n ∧
    AuxNs154 r W κ ((aux_decl_438 ι).toSubring.map e)

def numberFieldRingHomComplexDef_17 : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (e : aux_sym_7787 →+* ℂ) g k
  (X : AuxNs3983 g k (ringHomSubgroupDef (e '' K)))
  (w : auxDef_10727 K) (E : aux_decl_879 w) (r s : ℕ) (π : (aux_sym_5398 w).toSubring), 2 ≤ r → s ≠ 0 →
    Even s → Irreducible π →
  X.AuxNs354 r e E.e → X.ringHomComplexFinsetDef e →
  (∃ κ ≠ 0, ∀ a, κ * matrixComplexDef_110 X.Ω (aux_sym_10426 a) ∈ (aux_decl_438 E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → auxDef_5114 (Fin g) → ℂ),
    X.AuxNs4343 r (s ^ 2) ((aux_decl_438 E.e).toSubring.map e) ψ ∧
    ∀ σ i, AuxNs2310 σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d →
      AuxNs3529 X.Ω X.lattice d F →
      (∀ σ, AuxNs2310 σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z,
        F (aux_sym_10426 a) = e z →
        ‖E.e z‖ < 1 → F (aux_sym_10426 a) / e (π : K) ∈ (aux_decl_438 E.e).toSubring.map e

def numberFieldRingHomPrimeDef_6 (r : ℕ) : Prop := ∀ (K : intermediateFieldDef_13) [NumberField K] (e : aux_sym_7787 →+* ℂ) g k
  (X : AuxNs3983 g k (ringHomSubgroupDef (e '' K))) (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p),
    ¬ p ∣ r →
  X.AuxNs354 r e ι → X.ringHomComplexFinsetDef e → ∃ κ, AuxNs154 r X.Ω κ ((aux_decl_438 ι).toSubring.map e)

def numberFieldSubmoduleRingHomDef : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (A : SchemeStruct7 K) (e : aux_sym_7787 →+* ℂ),
  ∃ (k : ℕ) (X : AuxNs3983 (auxDef_10826 A) k (ringHomSubgroupDef (e '' K))), X.ringHomComplexFinsetDef e ∧
    (∀ (w : auxDef_10727 K) (E : aux_decl_879 w) (r : ℕ), r.Prime → r ≠ E.p → auxDef_2373 A w →
      X.AuxNs354 r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → auxDef_5114 (Fin (auxDef_10826 A)) → ℂ), s ≠ 0 → 16 ∣ s →
      (∀ i, AuxNs3529 X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, AuxNs3529 X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, AuxNs2310 σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : SchemeStruct7 K) (c : AuxNs6103 B.X (Fin m))
        (u : auxDef_5114 (Fin (auxDef_10826 A)) →+ AuxNs3789 B (e.comp (algebraMap K aux_sym_7787))),
        AuxNs6453 A B ∧ Function.Surjective u ∧ ∀ a, c.AuxNs2941 (u a).schemeRingHomDef (ψ · a)

end AuxNs4304
