import Proofs.WittSubspace.IsValidWittAuxiliaryPolyPolynomialRingsLemmasPart2
import Proofs.WittSubspace.CoreCoreArithmeticInjPart2

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2 Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial NumberField IsDedekindDomain

def mvpolyPolySuppDef_48 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def ConvexMeasurePermNs (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mvpolyPolySuppDef_48 P ≤ X ^ b

def MatrixLinearNs2674 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, ConvexMeasurePermNs X b (q.coeff k)

def IsLinearRecurrenceEqPred38 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : ArtinGaloisNs80 Empty s Φ B) : Prop :=
  ConvexMeasurePermNs X b 𝓜.dl ∧ MatrixLinearNs2674 X b 𝓜.W ∧ (∀ f, MatrixLinearNs2674 X b (𝓜.el f) ∧ MatrixLinearNs2674 X b (𝓜.mp f)) ∧ ∀ β,
      ConvexMeasurePermNs X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def linearRecurrenceDef_50 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def linearRecurrenceDef_34 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure LinearRecurrenceSymbolsNs (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  sumDef_184 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def LinearRecurrenceSymbolsNs.IsLinearRecurrenceEqZeroPred (b : LinearRecurrenceSymbolsNs d) : Prop := b.shift = true → (b.sumDef_184 : ℕ) = 0

def LinearRecurrenceSymbolsNs.ArtinGaloisStruct12 (b : LinearRecurrenceSymbolsNs d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.sumDef_184 : ℕ)) * linearRecurrenceDef_50 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def LinearRecurrenceSymbolsNs.val (b : LinearRecurrenceSymbolsNs d) : L := b.ArtinGaloisStruct12 ζ x ^ d.factorial

def LinearRecurrenceSymbolsNs.deriv_sum_eq_lem_42 (b : LinearRecurrenceSymbolsNs d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.sumDef_184 : ℕ)) * linearRecurrenceDef_34 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def matrixDetDerivDef (H : Fin s → LinearRecurrenceSymbolsNs d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).ArtinGaloisStruct12 ζ x) • (H a).deriv_sum_eq_lem_42 ζ x g).det

structure ArtinGaloisNs1996 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  prop_fld_280 : ∀ b : LinearRecurrenceSymbolsNs d, b.deriv_sum_eq_lem_42 ζ x g ≠ 0 → b.ArtinGaloisStruct12 ζ x ≠ 0

def IsCoreArithmeticPropPred12 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section WittSubspaceNs360
variable {L : Type} [Field L] [NumberField L]

def IsValEqPred {d s : ℕ} (ζ : L) (x : Fin d → L) (w : CoreArithmeticInjNs2 L) (H : Fin s → LinearRecurrenceSymbolsNs d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).ArtinGaloisStruct12 ζ x) = 1 then 0 else 1

def IsLinearRecurrenceMemPred (w : CoreArithmeticInjNs2 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  IsCoreArithmeticLePred428 w γ ∧ ∀ h, IsCoreArithmeticLePred428 w h → h ∈ Subgroup.zpowers γ

end WittSubspaceNs360

def WittSubspaceNs686 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → ArtinGaloisNs1996 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → CoreArithmeticInjNs2 L) (H : Nat.Primes → Fin s → LinearRecurrenceSymbolsNs d) (τ : L →+* ℂ)
        (AbsStruct68 : Fin s → LinearRecurrenceSymbolsNs d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDetDerivDef ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).IsLinearRecurrenceEqZeroPred) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IsLinearRecurrenceMemPred (w q) γ ∧ IsCoreArithmeticPropPred12 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      matrixDetDerivDef ζ (fun i => σ i x₀) g AbsStruct68 ≠ 0 ∧ (∀ a, (AbsStruct68 a).perm = 1 ∧ (AbsStruct68 a).IsLinearRecurrenceEqZeroPred) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-matrix_linear_eventually_lem_124 (w q) q (matrixDetDerivDef ζ (fun i => σ i x₀) g (H q)) -
          IsValEqPred ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDetDerivDef ζ (fun i => σ i x₀) g AbsStruct68)‖

def LinearRecurrenceStruct4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : LinearRecurrenceSymbolsNs d),
    IsPrimitiveRoot ζ d.factorial → b.IsLinearRecurrenceEqZeroPred → IsCoreArithmeticPropPred12 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (LinearRecurrenceSymbolsNs d)

abbrev LinearRecurrenceStruct22 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ LinearRecurrenceSymbolsNs d ⊕ LinearRecurrenceSymbolsNs d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure LinearRecurrenceStruct2 {s : ℕ} {Φ B : Type} (𝓜 : ArtinGaloisNs80 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  conjecture_proved_entry : 𝓜.MatrixLinearNs622 Empty.elim
  ne : mvpolyPolyDef_454 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mvpolyPolyDef_454 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mvpolyPolyDef_454 Empty.elim fun i => (t i : L))).Splits
  root : zmodDef_250 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def IsMvpolyPolyInfPlaceNeZeroPred4 (d : ℕ) (ackermannBound : ℕ → ℕ) (monoAbsDef : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → CoreArithmeticInjNs2 L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → IsLinearRecurrenceEqPred38 X b 𝓜 → monoAbsDef b m * Real.log X ≤ J →
        LinearRecurrenceStruct2 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        ArtinGaloisNs1938 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (matrix_linear_eventually_lem_124 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 (β q))) -
        𝓜.expDef_4 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 βi))‖ →
    MatrixLinearNs100 (ackermannBound b) m J t

def coeffDef_90 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def IsMvpolyPolyExistsPred246 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs X κ H ∧ aeval t H = 0

structure MatrixLinearStateNs (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  prop_fld_222 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  prop_fld_488 : ∀ i, (eqn i).Monic ∧ MatrixLinearNs2674 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def MatrixLinearStateNs.combinatorics_graph_eq_of_finrank_lem {X b s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def IsLogHeightFinrankLogLePred2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : MatrixLinearStateNs X b s r (coeffDef_90 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.combinatorics_graph_eq_of_finrank_lem i) ≤ G b * AbcStatement.ht x₀

def IsGaloisFinrankExistsPred (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : MatrixLinearStateNs X b s r (coeffDef_90 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    IsMvpolyPolyExistsPred246 X (G b) S₀.combinatorics_graph_eq_of_finrank_lem ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : ArtinGaloisNs80 Empty s (LinearRecurrenceStruct22 d s S) S),
      IsLinearRecurrenceEqPred38 X (G b) 𝓜 ∧ LinearRecurrenceStruct2 𝓜 (G b) S₀.combinatorics_graph_eq_of_finrank_lem L ϑ ∧ ArtinGaloisNs1996 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → LinearRecurrenceSymbolsNs d, matrixDetDerivDef ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (𝓜.absDef_232 β) * matrixDetDerivDef ζ (fun i => σ i x₀) g H) ^ 2 = 1

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

end

end

section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem polynomial_rings_le_lem_1810 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_hyp_30444 b')

theorem ConvexMeasurePermNs.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : ConvexMeasurePermNs X' b' P :=
  ⟨h.1.trans hb, h.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩

theorem MatrixLinearNs2674.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : MatrixLinearNs2674 X b q) (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : MatrixLinearNs2674 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_hyp_30444 hb⟩

def MatrixLinearStateNs.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X')
    (hb : b ≤ b') : MatrixLinearStateNs X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb),
    fun i j => (S.inv.2.2.2 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  scale := S.scale
  prop_fld_222 := ⟨S.prop_fld_222.1, S.prop_fld_222.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  eqn := S.eqn
  prop_fld_488 := fun i => ⟨(S.prop_fld_488 i).1, (S.prop_fld_488 i).2.1.mono hX h_step_hyp_30444 hb, (S.prop_fld_488 i).2.2⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField

abbrev mvpolyPolyDef_380 (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev artinGaloisDef_1536 (s : ℕ) := FractionRing (mvpolyPolyDef_380 s)
abbrev artinGaloisDef_666 (s : ℕ) := AlgebraicClosure (artinGaloisDef_1536 s)
abbrev artinGaloisDef_462 (s : ℕ) := IntermediateField (artinGaloisDef_1536 s) (artinGaloisDef_666 s)

def mvpolyPolyDef_882 {s : ℕ} (K : artinGaloisDef_462 s) (i : Fin s) : K :=
  algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X i))

structure ArtinGaloisNs1078 {s : ℕ} (K : artinGaloisDef_462 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (mvpolyPolyDef_882 K j) = if i = j then 1 else 0

def ArtinGaloisNs1078.det {s : ℕ} {K : artinGaloisDef_462 s} (𝒟 : ArtinGaloisNs1078 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial

variable {σ : Type}

theorem coeff_sum_mem_of_mvpoly_poly_lem_40 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyPolySuppDef_48 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_40 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_40 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem mvpoly_poly_supp_le_lem_90 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  simp [mvpolyPolySuppDef_48, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem mvpoly_poly_eq_zero_lem_252 : mvpolyPolySuppDef_48 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvpolyPolySuppDef_48]

theorem mvpoly_poly_prod_le_lem_10 : mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_eq_zero_lem_6]; rfl

theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyPolySuppDef_48 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_eq_zero_lem_252]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P * Q) ≤ mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
  calc mvpolyPolySuppDef_48 (P * Q)
      = mvpolyPolySuppDef_48 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, mvpolyPolySuppDef_48 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_54 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_54 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => mvpoly_poly_supp_eq_zero_lem_6 _ _))
    _ = mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
        unfold mvpolyPolySuppDef_48
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyPolySuppDef_48 (P ^ k) ≤ mvpolyPolySuppDef_48 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_prod_le_lem_10]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyPolySuppDef_48 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_prod_le_lem_10]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem tot_deg_le_of_mvpoly_poly_lem_138 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, ConvexMeasurePermNs X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mvpolyPolySuppDef_48 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have mvpoly_poly_tot_deg_le_lem_206 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have IsPolyCoeffNatDegLePred6 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [mvpoly_poly_tot_deg_le_lem_206, IsPolyCoeffNatDegLePred6]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
    refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_)
    calc ∏ i ∈ m.support, mvpolyPolySuppDef_48 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def card_le_lem_860 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def CoreArithmeticNs2976 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      artinGaloisDef (u f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (A f) ≤ artinGaloisDef (a f) ∧ artinGaloisDef (B f) ≤ artinGaloisDef b ∧ artinGaloisDef (lam f) ≤ artinGaloisDef (a f) ∧
               artinGaloisDef (mu f) ≤ artinGaloisDef b + artinGaloisDef (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, artinGaloisDef (u f)
abbrev WittSubspaceNs64 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def prod_eq_lem_2 (σ ν : Type) (T : Finset φ) : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

end

end
