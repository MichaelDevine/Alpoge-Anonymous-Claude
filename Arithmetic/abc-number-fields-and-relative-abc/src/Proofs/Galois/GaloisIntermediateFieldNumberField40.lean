import Proofs.WittVector.WittMvpolyFinrankDefs3
import Proofs.WittVector.WittNumberFieldMvpoly62

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167 aux_sym_5167.aux_sym_10678.Core MvPolynomial NumberField IsDedekindDomain

def mvpolyCoeffSumDef_18 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def aux_sym_270 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 P ≤ X ^ b

def AuxNs6277 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, aux_sym_270 X b (q.coeff k)

def auxDef_2551 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : AuxNs400 Empty s Φ B) : Prop :=
  aux_sym_270 X b 𝓜.dl ∧ AuxNs6277 X b 𝓜.W ∧ (∀ f, AuxNs6277 X b (𝓜.el f) ∧ AuxNs6277 X b (𝓜.mp f)) ∧ ∀ β,
      aux_sym_270 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def auxDef_3566 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def auxDef_2744 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure AuxNs323 (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  aux_sym_2922 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def AuxNs323.auxDef_3529 (b : AuxNs323 d) : Prop := b.shift = true → (b.aux_sym_2922 : ℕ) = 0

def AuxNs323.aux_sym_363 (b : AuxNs323 d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.aux_sym_2922 : ℕ)) * auxDef_3566 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def AuxNs323.val (b : AuxNs323 d) : L := b.aux_sym_363 ζ x ^ d.factorial

def AuxNs323.aux_sym_5438 (b : AuxNs323 d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.aux_sym_2922 : ℕ)) * auxDef_2744 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def aux_sym_343 (H : Fin s → AuxNs323 d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).aux_sym_363 ζ x) • (H a).aux_sym_5438 ζ x g).det

structure AuxNs4317 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  fld_376 : ∀ b : AuxNs323 d, b.aux_sym_5438 ζ x g ≠ 0 → b.aux_sym_363 ζ x ≠ 0

def aux_decl_536 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section AuxNs2209
variable {L : Type} [Field L] [NumberField L]

def auxDef_5966 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : aux_sym_7730 L) (H : Fin s → AuxNs323 d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).aux_sym_363 ζ x) = 1 then 0 else 1

def algHomSubgroupDef (w : aux_sym_7730 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  auxDef_11916 w γ ∧ ∀ h, auxDef_11916 w h → h ∈ Subgroup.zpowers γ

end AuxNs2209

def AuxNs4039 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → AuxNs4317 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → aux_sym_7730 L) (H : Nat.Primes → Fin s → AuxNs323 d) (τ : L →+* ℂ)
        (aux_sym_6592 : Fin s → AuxNs323 d),
      (∀ q : Nat.Primes, Over (w q) q ∧ aux_sym_343 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).auxDef_3529) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, algHomSubgroupDef (w q) γ ∧ aux_decl_536 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      aux_sym_343 ζ (fun i => σ i x₀) g aux_sym_6592 ≠ 0 ∧ (∀ a, (aux_sym_6592 a).perm = 1 ∧ (aux_sym_6592 a).auxDef_3529) ∧
      s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-aux_sym_7136 (w q) q (aux_sym_343 ζ (fun i => σ i x₀) g (H q)) -
          auxDef_5966 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (aux_sym_343 ζ (fun i => σ i x₀) g aux_sym_6592)‖

def numberFieldAlgHomDef_10 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : AuxNs323 d),
    IsPrimitiveRoot ζ d.factorial → b.auxDef_3529 → aux_decl_536 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (AuxNs323 d)

abbrev finsetDef_344 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ AuxNs323 d ⊕ AuxNs323 d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure NumberFieldAlgHomCardStruct {s : ℕ} {Φ B : Type} (𝓜 : AuxNs400 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  aux_sym_8590 : 𝓜.AuxNs1608 Empty.elim
  ne : aux_sym_3563 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (aux_sym_3563 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (aux_sym_3563 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (aux_sym_3563 Empty.elim fun i => (t i : L))).Splits
  root : aux_sym_7206 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def numberFieldSumDef_15 (d : ℕ) (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : AuxNs400 Empty s (finsetDef_344 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → aux_sym_7730 L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → auxDef_2551 X b 𝓜 → aux_sym_7575 b m * Real.log X ≤ J →
        NumberFieldAlgHomCardStruct 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        AuxNs4222 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (aux_sym_7136 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.aux_sym_4184 (β q))) -
        𝓜.aux_decl_401 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.aux_sym_4184 βi))‖ →
    AuxNs297 (aux_sym_10288 b) m J t

def aux_sym_10132 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def mvpolyDef_257 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ aux_sym_270 X κ H ∧ aeval t H = 0

structure AuxNs343 (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  fld_286 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  poly_fld_5 : ∀ i, (eqn i).Monic ∧ AuxNs6277 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def AuxNs343.aux_sym_313 {X b s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def numberFieldFinrankLogDef_93 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : AuxNs343 X b s r (aux_sym_10132 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ aux_sym_4157.ht x₀ →
    ∀ i, Height.logHeight₁ (S.aux_sym_313 i) ≤ G b * aux_sym_4157.ht x₀

def galoisNumberFieldMatrixDef (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : AuxNs343 X b s r (aux_sym_10132 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    mvpolyDef_257 X (G b) S₀.aux_sym_313 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : AuxNs400 Empty s (finsetDef_344 d s S) S),
      auxDef_2551 X (G b) 𝓜 ∧ NumberFieldAlgHomCardStruct 𝓜 (G b) S₀.aux_sym_313 L ϑ ∧ AuxNs4317 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → AuxNs323 d, aux_sym_343 ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.aux_sym_313 ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.aux_sym_313 ϑ (𝓜.aux_sym_4184 β) * aux_sym_343 ζ (fun i => σ i x₀) g H) ^ 2 = 1

end aux_sym_5167.aux_sym_10678.AuxNs6472

end

end

section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_le_lem_9889 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_26865 b')

theorem aux_sym_270.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hb : b ≤ b') : aux_sym_270 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩

theorem AuxNs6277.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs6277 X b q) (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') : AuxNs6277 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_26865 hb⟩

def AuxNs343.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 X b s r a) (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X')
    (hb : b ≤ b') : AuxNs343 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (aux_le_lem_9889 hX h_step_26865 hb),
    fun i j => (S.inv.2.2.2 i j).trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  scale := S.scale
  fld_286 := ⟨S.fld_286.1, S.fld_286.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  eqn := S.eqn
  poly_fld_5 := fun i => ⟨(S.poly_fld_5 i).1, (S.poly_fld_5 i).2.1.mono hX h_step_26865 hb, (S.poly_fld_5 i).2.2⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField

abbrev mvpolyDef_89 (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev localizationDef_13 (s : ℕ) := FractionRing (mvpolyDef_89 s)
abbrev auxDef_5737 (s : ℕ) := AlgebraicClosure (localizationDef_13 s)
abbrev intermediateFieldDef_17 (s : ℕ) := IntermediateField (localizationDef_13 s) (auxDef_5737 s)

def mvpolyAlgHomDef_19 {s : ℕ} (K : intermediateFieldDef_17 s) (i : Fin s) : K :=
  algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X i))

structure AuxNs2465 {s : ℕ} (K : intermediateFieldDef_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (mvpolyAlgHomDef_19 K j) = if i = j then 1 else 0

def AuxNs2465.det {s : ℕ} {K : intermediateFieldDef_17 s} (𝒟 : AuxNs2465 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end aux_sym_5167.aux_sym_10678.AuxNs6472

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial

variable {σ : Type}

theorem coeff_sum_eq_of_mvpoly_lem_52 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_18 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_52 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_52 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_mvpoly_lem_52 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem eq_of_mvpoly_lem_133 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  simp [mvpolyCoeffSumDef_18, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem aux_lem_10125 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_18 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem mvpoly_eq_zero_lem_60 : mvpolyCoeffSumDef_18 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvpolyCoeffSumDef_18]

theorem mvpoly_eq_lem_190 : mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_10125]; rfl

theorem sum_le_of_mvpoly_finset_lem_16 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_18 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_eq_zero_lem_60]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left ih _)

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
  calc mvpolyCoeffSumDef_18 (P * Q)
      = mvpolyCoeffSumDef_18 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_18 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_finset_lem_16 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_16 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => aux_lem_10125 _ _))
    _ = mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
        unfold mvpolyCoeffSumDef_18
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem le_of_mvpoly_lem_84 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyCoeffSumDef_18 (P ^ k) ≤ mvpolyCoeffSumDef_18 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_190]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_18 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_eq_lem_190]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem mvpoly_aeval_le_lem_19 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, aux_sym_270 X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mvpolyCoeffSumDef_18 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have aux_sym_8200 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have aux_sym_8921 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aux_sym_8200, aux_sym_8921]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (le_of_mvpoly_lem_131 _ _).trans ?_
    rw [C_apply, aux_lem_10125]
    refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_)
    calc ∏ i ∈ m.support, mvpolyCoeffSumDef_18 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end aux_sym_5167.aux_sym_10678.AuxNs6472

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

def aux_sym_7738 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def AuxNs5072 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      aux_sym_17 (u f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (A f) ≤ aux_sym_17 (a f) ∧ aux_sym_17 (B f) ≤ aux_sym_17 b ∧ aux_sym_17 (lam f) ≤ aux_sym_17 (a f) ∧
               aux_sym_17 (mu f) ≤ aux_sym_17 b + aux_sym_17 (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, aux_sym_17 (u f)
abbrev aux_sym_311 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def aux_sym_176 (σ ν : Type) (T : Finset φ) : MvPolynomial (aux_sym_311 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end aux_sym_5167.aux_sym_10678.AuxNs2143

end

end
