import Proofs.MvPolynomial.MvpolyFinsetCoeff25
import Proofs.WittVector.WittGaloisNumberField3
import Proofs.NumberField.NumberFieldFinrankLog41

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial NumberField IsDedekindDomain
def mvpolyCoeffSumDef_18 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def aux_sym_270 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 P ≤ X ^ b

def AuxNs6277 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, aux_sym_270 X b (q.coeff k)

def auxDef_2551 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : AuxNs6735 Empty s Φ B) : Prop :=
  aux_sym_270 X b 𝓜.dl ∧ AuxNs6277 X b 𝓜.W ∧ (∀ f, AuxNs6277 X b (𝓜.el f) ∧ AuxNs6277 X b (𝓜.mp f)) ∧
    ∀ β, aux_sym_270 X b (𝓜.P β)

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
  (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.aux_sym_2922 : ℕ)) * auxDef_3566 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def AuxNs323.aux_sym_42 (b : AuxNs323 d) : L := b.aux_sym_363 ζ x ^ d.factorial

def AuxNs323.aux_sym_5438 (b : AuxNs323 d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.aux_sym_2922 : ℕ)) * auxDef_2744 b.coord (x ((b.perm ^ j) b.start))) •
      g ((b.perm ^ j) b.start)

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
def auxDef_5966 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : numberFieldDef_206 L) (H : Fin s → AuxNs323 d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).aux_sym_363 ζ x) = 1 then 0 else 1

def algHomSubgroupDef (w : numberFieldDef_206 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  auxDef_1375 w γ ∧ ∀ h, auxDef_1375 w h → h ∈ Subgroup.zpowers γ

def auxDef_2750 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end AuxNs2209
def AuxNs4039 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → AuxNs4317 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → numberFieldDef_206 L) (H : Nat.Primes → Fin s → AuxNs323 d) (τ : L →+* ℂ)
      (aux_sym_6592 : Fin s → AuxNs323 d),
      (∀ q : Nat.Primes, auxDef_100 (w q) q ∧ aux_sym_343 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
        (∀ a, (H q a).auxDef_3529) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, algHomSubgroupDef (w q) γ ∧ aux_decl_536 ζ (fun i => σ i x₀) γ π ∧
          ∀ a, (H q a).perm = π)) ∧
      aux_sym_343 ζ (fun i => σ i x₀) g aux_sym_6592 ≠ 0 ∧ (∀ a, (aux_sym_6592 a).perm = 1 ∧ (aux_sym_6592 a).auxDef_3529) ∧
      s * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-aux_sym_4704 (w q) q (aux_sym_343 ζ (fun i => σ i x₀) g (H q)) -
          auxDef_5966 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (aux_sym_343 ζ (fun i => σ i x₀) g aux_sym_6592)‖

def numberFieldAlgHomDef_10 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : AuxNs323 d),
    IsPrimitiveRoot ζ d.factorial → b.auxDef_3529 → aux_decl_536 ζ x γ b.perm → γ (b.aux_sym_42 ζ x) = b.aux_sym_42 ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (AuxNs323 d)

abbrev finsetDef_344 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ AuxNs323 d ⊕ AuxNs323 d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure NumberFieldAlgHomCardStruct {s : ℕ} {Φ B : Type} (𝓜 : AuxNs6735 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  aux_sym_8590 : 𝓜.AuxNs1608 Empty.elim
  ne : mvpolyRingHomEvalDef_18 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mvpolyRingHomEvalDef_18 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mvpolyRingHomEvalDef_18 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mvpolyRingHomEvalDef_18 Empty.elim fun i => (t i : L))).Splits
  root : mvpolyPolyEvalDef_12 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def numberFieldSumDef_15 (d : ℕ) (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : AuxNs6735 Empty s (finsetDef_344 d s S) S) (X b m : ℕ)
    (J : ℝ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L)
    (w : Nat.Primes → numberFieldDef_206 L) (β : Nat.Primes → S) (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → auxDef_2551 X b 𝓜 → aux_sym_7575 b m * Real.log X ≤ J →
    NumberFieldAlgHomCardStruct 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, auxDef_100 (w q) q ∧
      (b < (q : ℕ) → ∀ i, auxDef_3915 (w q) (𝓜.aux_sym_42 Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (aux_sym_4704 (w q) q (𝓜.aux_sym_42 Empty.elim t ϑ (𝓜.aux_sym_4184 (β q))) -
        𝓜.auxDef_10019 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.aux_sym_42 Empty.elim t ϑ (𝓜.aux_sym_4184 βi))‖ →
    aux_sym_8528.mvpolyDef_267 (aux_sym_10288 b) m J t

def aux_sym_10132 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def mvpolyDef_257 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ aux_sym_270 X κ H ∧ aeval t H = 0

structure AuxNs343 (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧
    ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  fld_286 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  poly_fld_5 : ∀ i, (eqn i).Monic ∧ AuxNs6277 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def AuxNs343.aux_sym_313 {X b s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def AuxNs6582 (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def AuxNs3049 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : AuxNs343 X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    mvpolyDef_257 X b S.aux_sym_313 → Nonempty (AuxNs343 X (G b) s (r + 1) a)

def numberFieldFinrankLogDef_69 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    AuxNs343 X b 0 d (aux_sym_10132 d x₀) → aux_sym_4157.ht x₀ < G b * Real.log X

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
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
      (S : Finset (Frame d s)) (𝓜 : AuxNs6735 Empty s (finsetDef_344 d s S) S),
      auxDef_2551 X (G b) 𝓜 ∧ NumberFieldAlgHomCardStruct 𝓜 (G b) S₀.aux_sym_313 L ϑ ∧ AuxNs4317 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → AuxNs323 d, aux_sym_343 ζ (fun i => σ i x₀) g H ≠ 0 →
        ∃ (β : S) (π : Equiv.Perm (Fin s)),
          (∀ a, 𝓜.aux_sym_42 Empty.elim S₀.aux_sym_313 ϑ (𝓜.fr β a) = (H (π a)).aux_sym_42 ζ fun i => σ i x₀) ∧
          (𝓜.aux_sym_42 Empty.elim S₀.aux_sym_313 ϑ (𝓜.aux_sym_4184 β) * aux_sym_343 ζ (fun i => σ i x₀) g H) ^ 2 = 1

def auxDef_6122 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : AuxNs343 X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : AuxNs343 X' b' s r a, S'.aux_sym_313 = S.aux_sym_313) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' →
    mvpolyDef_257 X κ t → mvpolyDef_257 X' κ' t

def auxDef_11820 (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => aux_sym_7575 (G b) (2 * auxDef_11820 G aux_sym_7575 s (G^[4] b)) +
      4 * auxDef_11820 G aux_sym_7575 s (G^[4] b) + 2 * G (G b)

def auxDef_10187 (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  auxDef_11820 G aux_sym_7575 d (d + 2 * n + 5)

def AuxNs1150 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    AuxNs3049 G → numberFieldFinrankLogDef_69 G → numberFieldFinrankLogDef_93 G → galoisNumberFieldMatrixDef G → numberFieldSumDef_15 d G aux_sym_7575 →
    AuxNs4039 → numberFieldAlgHomDef_10 → auxDef_6122 →
    ∀ n : ℕ, aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_10187 G aux_sym_7575 d n)

end aux_sym_4781.aux_sym_8528
