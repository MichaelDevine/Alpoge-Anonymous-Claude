import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic2074
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart7

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset CoreArithmeticNs1168.K WittSubspaceNs454 CoreArithmeticNs120

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (PolynomialRingsStruct432 g k) := inferInstance

instance : Fintype (PolynomialRingsStruct432 g k) := inferInstance

instance : DecidableEq (ExplicitConstantsForm n) := inferInstance

def PolynomialRingsNs640 (q d : ℕ) (o : Fin m → CoreArithmeticNs2216 f) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f)
    (v' : Fin m' → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) (S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) : Prop :=
  let polynomial_rings_eq_lem_4394 := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, IsAbsEqPred2 q (PolynomialRingsNs1402.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, IsDetCardExistsPred (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) polynomial_rings_eq_lem_4394) ≠ IsDetCardExistsPred polynomial_rings_eq_lem_4394

instance (q d : ℕ) (o : Fin m → CoreArithmeticNs2216 f) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f)
    (v' : Fin m' → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) (S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k)) :
    Decidable (PolynomialRingsNs640 q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def CoreArithmeticNs3616 (r : CoreArithmeticNs2216 f) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) (l l' : PolynomialRingsStruct432 g k) : Prop :=
  ∀ i j, artin_galois_eq_lem_36 r (v i l) * v j l' = artin_galois_eq_lem_36 r (v j l) * v i l'

instance (r : CoreArithmeticNs2216 f) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) (l l' : PolynomialRingsStruct432 g k) :
    Decidable (CoreArithmeticNs3616 r v l l') := by
  unfold CoreArithmeticNs3616
  infer_instance

variable (f g k n) in
abbrev MatrixLinearBaseNs : Type := Σ m, ((Fin m → CoreArithmeticNs2216 f) × (Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f)) × ExplicitConstantsForm n

instance : DecidableEq (MatrixLinearBaseNs n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (CoreArithmeticNs2216 f)) (κ : Fin n → CoreArithmeticNs2216 f) (q d : ℕ)

def IsCoreArithmeticExistsPred10 (x y : MatrixLinearBaseNs n g k f) : Prop := ∃ S : Finset (PolynomialRingsStruct432 g k × PolynomialRingsStruct432 g k),
  (∃ p ∈ S, PolynomialRingsNs1402.up p.1 = 0 ∧ PolynomialRingsNs1402.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, IsAbsEqPred2 (16 * k * artinGaloisDef_112 g k) (PolynomialRingsNs1402.up p'.1) (2 • PolynomialRingsNs1402.up p.1) ∧
      IsAbsEqPred2 (16 * k * artinGaloisDef_112 g k) (PolynomialRingsNs1402.up p'.2) (2 • PolynomialRingsNs1402.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, artin_galois_eq_lem_36 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, CoreArithmeticNs3616 r x.2.1.2 p.1 p'.1 ∧ CoreArithmeticNs3616 r y.2.1.2 p.2 p'.2) ∧
    PolynomialRingsNs640 q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ PolynomialRingsNs640 q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : MatrixLinearBaseNs n g k f) : Decidable (IsCoreArithmeticExistsPred10 Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def ExplicitConstantsForm.coreArithmeticDef_110 (x : ExplicitConstantsForm n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def IsMatrixAbsLePred2 (L : Finset (MatrixLinearBaseNs n g k f)) : Finset (ExplicitConstantsForm n) :=
  {x ∈ L | ∀ y ∈ L, IsCoreArithmeticExistsPred10 Z κ q d x y → x.2.2.coreArithmeticDef_110 ≤ y.2.2.coreArithmeticDef_110}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def IsCoreArithmeticPropPred60 (B : ℕ) (ζ : CoreArithmeticNs2216 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) : Prop :=
  ∃ c : Finset _, (∀ a, IsAbsEqPred2 q (PolynomialRingsNs1402.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => sumDef_14 f (polynomialRingsDef_916 B),
    MatrixLinearNs662 k ζ y (witt_subspace_eq_zero_lem f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : CoreArithmeticNs2216 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → PolynomialRingsStruct432 g k → CoreArithmeticNs2216 f) :
    Decidable (IsCoreArithmeticPropPred60 κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def absSumDef_26 (H B : ℕ) (ζ : CoreArithmeticNs2216 f) : Finset (MatrixLinearBaseNs n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (wittSubspaceDef_174 g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : PolynomialRingsStruct432 g k => sumDef_14 f (polynomialRingsDef_916 B) |
    IsCoreArithmeticPropPred60 κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), coreArithmeticDef_1830 x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def IsAbsNePred18 (g k q d H B : ℕ) : Finset (Finset (ExplicitConstantsForm n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => sumDef_14 f (polynomialRingsDef_916 B)) ×ˢ sumDef_14 f (polynomialRingsDef_916 B) | CombinatoricsGraphNs2 T H B x.1 ∧
      x.2 ^ (2 * artinGaloisDef_112 g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * artinGaloisDef_112 g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        IsMatrixAbsLePred2 (witt_subspace_eq_zero_lem f B) x.1 q d (absSumDef_26 g k x.1 q T δ H B x.2)

def IsAbsSumLePred22 (S : Finset (Finset (ExplicitConstantsForm n))) : Finset (ExplicitConstantsForm n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.coreArithmeticDef_110 ≤ ∑ x ∈ o', 2 ^ x.coreArithmeticDef_110}.biUnion id

def coreArithmeticDef_2888 (b n S k : ℕ) : ℕ :=
  let B := CoreArithmeticNs120.abelianHeightsDef_336 b n S (abelianHeightsDef_582 b k)
  let D := IsAbelianHeightsNeZeroPred42 b n k B + n * B * (2 * abelianHeightsDef_582 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def coreArithmeticDef_820 (E b : ℕ) : Finset (ExplicitConstantsForm n) :=
  let S := abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E
  let q := (abelianHeightsDef_578 (b + n) S).factorial
  let d := 4 ^ IsCoreArithmeticEqPred2532 (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (polynomialRingsDef_400 g q d).factorial
    let H := coreArithmeticDef_2888 (b + n) (detSumDef_2 T δ b) S k + 2 * artinGaloisDef_112 g k ^ 2
    IsAbsSumLePred22 (IsAbsNePred18 T δ g k q d H (coreArithmeticDef_2746 T H))

def coreArithmeticDef_612 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (ExplicitConstantsForm n) :=
  coreArithmeticDef_820 T δ (artinGaloisDef_182 e C (b + n)) b

open SchemesCurvesGaloisNs4

def IsMatrixSumExistsPred24 : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ (K : AlgClosureLoc10) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      (∀ x ∈ coreArithmeticDef_612 T δ e C b, ∃ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        (∀ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ coreArithmeticDef_612 T δ e C b, CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
          ∀ x ∈ coreArithmeticDef_612 T δ e C b, ∀ y ∈ coreArithmeticDef_612 T δ e C b, ∀ A B : SchemesCurvesNs602 K,
            CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A → CoreArithmeticNs3336 (y.core_arithmetic_eq_lem_110 β) B → Isomorphic A B → x = y

end CoreArithmeticNs2522.CoreArithmeticNs1526
