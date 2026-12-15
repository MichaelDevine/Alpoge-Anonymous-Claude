module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyStruct100
public import Proofs.PolynomialRings.AbelianHeightsPrimeStruct106

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

abbrev PolynomialRingsNs810 := List (List ℕ × ℤ)

namespace PolynomialRingsNs810

def mvpolyPolyProdDef (n : ℕ) (c : PolynomialRingsNs810) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : PolynomialRingsNs810) : PolynomialRingsNs810 := p ++ q

def mvpoly_poly_eq_lem_14 (p : PolynomialRingsNs810) : PolynomialRingsNs810 := p.map fun t => (t.1, -t.2)

def core_arithmetic_prop_lem_12 (p q : PolynomialRingsNs810) : PolynomialRingsNs810 := add p (mvpoly_poly_eq_lem_14 q)

def polynomialRingsDef_554 (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : PolynomialRingsNs810) : PolynomialRingsNs810 :=
  p.flatMap fun s => q.map fun t => (polynomialRingsDef_554 s.1 t.1, s.2 * t.2)

def const (a : ℤ) : PolynomialRingsNs810 := [([], a)]

def pow (p : PolynomialRingsNs810) : ℕ → PolynomialRingsNs810
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def polynomialRingsDef_42 (i : ℕ) : PolynomialRingsNs810 := [(List.replicate i 0 ++ [1], 1)]

def mvpoly_poly_eq_of_computable_lem (i : ℕ) (p : PolynomialRingsNs810) : PolynomialRingsNs810 :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : PolynomialRingsNs810) : PolynomialRingsNs810 := p.map fun t => (t.1.take n, t.2)

def polynomialRingsDef_58 (l : List (PolynomialRingsNs810 × PolynomialRingsNs810)) : PolynomialRingsNs810 :=
  (l.map fun x => mul x.1 x.2).foldr add []

def polynomialRingsDef_18 (lam : List ℤ) : PolynomialRingsNs810 :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def polynomialRingsDef_478 (n : ℕ) (lam : List ℤ) (p : PolynomialRingsNs810) : PolynomialRingsNs810 :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (polynomialRingsDef_18 lam) (t.1.getD n 0))

def polynomialRingsDef_182 (n : ℕ) (p : PolynomialRingsNs810) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def polynomialRingsDef_572 (n : ℕ) (p q : PolynomialRingsNs810) : Bool :=
  (p ++ q).all fun t => polynomialRingsDef_182 n p t.1 == polynomialRingsDef_182 n q t.1

def absDef_58 (n : ℕ) (ok : ℕ → Bool) (p : PolynomialRingsNs810) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : PolynomialRingsNs810) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end PolynomialRingsNs810

structure PolynomialRingsNs964 where
  mvpolyPolyDef_320 : List ℤ
  others : List ℕ
  degree : ℕ
  leading : PolynomialRingsNs810
  remainder : PolynomialRingsNs810
  denominator : PolynomialRingsNs810
  val_fld_4702 : List PolynomialRingsNs810
  delta : PolynomialRingsNs810
  discriminant : PolynomialRingsNs810
  artin_galois_eq_lem_1140 : PolynomialRingsNs810 × PolynomialRingsNs810
  artinGaloisDef_70 : PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810
  membership : List (List PolynomialRingsNs810)
  val_fld_1352 : ℕ
  cover : List (List PolynomialRingsNs810 × List PolynomialRingsNs810)

abbrev polynomialRingsDef_286 :=
  List ℤ × List ℕ × ℕ × PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810 × List PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810 ×
    (PolynomialRingsNs810 × PolynomialRingsNs810) × (PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810 × PolynomialRingsNs810) × List (List PolynomialRingsNs810) ×
      ℕ × List (List PolynomialRingsNs810 × List PolynomialRingsNs810)

def PolynomialRingsNs964.polynomialRingsDef_394 : PolynomialRingsNs964 ≃ polynomialRingsDef_286 where
  toFun s := (s.mvpolyPolyDef_320, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.val_fld_4702, s.delta, s.discriminant, s.artin_galois_eq_lem_1140, s.artinGaloisDef_70, s.membership, s.val_fld_1352,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PolynomialRingsNs964 := Primcodable.ofEquiv _ PolynomialRingsNs964.polynomialRingsDef_394

instance : Inhabited PolynomialRingsNs964 :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace PolynomialRingsNs964

variable (n : ℕ) (s : PolynomialRingsNs964)

open PolynomialRingsNs810

def degDef_2 : PolynomialRingsNs810 :=
  add (mul s.leading (pow (polynomialRingsDef_42 n) s.degree)) s.remainder

def equations : List PolynomialRingsNs810 :=
  s.degDef_2 n :: (s.others.zip s.val_fld_4702).map fun x => core_arithmetic_prop_lem_12 (mul s.denominator (polynomialRingsDef_42 x.1)) x.2

def polynomialRingsDef_1224 (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List PolynomialRingsNs810) (core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810) : Bool :=
  let m := n + 1
  let G := s.degDef_2 n
  let mvpoly_poly_exists_lem_76 := s.equations n
  let h_abs_eq_hyp_2 := fun i => s.polynomialRingsDef_1224 n i || i == n
  s.mvpolyPolyDef_320.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.val_fld_4702.length == s.others.length &&
    absDef_58 m (s.polynomialRingsDef_1224 n) s.leading && absDef_58 m h_abs_eq_hyp_2 s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    absDef_58 m (s.polynomialRingsDef_1224 n) s.denominator && s.val_fld_4702.all (absDef_58 m h_abs_eq_hyp_2) &&
    absDef_58 m (s.polynomialRingsDef_1224 n) s.discriminant &&
    polynomialRingsDef_572 m (add (mul s.artin_galois_eq_lem_1140.1 G) (mul s.artin_galois_eq_lem_1140.2 (mvpoly_poly_eq_of_computable_lem n G))) s.discriminant &&
    polynomialRingsDef_572 m (mul s.leading s.artinGaloisDef_70.1) s.delta &&
    polynomialRingsDef_572 m (mul s.denominator s.artinGaloisDef_70.2.1) s.delta &&
    polynomialRingsDef_572 m (mul s.discriminant s.artinGaloisDef_70.2.2.1) s.delta &&
    polynomialRingsDef_572 m (mul (mul (mvpoly_poly_eq_of_computable_lem n G) (pow s.denominator s.others.length)) s.artinGaloisDef_70.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == mvpoly_poly_exists_lem_76.length &&
      polynomialRingsDef_572 m (mul s.delta x.1) (polynomialRingsDef_58 (x.2.zip mvpoly_poly_exists_lem_76))) &&
    s.cover.length == mvpoly_poly_exists_lem_76.length &&
    (mvpoly_poly_exists_lem_76.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == core_arithmetic_eq_lem_11594.length &&
      polynomialRingsDef_572 n (mul (pow (polynomialRingsDef_478 n s.mvpolyPolyDef_320 s.delta) s.val_fld_1352)
              (pow (polynomialRingsDef_478 n s.mvpolyPolyDef_320 x.1) s.val_fld_1352))
        (add (polynomialRingsDef_58 (x.2.1.zip ρ)) (polynomialRingsDef_58 (x.2.2.zip core_arithmetic_eq_lem_11594))))

def polynomialRingsDef_624 : PolynomialRingsNs810 := polynomialRingsDef_478 n s.mvpolyPolyDef_320 s.delta

def size : ℕ :=
  n + 1 + (s.mvpolyPolyDef_320.map Int.natAbs).sum + ((s.delta :: s.equations n).map (PolynomialRingsNs810.size (n + 1))).sum

end PolynomialRingsNs964

abbrev polynomialRingsDef_492 := List PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 × ℤ

def polynomialRingsDef_890 (n : ℕ) (ρ : List PolynomialRingsNs810) (c : polynomialRingsDef_492) : Bool :=
  let h_eq_hyp_7356 := c.1.map (PolynomialRingsNs964.polynomialRingsDef_624 n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    PolynomialRingsNs810.polynomialRingsDef_572 n (PolynomialRingsNs810.add (PolynomialRingsNs810.polynomialRingsDef_58 (c.2.1.zip ρ))
      (PolynomialRingsNs810.polynomialRingsDef_58 (c.2.2.1.zip h_eq_hyp_7356))) (PolynomialRingsNs810.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (h_eq_hyp_7356.take t))

def polynomialRingsDef_834 (n : ℕ) (c : polynomialRingsDef_492) : ℕ := (c.1.map (PolynomialRingsNs964.size n)).sum + n + 1

def IsIdealAbsExistsPred10 : Prop :=
  ∀ (n : ℕ) (ρ : List PolynomialRingsNs810) (c : polynomialRingsDef_492), polynomialRingsDef_890 n ρ c = true →
    ∃ (V : Fin c.1.length → WittSubspaceNs72 (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).ArtinGaloisNs92 ∧ (V t).AbelianHeightsNs38 (polynomialRingsDef_834 n c) ∧ ∀ l, |lam t l| ≤ polynomialRingsDef_834 n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).mvpolyPolyProdDef n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).mvpolyPolyProdDef n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def IsPolynomialRingsExistsPred168 : Prop :=
  ∀ (n : ℕ) (ρ : List PolynomialRingsNs810), ∃ c : polynomialRingsDef_492, polynomialRingsDef_890 n ρ c = true

def IsComputableEqPred134 : Prop :=
  Computable (fun x : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => polynomialRingsDef_890 x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × polynomialRingsDef_492 => polynomialRingsDef_834 x.1 x.2)


def MatrixLinearNs2574 : Prop :=
  (∀ (n : ℕ) (p q : PolynomialRingsNs810), (PolynomialRingsNs810.add p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n + q.mvpolyPolyProdDef n) ∧
  (∀ (n : ℕ) (p q : PolynomialRingsNs810), (PolynomialRingsNs810.core_arithmetic_prop_lem_12 p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n - q.mvpolyPolyProdDef n) ∧
  (∀ (n : ℕ) (p q : PolynomialRingsNs810), (PolynomialRingsNs810.mul p q).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n * q.mvpolyPolyProdDef n) ∧
  (∀ (n : ℕ) (p : PolynomialRingsNs810) (k : ℕ), (PolynomialRingsNs810.pow p k).mvpolyPolyProdDef n = p.mvpolyPolyProdDef n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (PolynomialRingsNs810.const a).mvpolyPolyProdDef n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (PolynomialRingsNs810.polynomialRingsDef_42 i).mvpolyPolyProdDef n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : PolynomialRingsNs810),
    (PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem i p).mvpolyPolyProdDef n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mvpolyPolyProdDef n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : PolynomialRingsNs810), lam.length = n →
    (PolynomialRingsNs810.polynomialRingsDef_478 n lam p).mvpolyPolyProdDef n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mvpolyPolyProdDef (n + 1))) ∧
  (∀ (n : ℕ) (p : PolynomialRingsNs810), (PolynomialRingsNs810.trunc n p).mvpolyPolyProdDef (n + 1) = rename Fin.castSucc (p.mvpolyPolyProdDef n)) ∧
  (∀ (n : ℕ) (l : List (PolynomialRingsNs810 × PolynomialRingsNs810)),
    (PolynomialRingsNs810.polynomialRingsDef_58 l).mvpolyPolyProdDef n = (l.map fun x => x.1.mvpolyPolyProdDef n * x.2.mvpolyPolyProdDef n).sum) ∧
  (∀ (n : ℕ) (p q : PolynomialRingsNs810), PolynomialRingsNs810.polynomialRingsDef_572 n p q = true ↔ p.mvpolyPolyProdDef n = q.mvpolyPolyProdDef n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : PolynomialRingsNs810), PolynomialRingsNs810.absDef_58 n ok p = true →
    ∀ v ∈ (p.mvpolyPolyProdDef n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : PolynomialRingsNs810), (p.mvpolyPolyProdDef n).totalDegree ≤ PolynomialRingsNs810.size n p ∧
    ∀ a, |(p.mvpolyPolyProdDef n).coeff a| ≤ PolynomialRingsNs810.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : PolynomialRingsNs810), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.mvpolyPolyProdDef n).degreeOf i < d)

def IsPolynomialRingsEqPred696 : Prop := MatrixLinearNs2574 → IsIdealAbsExistsPred10

def IsComputableEqPred110 : Prop :=
  Computable₂ PolynomialRingsNs810.add ∧ Computable PolynomialRingsNs810.mvpoly_poly_eq_lem_14 ∧ Computable₂ PolynomialRingsNs810.mul ∧
  Computable₂ PolynomialRingsNs810.pow ∧ Computable PolynomialRingsNs810.const ∧ Computable PolynomialRingsNs810.polynomialRingsDef_42 ∧
  Computable₂ PolynomialRingsNs810.mvpoly_poly_eq_of_computable_lem ∧ Computable₂ PolynomialRingsNs810.trunc ∧ Computable PolynomialRingsNs810.polynomialRingsDef_58 ∧
  Computable (fun x : ℕ × List ℤ × PolynomialRingsNs810 => PolynomialRingsNs810.polynomialRingsDef_478 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × PolynomialRingsNs810 × PolynomialRingsNs810 => PolynomialRingsNs810.polynomialRingsDef_572 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × PolynomialRingsNs810 =>
    PolynomialRingsNs810.absDef_58 x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ PolynomialRingsNs810.size

def IsPolynomialRingsEqPred432 : Prop := IsComputableEqPred110 → IsComputableEqPred134

def MvpolyPolyIdealStruct92 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    IsMvpolyPolyPropPred88 ρ s →
    ∃ (V : Fin (m s) → WittSubspaceNs72 (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).ArtinGaloisNs92 ∧ (V t).AbelianHeightsNs38 (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def IsComputableExistsPred218 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ MvpolyPolyIdealStruct92 m s'

def IsPolynomialRingsEqPred1124 : Prop :=
  IsIdealAbsExistsPred10 → IsPolynomialRingsExistsPred168 → IsComputableEqPred134 → IsComputableExistsPred218

def MvpolyPolyCoeffStruct48 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), IsMvpolyPolyPropPred88 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, Arithmetic2.artinGaloisDef (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      Arithmetic2.artinGaloisDef M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
          P ∈ PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.IsSubmoduleAbsLePred p _ _ 1 k ∧
          R ∈ PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.IsSubmoduleAbsLePred p _ _ 1 k ∧
          P ∈ PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.IsSubmoduleAbsLePred p _ _ τ γ ∧
          PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) _
            (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S]
            (x : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) _ x P =
              PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) _ x
                (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.IsPolynomialRingsExistsPred102 p _ _ (X u) * R)) →
      Arithmetic2.artinGaloisDef (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def IsComputableExistsPred94 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ MvpolyPolyCoeffStruct48 J₀

def IsPolynomialRingsEqPred430 : Prop :=
  IsComputableExistsPred156 → IsComputableExistsPred218 → IsComputableExistsPred94

end Arithmetic2.AbelianHeights
