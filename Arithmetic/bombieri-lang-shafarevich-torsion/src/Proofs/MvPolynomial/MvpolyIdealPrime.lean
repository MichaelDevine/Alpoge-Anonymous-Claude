module
public import Proofs.MvPolynomial.MvpolyPrimeComputableDefs
public import Proofs.MvPolynomial.MvpolyPrimeComputable

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

abbrev AuxNs2550 := List (List ℕ × ℤ)

namespace AuxNs2550

def aux_sym_131 (n : ℕ) (c : AuxNs2550) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : AuxNs2550) : AuxNs2550 := p ++ q

def aux_sym_191 (p : AuxNs2550) : AuxNs2550 := p.map fun t => (t.1, -t.2)

def aux_sym_60 (p q : AuxNs2550) : AuxNs2550 := add p (aux_sym_191 q)

def listDef_41 (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : AuxNs2550) : AuxNs2550 :=
  p.flatMap fun s => q.map fun t => (listDef_41 s.1 t.1, s.2 * t.2)

def const (a : ℤ) : AuxNs2550 := [([], a)]

def pow (p : AuxNs2550) : ℕ → AuxNs2550
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def aux_sym_353 (i : ℕ) : AuxNs2550 := [(List.replicate i 0 ++ [1], 1)]

def aux_decl_121 (i : ℕ) (p : AuxNs2550) : AuxNs2550 :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : AuxNs2550) : AuxNs2550 := p.map fun t => (t.1.take n, t.2)

def aux_decl_468 (l : List (AuxNs2550 × AuxNs2550)) : AuxNs2550 :=
  (l.map fun x => mul x.1 x.2).foldr add []

def aux_decl_186 (lam : List ℤ) : AuxNs2550 :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def listDef_36 (n : ℕ) (lam : List ℤ) (p : AuxNs2550) : AuxNs2550 :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (aux_decl_186 lam) (t.1.getD n 0))

def auxDef_1910 (n : ℕ) (p : AuxNs2550) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def auxDef_6451 (n : ℕ) (p q : AuxNs2550) : Bool :=
  (p ++ q).all fun t => auxDef_1910 n p t.1 == auxDef_1910 n q t.1

def listDef_14 (n : ℕ) (ok : ℕ → Bool) (p : AuxNs2550) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : AuxNs2550) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end AuxNs2550

structure AuxNs2933 where
  aux_sym_2463 : List ℤ
  others : List ℕ
  degree : ℕ
  leading : AuxNs2550
  remainder : AuxNs2550
  denominator : AuxNs2550
  aux_sym_7772 : List AuxNs2550
  delta : AuxNs2550
  discriminant : AuxNs2550
  aux_sym_1393 : AuxNs2550 × AuxNs2550
  aux_sym_394 : AuxNs2550 × AuxNs2550 × AuxNs2550 × AuxNs2550
  membership : List (List AuxNs2550)
  fld_619 : ℕ
  cover : List (List AuxNs2550 × List AuxNs2550)

abbrev listDef_23 :=
  List ℤ × List ℕ × ℕ × AuxNs2550 × AuxNs2550 × AuxNs2550 × List AuxNs2550 × AuxNs2550 × AuxNs2550 ×
    (AuxNs2550 × AuxNs2550) × (AuxNs2550 × AuxNs2550 × AuxNs2550 × AuxNs2550) × List (List AuxNs2550) ×
      ℕ × List (List AuxNs2550 × List AuxNs2550)

def AuxNs2933.auxDef_4368 : AuxNs2933 ≃ listDef_23 where
  toFun s := (s.aux_sym_2463, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.aux_sym_7772, s.delta, s.discriminant, s.aux_sym_1393, s.aux_sym_394, s.membership, s.fld_619,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable AuxNs2933 := Primcodable.ofEquiv _ AuxNs2933.auxDef_4368

instance : Inhabited AuxNs2933 :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace AuxNs2933

variable (n : ℕ) (s : AuxNs2933)

open AuxNs2550

def auxDef_5703 : AuxNs2550 :=
  add (mul s.leading (pow (aux_sym_353 n) s.degree)) s.remainder

def equations : List AuxNs2550 :=
  s.auxDef_5703 n :: (s.others.zip s.aux_sym_7772).map fun x => aux_sym_60 (mul s.denominator (aux_sym_353 x.1)) x.2

def aux_decl_1012 (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List AuxNs2550) (aux_sym_5141 : List AuxNs2550) : Bool :=
  let m := n + 1
  let G := s.auxDef_5703 n
  let aux_sym_2835 := s.equations n
  let h_step_2026 := fun i => s.aux_decl_1012 n i || i == n
  s.aux_sym_2463.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.aux_sym_7772.length == s.others.length &&
    listDef_14 m (s.aux_decl_1012 n) s.leading && listDef_14 m h_step_2026 s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    listDef_14 m (s.aux_decl_1012 n) s.denominator && s.aux_sym_7772.all (listDef_14 m h_step_2026) &&
    listDef_14 m (s.aux_decl_1012 n) s.discriminant &&
    auxDef_6451 m (add (mul s.aux_sym_1393.1 G) (mul s.aux_sym_1393.2 (aux_decl_121 n G))) s.discriminant &&
    auxDef_6451 m (mul s.leading s.aux_sym_394.1) s.delta &&
    auxDef_6451 m (mul s.denominator s.aux_sym_394.2.1) s.delta &&
    auxDef_6451 m (mul s.discriminant s.aux_sym_394.2.2.1) s.delta &&
    auxDef_6451 m (mul (mul (aux_decl_121 n G) (pow s.denominator s.others.length)) s.aux_sym_394.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == aux_sym_2835.length &&
      auxDef_6451 m (mul s.delta x.1) (aux_decl_468 (x.2.zip aux_sym_2835))) &&
    s.cover.length == aux_sym_2835.length &&
    (aux_sym_2835.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == aux_sym_5141.length &&
      auxDef_6451 n (mul (pow (listDef_36 n s.aux_sym_2463 s.delta) s.fld_619)
              (pow (listDef_36 n s.aux_sym_2463 x.1) s.fld_619))
        (add (aux_decl_468 (x.2.1.zip ρ)) (aux_decl_468 (x.2.2.zip aux_sym_5141))))

def auxDef_7038 : AuxNs2550 := listDef_36 n s.aux_sym_2463 s.delta

def size : ℕ :=
  n + 1 + (s.aux_sym_2463.map Int.natAbs).sum + ((s.delta :: s.equations n).map (AuxNs2550.size (n + 1))).sum

end AuxNs2933

abbrev listDef_37 := List AuxNs2933 × List AuxNs2550 × List AuxNs2550 × ℤ

def listDef_71 (n : ℕ) (ρ : List AuxNs2550) (c : listDef_37) : Bool :=
  let h_step_42086 := c.1.map (AuxNs2933.auxDef_7038 n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    AuxNs2550.auxDef_6451 n (AuxNs2550.add (AuxNs2550.aux_decl_468 (c.2.1.zip ρ))
      (AuxNs2550.aux_decl_468 (c.2.2.1.zip h_step_42086))) (AuxNs2550.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (h_step_42086.take t))

def auxDef_9285 (n : ℕ) (c : listDef_37) : ℕ := (c.1.map (AuxNs2933.size n)).sum + n + 1

def idealListAevalDef : Prop :=
  ∀ (n : ℕ) (ρ : List AuxNs2550) (c : listDef_37), listDef_71 n ρ c = true →
    ∃ (V : Fin c.1.length → AuxNs426 (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).AuxNs456 ∧ (V t).AuxNs597 (auxDef_9285 n c) ∧ ∀ l, |lam t l| ≤ auxDef_9285 n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).aux_sym_131 n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).aux_sym_131 n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def listDef_34 : Prop :=
  ∀ (n : ℕ) (ρ : List AuxNs2550), ∃ c : listDef_37, listDef_71 n ρ c = true

def computableListDef_12 : Prop :=
  Computable (fun x : ℕ × List AuxNs2550 × listDef_37 => listDef_71 x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × listDef_37 => auxDef_9285 x.1 x.2)


def AuxNs6066 : Prop :=
  (∀ (n : ℕ) (p q : AuxNs2550), (AuxNs2550.add p q).aux_sym_131 n = p.aux_sym_131 n + q.aux_sym_131 n) ∧
  (∀ (n : ℕ) (p q : AuxNs2550), (AuxNs2550.aux_sym_60 p q).aux_sym_131 n = p.aux_sym_131 n - q.aux_sym_131 n) ∧
  (∀ (n : ℕ) (p q : AuxNs2550), (AuxNs2550.mul p q).aux_sym_131 n = p.aux_sym_131 n * q.aux_sym_131 n) ∧
  (∀ (n : ℕ) (p : AuxNs2550) (k : ℕ), (AuxNs2550.pow p k).aux_sym_131 n = p.aux_sym_131 n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (AuxNs2550.const a).aux_sym_131 n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (AuxNs2550.aux_sym_353 i).aux_sym_131 n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : AuxNs2550),
    (AuxNs2550.aux_decl_121 i p).aux_sym_131 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aux_sym_131 n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : AuxNs2550), lam.length = n →
    (AuxNs2550.listDef_36 n lam p).aux_sym_131 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aux_sym_131 (n + 1))) ∧
  (∀ (n : ℕ) (p : AuxNs2550), (AuxNs2550.trunc n p).aux_sym_131 (n + 1) = rename Fin.castSucc (p.aux_sym_131 n)) ∧
  (∀ (n : ℕ) (l : List (AuxNs2550 × AuxNs2550)),
    (AuxNs2550.aux_decl_468 l).aux_sym_131 n = (l.map fun x => x.1.aux_sym_131 n * x.2.aux_sym_131 n).sum) ∧
  (∀ (n : ℕ) (p q : AuxNs2550), AuxNs2550.auxDef_6451 n p q = true ↔ p.aux_sym_131 n = q.aux_sym_131 n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : AuxNs2550), AuxNs2550.listDef_14 n ok p = true →
    ∀ v ∈ (p.aux_sym_131 n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : AuxNs2550), (p.aux_sym_131 n).totalDegree ≤ AuxNs2550.size n p ∧
    ∀ a, |(p.aux_sym_131 n).coeff a| ≤ AuxNs2550.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : AuxNs2550), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.aux_sym_131 n).degreeOf i < d)

def auxDef_6294 : Prop := AuxNs6066 → idealListAevalDef

def computableListDef_11 : Prop :=
  Computable₂ AuxNs2550.add ∧ Computable AuxNs2550.aux_sym_191 ∧ Computable₂ AuxNs2550.mul ∧
  Computable₂ AuxNs2550.pow ∧ Computable AuxNs2550.const ∧ Computable AuxNs2550.aux_sym_353 ∧
  Computable₂ AuxNs2550.aux_decl_121 ∧ Computable₂ AuxNs2550.trunc ∧ Computable AuxNs2550.aux_decl_468 ∧
  Computable (fun x : ℕ × List ℤ × AuxNs2550 => AuxNs2550.listDef_36 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × AuxNs2550 × AuxNs2550 => AuxNs2550.auxDef_6451 x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × AuxNs2550 =>
    AuxNs2550.listDef_14 x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ AuxNs2550.size

def auxDef_4128 : Prop := computableListDef_11 → computableListDef_12

def mvpolyIdealOptionDef_2 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    mvpolyCardCoeffDef_2 ρ s →
    ∃ (V : Fin (m s) → AuxNs426 (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).AuxNs456 ∧ (V t).AuxNs597 (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def computableDef_186 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ mvpolyIdealOptionDef_2 m s'

def auxDef_9526 : Prop :=
  idealListAevalDef → listDef_34 → computableListDef_12 → computableDef_186

def mvpolyPrimeCoeffDef_16 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), mvpolyCardCoeffDef_2 ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      aux_sym_5167.aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
          P ∈ aux_sym_4249.AuxNs4096.aux_sym_9450.submoduleDef_45 p _ _ 1 k ∧
          R ∈ aux_sym_4249.AuxNs4096.aux_sym_9450.submoduleDef_45 p _ _ 1 k ∧
          P ∈ aux_sym_4249.AuxNs4096.aux_sym_9450.submoduleDef_45 p _ _ τ γ ∧
          aux_sym_4249.AuxNs4096.aux_sym_9450.ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) _
            (aux_sym_4249.AuxNs4096.aux_sym_9450.wittDef_21 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S]
            (x : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3628 p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            aux_sym_4249.AuxNs4096.aux_sym_9450.ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) _ x P =
              aux_sym_4249.AuxNs4096.aux_sym_9450.ev (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) _ x
                (aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_2528 p _ _ (X u) * R)) →
      aux_sym_5167.aux_sym_17 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computableDef_81 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ mvpolyPrimeCoeffDef_16 J₀

def auxDef_4111 : Prop :=
  computableDef_130 → computableDef_186 → computableDef_81

end aux_sym_5167.aux_sym_6953
