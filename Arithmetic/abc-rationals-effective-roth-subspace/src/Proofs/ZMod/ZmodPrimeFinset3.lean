import Proofs.MvPolynomial.MvpolyPrimeLog9

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249 aux_sym_5167
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable (T : aux_sym_5167.AuxNs4834)

def auxDef_2091 : Type := T.V × Bool

instance : Zero (auxDef_2091 T) := ⟨(T.o, false)⟩

abbrev AuxNs1992 : Type := G.AuxNs470 T.dep (auxDef_2091 T)

def AuxNs1992.AuxNs331 (m : ℕ) (a : AuxNs1992 T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def AuxNs1992.AuxNs177 (a : AuxNs1992 T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def AuxNs1992.optionDef_36 : Option T.V → AuxNs1992 T → Prop
  | some z, a => a.y = (z, true) ∨ AuxNs1992.AuxNs177 T a
  | none, a => a.y.2 = false

def auxDef_2052 (s : AuxStruct286) (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) : aux_sym_7815 (AuxNs1992 T) :=
  x.aux_decl_5 fun a => G.AuxStruct286.S T.dep s (G.auxDef_14061 (fun v => ((v, b) : auxDef_2091 T)) a)

structure AuxNs1676 (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [h_step_40215 : aux_sym_7861 carrier]
  value : AuxNs1992 T → carrier
  slope : Option T.V → carrier → ℝ
  fld_1099 : carrier → carrier → ℝ
  fld_368 : aux_sym_5167.AuxNs441 T.ι T.V → aux_sym_5167.AuxNs5604 T.ι T.V → carrier → carrier → ℝ
  eval_fld : ∀ x x' : aux_sym_7815 (AuxNs1992 T), 0 ≤ fld_1099 (x.eval value) (x'.eval value)
  fld_2342 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    fld_368 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * AuxStruct315.rel S S'
  fld_1292 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    fld_368 r f S S'' ≤ fld_368 r f S S' + fld_368 r f S' S''
  fld_2329 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : aux_sym_7815 (AuxNs1992 T)) S,
    fld_368 r f (x.eval value ⊔ x'.eval value) S ≤
      fld_368 r f (x.eval value) S + fld_368 r f (x'.eval value) S +
        fld_1099 (x.eval value) (x'.eval value)
  fld_1195 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : aux_sym_7815 (AuxNs1992 T)) S,
    fld_368 r f S (x.eval value ⊓ x'.eval value) ≤
      fld_368 r f S (x.eval value) + fld_368 r f S (x'.eval value) +
        fld_1099 (x.eval value) (x'.eval value)
  aux_sym_2127 : ∀ v (x : aux_sym_7815 (AuxNs1992 T)), x.AuxNs366 (AuxNs1992.AuxNs331 T m) → aux_decl_877 x ≤ w →
    slope v (x.eval value) ≤ ε
  fld_1729 : ∀ v (x x' : aux_sym_7815 (AuxNs1992 T)),
    slope v (x.eval value) + slope v (x'.eval value) + fld_1099 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  fld_1616 : ∀ v a, AuxNs1992.AuxNs331 T m a → AuxNs1992.optionDef_36 T v a → -ε ≤ slope v (value a)
  fld_1755 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    fld_368 r f (value (G.AuxStruct286.aux_sym_3679 T.dep s ((r.z, true) : auxDef_2091 T) {f.ϖ}
        r.θ))
      (value (G.AuxStruct286.aux_sym_3679 T.dep s (0 : auxDef_2091 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : aux_sym_7815 (AuxNs1992 T), x.AuxNs366 (AuxNs1992.AuxNs331 T m) →
    x'.AuxNs366 (AuxNs1992.AuxNs331 T m) → x.AuxNs366 (AuxNs1992.optionDef_36 T (some r.z)) →
    x'.AuxNs366 (AuxNs1992.optionDef_36 T none) → aux_decl_877 x + aux_decl_877 x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        AuxStruct315.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => fld_368 r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] AuxNs1676.h_step_40215

def AuxNs1676.primeDef_155 {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AuxNs1676 T s m dp w ε) (𝒲 : List (aux_sym_7815 (AuxNs1992 T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
    (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (aux_sym_10172 : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |AuxStruct315.val (x.eval L.value) -
    AuxStruct315.val ((x.map (G.AuxNs470.map fun v : auxDef_2091 T => aux_sym_10172 v.1)).eval (G.aux_sym_7011 ζ E σ))| ≤ aux_decl_877 x * ε

def listDef_38 (s : AuxStruct286) : List (aux_sym_7815 (AuxNs1992 T)) := T.rules.flatMap fun r =>
  auxDef_2052 T s true r.S :: (auxDef_2052 T s true r.S ⊓ auxDef_2052 T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [auxDef_2052 T s true r.S ⊓ auxDef_2052 T s false f.P,
        auxDef_2052 T s true r.S ⊓ auxDef_2052 T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def zmodPrimeDef_13 (s : AuxStruct286) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, aux_sym_5167.E.LogStruct3 T Q J q y e →
    ∃ L : AuxNs1676 T s m (fun v l => aux_sym_17 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p)
        (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ) (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ AuxNs4096.AuxNs124 ζ (σ ^ 2) ∧ aux_sym_1256.AuxNs2909 (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, aux_sym_5167.E.auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.primeDef_155 T (listDef_38 T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure AuxNs756 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) : Prop where
  fld_151 : T.AuxNs406
  aux_sym_10950 : ∀ l, T.τ l ≤ 1
  aux_sym_5500 : T.k ≤ m
  aux_sym_4136 : s.A ≤ m
  aux_sym_4997 : s.ε ≤ 1
  aux_sym_9794 : s.N ≤ 1
  fld_1245 : 1 ≤ m * s.N

def AuxNs1676.evalDef_33 {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AuxNs1676 T s m dp w ε) (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) : L.carrier :=
  (auxDef_2052 T s b x).eval L.value

def auxDef_4164 (F : ℕ → ℕ) : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), T.AuxNs406 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → zmodPrimeDef_13 T s m (F m) J

def auxDef_10803 : Prop := ∀ (T : aux_sym_5167.AuxNs4834), T.AuxNs406 → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.AuxNs366 (AuxNs4792.AuxNs149 k') ∧ (r.K T.o).AuxNs366 (AuxNs4792.AuxNs149 k') ∧ aux_decl_877 (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.AuxNs366 (AuxNs4792.AuxNs149 k') ∧ aux_decl_877 f.P ≤
      T.k ∧
    (aux_sym_7815.atom (AuxNs4792.t r.z {f.ϖ} r.θ) : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)).AuxNs366
        (AuxNs4792.AuxNs149 k')

def auxDef_10917 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs756 T s m →
  ∀ (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)), aux_decl_877 (auxDef_2052 T s b x) ≤ 7 * m ^ 2 * aux_decl_877 x

def sumDef_75 : Prop := ∀ (T : aux_sym_5167.AuxNs4834), T.AuxNs406 → ∀ r ∈ T.rules,
  aux_decl_877 (r.K T.o) = 1 + (r.pl.map fun f => aux_decl_877 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.AuxNs366 (fun a => a.AuxNs149 T.k ∧ a.AuxStruct101 T.small) ∧
    (AuxNs4792.t T.o {f.ϖ} (f.g + r.θ) : aux_sym_5167.AuxNs4792 T.ι
        T.V).AuxNs149 T.k

def auxDef_2634 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs756 T s m →
  ∀ x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V), x.AuxNs366
      (fun a => a.AuxNs149 T.k ∧ a.AuxStruct101 T.small) →
    (auxDef_2052 T s false x).AuxNs366 (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T none a)

def finsetDef_236 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs756 T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (AuxNs4792.t z U θ : aux_sym_5167.AuxNs4792 T.ι
      T.V).AuxNs149 T.k →
    (auxDef_2052 T s true (.atom (.t z U θ))).AuxNs366
      (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T (some z) a)

def sumDef_76 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs756 T s m →
  (∀ x ∈ listDef_38 T s, x.AuxNs366 (AuxNs1992.AuxNs331 T m) ∧ aux_decl_877 x ≤ 35 * m ^ 3) ∧
  ((listDef_38 T s).map aux_decl_877).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, auxDef_2052 T s true r.S ∈ listDef_38 T s ∧
    (auxDef_2052 T s true r.S ⊓ auxDef_2052 T s false (r.K T.o)) ∈ listDef_38 T s ∧
    ∀ f ∈ r.pl, (auxDef_2052 T s true r.S ⊓ auxDef_2052 T s false f.P) ∈ listDef_38 T s ∧
      (auxDef_2052 T s true r.S ⊓ auxDef_2052 T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ listDef_38 T s

def auxDef_7276 : Prop := auxDef_10917 → auxDef_2634 → finsetDef_236 →
  sumDef_75 → auxDef_10803 → sumDef_76

end aux_sym_4781.AuxNs2484
