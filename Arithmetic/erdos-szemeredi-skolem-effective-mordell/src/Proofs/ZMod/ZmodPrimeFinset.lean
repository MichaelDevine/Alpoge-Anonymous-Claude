import Proofs.General.AuxModule2
import Proofs.Computability.PrimeComputable

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

def auxDef_6931 (F : ℕ → ℕ) : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), T.AuxNs406 → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → zmodPrimeDef_9 T s m (F m) J
def auxDef_6964 : Prop := ∀ F : ℕ → ℕ, auxDef_6931 F → aux_sym_5167.E.auxDef_7866 F

def auxDef_9755 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs327 T s m → ∀ (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)),
  aux_decl_877 (up T s b x) ≤ 7 * m ^ 2 * aux_decl_877 x
def sumDef_194 : Prop := ∀ (T : aux_sym_5167.AuxNs4834), T.AuxNs406 → ∀ r ∈ T.rules,
  aux_decl_877 (r.K T.o) = 1 + (r.pl.map fun f => aux_decl_877 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.AuxNs366 (fun a => a.AuxNs149 T.k ∧ a.AuxStruct101 T.small) ∧
    (aux_sym_5167.AuxNs4792.t T.o {f.ϖ} (f.g + r.θ) : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k

def auxDef_8142 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs327 T s m →
  (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a) ∧
  (G.AuxStruct286.AuxStruct4 T.dep s : aux_sym_7815 (aux_sym_6738 T)).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.AuxNs177 T a)
def auxDef_3281 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs327 T s m → ∀ x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V),
  x.AuxNs366 (fun a => a.AuxNs149 T.k ∧ a.AuxStruct101 T.small) → (up T s false x).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T none a)
def finsetDef_297 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs327 T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (aux_sym_5167.AuxNs4792.t z U θ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k →
  (up T s true (.atom (.t z U θ))).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T (some z) a)
def evalDef_20 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏) (b : Bool)
  (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)), (up T s b x).eval val ≤ (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval val
def evalDef_9 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏) (β : G.aux_sym_788 T.dep),
  (G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def evalDef_13 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) {𝔏 : Type} [Lattice 𝔏] (val : aux_sym_6738 T → 𝔏) (r : aux_sym_5167.AuxNs441 T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def optionEvalDef : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε) (v : Option T.V) (x : aux_sym_7815 (aux_sym_6738 T)), x.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) → aux_decl_877 x ≤ w →
  -((3 * (aux_decl_877 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def optionEvalDef_2 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : aux_sym_7815 (aux_sym_6738 T)),
  x.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) → x'.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) → aux_decl_877 x + aux_decl_877 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def auxDef_6924 : Prop := optionEvalDef → optionEvalDef_2

def auxDef_14270 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε), AuxNs327 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.aux_sym_9982 r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def auxDef_10557 : Prop := optionEvalDef_2 → auxDef_8142 → finsetDef_297 → auxDef_3281 → auxDef_9755 → sumDef_194 → auxDef_10747 → auxDef_14270
def auxDef_7660 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε), AuxNs327 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.aux_sym_9982 r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) +
      AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def auxDef_13246 : Prop := optionEvalDef_2 → auxDef_14270 → auxDef_3281 → finsetDef_297 → auxDef_9755 → sumDef_194 → auxDef_10747 → evalDef_13 → auxDef_7660
def sumDef_99 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε), AuxNs327 T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) +
      AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def auxDef_12724 : Prop := auxDef_7660 → optionEvalDef → auxDef_3281 → finsetDef_297 → auxDef_9755 → evalDef_20 → evalDef_9 → sumDef_194 → auxDef_10747 → evalDef_13 → sumDef_99

def zmodPrimeEvalDef : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p)
  (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ) (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)),
  G.aux_sym_7206 s ζ E σ y' x =
    ((up T s b x).map (G.AuxNs470.map fun v : aux_sym_3628 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.aux_sym_7011 ζ E σ)
def zmodDef_215 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.AuxNs406 → aux_sym_5167.E.LogStruct3 T Q J q y e →
  (∀ v, aux_sym_5167.E.auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def sumDef_189 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ), AuxNs327 T s m →
  (∀ x ∈ aux_sym_4681 T s, x.AuxNs366 (aux_sym_6738.AuxNs149 T m) ∧ aux_decl_877 x ≤ 35 * m ^ 3) ∧ ((aux_sym_4681 T s).map aux_decl_877).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ aux_sym_4681 T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ aux_sym_4681 T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ aux_sym_4681 T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ aux_sym_4681 T s
def auxDef_1864 : Prop := auxDef_9755 → auxDef_3281 → finsetDef_297 → sumDef_194 → auxDef_10747 → sumDef_189

def auxDef_7411 : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [AuxStruct315 L₁] [Lattice L₂] [AuxStruct315 L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |AuxStruct315.val a - AuxStruct315.val a'| ≤ α → |AuxStruct315.val (a ⊓ b) - AuxStruct315.val (a' ⊓ b')| ≤ β →
  |AuxStruct315.rel a b - AuxStruct315.rel a' b'| ≤ α + β
def zmodPrimeDef_2 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : AuxNs1724 T s m dp w ε), AuxNs327 T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
    (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.listEvalDef T (aux_sym_4681 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) -
      AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def auxDef_11796 : Prop := zmodPrimeEvalDef → sumDef_189 → auxDef_7411 → zmodPrimeDef_2
def listSumDef_14 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def auxDef_7847 : Prop := ∀ (k m : ℕ) (C γ aux_sym_1581 : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * aux_sym_1581 → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / aux_sym_1581 +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end aux_sym_5167.E.AuxNs3967
