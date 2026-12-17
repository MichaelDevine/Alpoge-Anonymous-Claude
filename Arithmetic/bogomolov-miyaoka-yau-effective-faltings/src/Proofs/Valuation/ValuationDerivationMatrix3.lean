import Proofs.IntermediateField.IntermediateFieldValuationMatrix21
import Proofs.Valuation.ValuationDerivationLinearMap2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev aux_sym_5458 (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : aux_sym_5458 F ρ := (fun j => algebraMap Ω F (e j), 0)

def aux_sym_7793 (κ : Fin ρ → Ω) (g : aux_sym_5458 F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def aux_decl_102 (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def AuxNs38 (E P : Set (Fin ρ → Ω)) (G : Set (aux_sym_5458 F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def aux_sym_302 (ν : aux_sym_3292 L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  aux_sym_2348 ν (.span Ω (ε '' {j | j ≤ i})) - aux_sym_2348 ν (.span Ω (ε '' {j | j < i}))

variable (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0)

def algHomFinsetDef_4 (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def AuxNs2322 (ε : Matrix (Fin r) (Fin r) Ω) (m : aux_sym_3292 L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ AuxNs3290 b.1 (ν b) (m b * ε)

def aux_sym_7170 (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : aux_sym_3292 L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def AuxNs1889 {t : Ω} (ν : aux_sym_3292 L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section complexFinsetDef_3

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure DerivationAlgHomStruct (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (aux_sym_2745 Ω c) = 0
  aux_sym_6637 : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure AuxStruct242 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (aux_sym_5458 K r)) (D aux_sym_9593 aux_sym_4950 : AuxNs190 K) : Prop where
  fld_761 : AuxNs1126 ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, AuxNs1608 b.1 V → ∃ u θ x, AuxStruct27 D V u ∧ AuxStruct27 aux_sym_9593 V θ ∧ AuxStruct27 (-aux_sym_4950) V x ∧ x ∈ V ∧
    AuxNs38 {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : AuxNs1717 fun b : aux_sym_3292 L t => ∀ V, AuxNs1608 b.1 V → AuxStruct27 aux_sym_4950 V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, AuxStruct27 D V u → ∀ g ∈ G,
    aux_sym_7793 κ g ∈ Submodule.span V ((fun f => u • aux_decl_102 A A' f) '' Ψ)

def matrixDef_333 (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (aux_sym_5458 K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def linearMapDef_14 (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (H : AuxNs190 K) : Prop := ∀ E, aux_sym_7037 L Ω E → 0 ≤ B H E

variable (L) in
structure AuxNs2514 (t : Ω) (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (D aux_sym_9593 aux_sym_4950 : AuxNs190 K) (z : ℝ) : Prop where
  fld_2304 : linearMapDef_14 L Ω B D
  fld_1249 : linearMapDef_14 L Ω B aux_sym_9593
  aux_sym_5926 : B (aux_sym_347 K t) (aux_sym_347 K t) = 0
  fL : 0 < B (aux_sym_347 K t) aux_sym_9593
  aux_sym_2217 : 0 ≤ B aux_sym_9593 aux_sym_9593
  aux_sym_5389 : B (aux_sym_347 K t) aux_sym_4950 = 0
  aux_sym_4686 : B D aux_sym_4950 = 0
  aux_sym_5183 : B aux_sym_9593 aux_sym_4950 = 0
  aux_sym_9571 : -z ≤ B aux_sym_4950 aux_sym_4950

end complexFinsetDef_3

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure AuxNs5020 where
  g : aux_sym_5458 F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def AuxNs5020.aux_sym_10448 (c : Ω) (i : AuxNs5020 Ω F ρ) : AuxNs5020 Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def AuxNs5020.aux_sym_192 (j : AuxNs1877 Ω F F) (i : AuxNs5020 Ω F ρ) : AuxNs5020 Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def AuxNs5020.aux_sym_78 (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : AuxNs5020 Ω F ρ) : AuxNs5020 Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def AuxNs5102 (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : aux_sym_3292 L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ aux_sym_5384 X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, aux_sym_5384 X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def sum_aux_3 (X : Frame Ω F) (μ : aux_sym_9762 Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (aux_decl_448 Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def aux_sym_260 (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def aux_sym_78 (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : aux_sym_9762 Ω F, E.X.aux_sym_81 y (E.aux_sym_260 y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ AuxNs1031 d E.a
  pair : ∀ j, E.κ j = aux_sym_1211 E.X E.a (η j)
  reg : ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 (E.X.K y) (E.a y.aux_sym_350 / E.X.D y.aux_sym_350 - ∑ j, E.κ j • E.aux_sym_260 y.R j)
  aux_sym_4531 : ∀ a j, E.Ξ a j = ξ a (η j)
  can : AuxNs5102 L t E.X E.l E.k

variable (L) in
structure AuxNs177 (t : Ω) (j : AuxNs1877 Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section aux_sym_8606

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (AuxNs5020 Ω F ρ))

def aux_sym_7356 : Finset (aux_sym_5458 F ρ) := d.image AuxNs5020.g

def aux_sym_4847 : Finset (Fin ρ → Ω) := d.image AuxNs5020.e

def aux_sym_6786 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def aux_sym_178 (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def aux_sym_8248 (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def aux_decl_65 : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (aux_sym_4847 d : Set (Fin ρ → Ω))}

structure aux_sym_7570 : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (aux_sym_4847 d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → aux_sym_6786 d V ^ 3 = E.l.sup V.valuation ^ n ∧
    aux_sym_178 d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.aux_sym_260 V j) ≤ aux_sym_6786 d V

def AuxNs3805 (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = aux_sym_6786 d V ∧ x ∈ V ∧
  AuxNs38 (aux_decl_65 b d) (aux_sym_4847 d) (aux_sym_7356 d) V u x σ ∧
    V.valuation σ ^ 3 * aux_sym_8248 t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def submoduleDef_63 (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, aux_sym_7793 E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • aux_decl_102 E.a E.X.D i''.φ}

variable (L) in
structure AuxNs781 : Prop where
  adm : aux_sym_7570 E n d
  aux_sym_3124 : ∀ V, AuxNs1608 b V → AuxNs3805 t E b d V
  log : ∀ V, AuxNs1608 b V → submoduleDef_63 E d V
  fld_1326 : ∃ c : L, ∀ v ∈ aux_decl_65 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def matrixDetSubmoduleDef_4 (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ aux_decl_65 b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ aux_decl_65 b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * aux_sym_2928 Ω F - 2) * (aux_sym_6360 (b m'.det) - aux_sym_6360 (b m.det)) + 3 * z ≤ y

def algHomDef_2 (μ : aux_sym_9762 Ω F → ℝ) : Prop := ∀ (y : aux_sym_9762 Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.aux_decl_218 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ aux_sym_6360 (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * aux_sym_6786 d V) ^ 3 * E.l.sup V.valuation ≤ aux_sym_178 d V ^ 3 * aux_sym_8248 t E V

structure AuxNs20 (μ : aux_sym_9762 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  aux_sym_8590 : ∀ V ∈ 𝒱, AuxNs1608 b V
  depth : algHomDef_2 t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = aux_sym_178 d V) → sum_aux_3 E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = aux_sym_6786 d V) → sum_aux_3 E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → sum_aux_3 E.X μ 3 q ≤ 0

variable (L) in
def aux_sym_8606 (y : ℝ) : Prop := AuxNs781 L t E n b d ∧ ∃ z μ 𝒱, matrixDetSubmoduleDef_4 E b d z y ∧ AuxNs20 t E n b d μ 𝒱 z

def AuxNs188 (i : AuxNs5020 Ω F ρ) : Prop :=
  (∀ V, AuxNs1608 b V → i.g ∈ aux_sym_5846 (aux_sym_7356 d) V ∧ V.valuation i.s ≤ aux_sym_6786 d V) ∧
    i.e ∈ Submodule.span b.integer (aux_sym_4847 d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end aux_sym_8606

section Model

variable {S : AuxNs5357 L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325)

def aux_sym_4185 (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * aux_sym_2928 Ω F - 2) * drop (aux_sym_156 b (auxDef_10379 X b M P))
  (aux_sym_156 b (auxDef_10379 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.aux_sym_272 β

def aux_sym_4166 (β : S.aux_sym_10325) : F := if β ∈ P ∨ S.aux_sym_2786 β ∈ P then M.par β else 1

structure aux_sym_6058 (n : ℕ) (G : S.aux_sym_10325 → F) : Prop where
  aux_sym_1281 : AuxStruct59 M G
  aux_sym_6598 : aux_sym_2075 M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < auxDef_3817 M G i

structure AuxNs464 (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.aux_sym_10325 → Fin ρ) : Prop where
  on : AuxNs3290 b (aux_sym_5384 X 2 b) fun j => (w j)⁻¹ • η j
  ball : AuxNs3290 b (aux_sym_156 b (auxDef_10379 X b M P)) η
  edge : ∀ β ∈ P, S.aux_sym_2786 β ∉ P
  aux_sym_2786 : ∀ β, io (S.aux_sym_2786 β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.AuxStruct4 β, ∃ a' ∈ M.AuxStruct4 β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.aux_sym_2786 β) * a'

structure AuxNs100 (io : S.aux_sym_10325 → Fin ρ) (f : Fin ρ → F) (lam : S.aux_sym_10325 → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.aux_decl_218 0 ((E.aux_sym_260 y.R j - lam β j) / M.gen E.X β)
  aux_sym_3679 : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  aux_sym_1727 : ∀ β j, lam (S.aux_sym_2786 β) j = lam β j +
    if (β ∈ P ∨ S.aux_sym_2786 β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.aux_sym_2786 β)) else 0

def aux_sym_10943 (lam : S.aux_sym_10325 → Fin ρ → F) (β : S.aux_sym_10325) : aux_sym_5458 F ρ := (aux_sym_4166 M P β / M.gen X β) • (lam β, 1)

def AuxNs445 (lam : S.aux_sym_10325 → Fin ρ → F) (G : S.aux_sym_10325 → F) (β : S.aux_sym_10325) (g : aux_sym_5458 F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.AuxStruct4 β) ∧ g = G β • ((o, 0) + a • aux_sym_10943 X M P lam β + a' • aux_sym_10943 X M P lam (S.aux_sym_2786 β))

structure sum_aux_2 (τ : Ω) (lam : S.aux_sym_10325 → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.AuxStruct4 β
  keep : ∀ β, ∀ o ∈ M.AuxStruct4 β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.AuxStruct4 β

structure AuxNs6888 (τ : Ω) (lam : S.aux_sym_10325 → Fin ρ → F) (G : S.aux_sym_10325 → F) (d : Finset (AuxNs5020 Ω F ρ)) : Prop where
  aux_sym_8325 : (∀ i ∈ d, i.c = 1) ∧ (aux_sym_4847 d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.AuxStruct4 β, a ∈ V) → aux_sym_6786 d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.AuxStruct4 β, a ∈ V) → aux_sym_5846 (aux_sym_7356 d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {aux_sym_10943 X M P lam β, aux_sym_10943 X M P lam (S.aux_sym_2786 β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.aux_decl_114, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.aux_decl_114, ∃ i ∈ d, i.φ ∈ M.AuxStruct4 β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.AuxStruct4 β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.AuxStruct4 β

end Model

end aux_sym_5167.AuxNs6225.AuxNs18
