import Proofs.NumberField.NumberFieldDistLogDefs3
import Proofs.WittVector.WittNumberFieldMatrix3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)
open aux_sym_5167.E.AuxStruct286 (nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

def nnrealEvalDef_3 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ),
  (∀ z (s t : aux_sym_788 dep → ℝ≥0) b, auxDef_594 (aux_sym_4865 K z s t b)) ∧
  ∀ {α : Type} (U : α → auxDef_1434 K dep) (x : aux_sym_7815 α), (∀ i, auxDef_594 (U i)) → auxDef_594 (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def nnrealDef_113 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  N * (K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) - 3 * K.aux_sym_5656 9 * K.lam * K.J) ≤ A.D y
def nnrealDef_137 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (w : AuxStruct196 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) w x (K.aux_sym_5656 60) 100 1 →
  aux_sym_2804 x.aux_sym_2728 ≤ K.Q * K.lam → A.logDef_120 a.q a.Λ x ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.aux_sym_5656 4 ∧ -(K.aux_sym_5656 4 * K.J) ≤ A.AuxNs3026 a.q a.Λ (x.step l)
def nnrealDef_44 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.Std → AuxNs38 K dep τ → Nonempty a.AuxNs3819

def nnrealDef_225 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  nnrealDef_157 s t → K.aux_sym_8586 a.F (auxDef_5215 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.AuxNs915 (y.step l) (aux_sym_4865 K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def nnrealDef_203 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : auxDef_1434 K dep) (ϱ h_step_25787 : ℝ) (c c' : ℕ), a.AuxNs915 T U ϱ c →
  (ϱ ≤ h_step_25787 → c ≤ c' → a.AuxNs915 T U h_step_25787 c') ∧ (a.AuxNs915 T' U' h_step_25787 c' → c + c' ≤ K.Q ^ 9 →
    a.AuxNs915 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.AuxNs915 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def AuxNs6771 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → auxDef_1434 K dep) (ϱ : ℝ) (c : ℕ) (x : aux_sym_7815 α),
    x.AuxNs366 (fun i => a.AuxNs915 (f i) (U i) ϱ c) → aux_decl_877 x * (c + 1) ≤ K.Q ^ 9 →
    a.AuxNs915 (x.eval f) (fun P E => x.eval fun i => U i P E) (aux_decl_877 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (aux_decl_877 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : auxDef_1434 K dep) (ϱ h_step_25787 : ℝ) (c c' : ℕ), a.AuxNs915 T U ϱ c → a.AuxNs915 T' U h_step_25787 c' → c + c' ≤ K.Q ^ 9 →
    AuxStruct315.aux_decl_247 T T' ≤ 2 * (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60)
def nnrealDef_142 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, (∀ (g : aux_sym_4202) z s t (l : ℤ), nnrealDef_157 s t → aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) K.π →
    a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.AuxNs149 x → a.AuxNs915 (V.val x) (V.aux_sym_3124 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.AuxNs915 (V.val x) (aux_sym_4865 K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def AuxNs4399 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ x : aux_sym_7815 (G.AuxNs470 dep (ι → K.C → ℤ)), x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q →
  A.AuxNs457 (x.eval V.val) ∧ -A.aux_sym_377 (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.auxDef_12039 a.F ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def nnrealEvalDef : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : aux_sym_7815 (G.AuxNs470 dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.aux_sym_68 a.q).aux_sym_10069 p = 0 → distLogNnrealDef_3 K a.q a.Λ a.F ω p → x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q →
  A.AuxNs3026 a.q p (x.eval V.val) ≤ K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).aux_sym_2728 + K.aux_sym_5656 3 * K.J
def auxDef_98 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ t : aux_sym_788 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.aux_sym_5656 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : AuxNs97 K dep τ} (V : a.AuxNs3819)
def evalDef_22 : Prop := ∀ z (x : aux_sym_7815 (G.AuxNs470 dep (ι → K.C → ℤ))), a.aux_sym_7570 z → x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q → a.auxDef_140 z (x.eval V.val) ≤ K.aux_sym_5656 2 * K.J
def auxDef_12562 : Prop := ∀ z (x : G.AuxNs470 dep (ι → K.C → ℤ)), a.aux_sym_7570 z → a.AuxNs149 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ auxDef_12699 K a.q a.aux_sym_9930 x.y) → -(K.aux_sym_5656 2 * K.J) ≤ a.auxDef_140 z (V.val x)
def nnrealDef_84 : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.AuxStruct4) (G : ℕ) (g b : ℝ) (s : aux_sym_788 dep → ℝ≥0), a.aux_sym_7570 z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → aux_sym_4393 (u ^ G) = G * aux_sym_4393 u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if aux_sym_5167.G.aux_sym_788.aux_sym_73 β = l then 1 else 0) →
  A.B.normLogSumDef a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.aux_sym_5656 2 * K.J
def nnrealEvalDef_2 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : aux_sym_7815 (G.AuxNs470 dep (ι → K.C → ℤ))), a.aux_sym_7570 z → a.nnrealDef_178 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.AuxNs366 a.AuxNs149 → x'.AuxNs366 a.AuxNs149 → aux_decl_877 x + aux_decl_877 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.aux_sym_788.aux_sym_73 β), γ⟩ ≤ x'.eval V.val →
  A.B.logDef_89 a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * AuxStruct315.rel (x.eval V.val) (x'.eval V.val) -
    a.auxDef_140 z (x.eval V.val) - a.auxDef_140 0 (x'.eval V.val) + K.aux_sym_5656 2 * K.J
def listEvalDef : Prop := ∀ (𝒲 : List (aux_sym_7815 (G.AuxNs470 dep (ι → K.C → ℤ)))) (M : A.AuxStruct4), (∀ x ∈ 𝒲, x.AuxNs366 a.AuxNs149) → (𝒲.map aux_decl_877).sum ≤ K.Q → M ≠ 0 →
  aux_sym_4393 M ≤ K.Q * K.J → ∀ M' : A.AuxStruct4, M' ≠ 0 → aux_sym_2211 M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : aux_sym_7357 A n P (AuxStruct196 dep × K.C), AuxNs2909 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |AuxStruct315.val (x.eval V.val) -
      AuxStruct315.val (x.eval fun i => aux_sym_4865 K i.y i.s i.t (i.β * K.sig) P E)| ≤ aux_decl_877 x * (6 / (K.Q : ℝ) ^ 4)
end

def AuxNs1772 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, evalDef_22 V
def nnrealDef_197 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, auxDef_12562 V
def AuxNs248 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, nnrealDef_84 V
def Liouville : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, nnrealEvalDef_2 V
def AuxNs353 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, listEvalDef V

def AuxNs4679 : Prop := ∀ {A : AuxStruct6} (T : AuxNs4834) (K : aux_sym_190 A T.n) (s : AuxNs4096.AuxStruct286) (m : ℕ),
  E.AuxNs3967.AuxNs327 T s m → K.Q = 100 * m ^ 3 → AuxNs38 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ aux_sym_2516 : List T.V, aux_sym_2516.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ aux_sym_2516) ∧
      ∀ x ∈ E.AuxNs3967.aux_sym_4681 T s, x.AuxNs366 fun i => i.y.1 ∈ aux_sym_2516
structure ListStruct2 {A : AuxStruct6} {T : AuxNs4834} {K : aux_sym_190 A T.n} (a : AuxNs97 K T.dep T.τ) (aux_sym_2516 : List T.V) (y : T.V → T.ι → A.AuxStruct4)
    (e : T.V → T.ι → ℕ) (m₀ : A.AuxStruct4) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ aux_sym_2211 m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.aux_sym_9930 l
  adm : ∀ v, a.aux_sym_7570 (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, auxDef_12699 K a.q a.aux_sym_9930 (c v)
  val : ∀ v ∈ aux_sym_2516, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.AuxStruct4) ^ (a.aux_sym_9930 l - e v l) * y v l
def AuxNs1229 : Prop := ∀ {A : AuxStruct6} (T : AuxNs4834) {K : aux_sym_190 A T.n} (a : AuxNs97 K T.dep T.τ) (Q' : ℕ) (M : A.AuxStruct4)
  (aux_sym_2516 : List T.V) (y : T.V → T.ι → A.AuxStruct4) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → aux_sym_2516.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → LogStruct6 T Q' K.J a.q M y e → ∃ m₀ c, ListStruct2 a aux_sym_2516 y e m₀ c
def AuxNs3569 : Prop := ∀ {A : AuxStruct6} (T : AuxNs4834) {K : aux_sym_190 A T.n} (a : AuxNs97 K T.dep T.τ) (V : a.AuxNs3819)
  (s : AuxNs4096.AuxStruct286) (m Q' : ℕ) (M m₀ : A.AuxStruct4) (aux_sym_2516 : List T.V) (y : T.V → T.ι → A.AuxStruct4) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.AuxNs2514 → E.AuxNs3967.AuxNs327 T s m → auxDef_2936 T → K.Q = 100 * m ^ 3 → M ≠ 0 → auxDef_11627 K a.q M →
  LogStruct6 T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ aux_sym_2516 ∧ a.nnrealDef_178 r.ω) → ListStruct2 a aux_sym_2516 y e m₀ c → evalDef_22 V → auxDef_12562 V →
  nnrealDef_84 V → nnrealEvalDef_2 V → ∃ L : E.AuxNs3967.AuxNs1724 T s m (fun v l => aux_sym_4393 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : aux_sym_7815 (E.AuxNs3967.aux_sym_6738 T), AuxStruct315.val (x.eval L.val) =
      AuxStruct315.val ((x.map (G.AuxNs470.map fun v : E.AuxNs3967.aux_sym_3628 T => c v.1)).eval V.val)
def AuxNs1627 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (P : A.aux_sym_7730)
  (E : aux_sym_7357 A n P (AuxStruct196 dep × K.C)) (u : ι → AuxNs265 P.1), P ∈ K.S.W → AuxNs2909 (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : AuxStruct196 dep → AuxStruct196 dep × K.C → AuxNs265 P.1, AuxNs564 (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → AuxNs265 P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → auxDef_2123 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = aux_sym_4865 K z s t (b * K.sig) P E
def AuxNs2908 : Prop := ∀ {A : AuxStruct6} (T : AuxNs4834) (K : aux_sym_190 A T.n) (s : AuxNs4096.AuxStruct286) (m Q' : ℕ), K.Std →
  E.AuxNs3967.AuxNs327 T s m → auxDef_2936 T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → zmodPrimeDef_13 A.F T s m Q' K.J

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
