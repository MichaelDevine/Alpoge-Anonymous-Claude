import Proofs.Metric.DistExpLogDefs
import Proofs.ZMod.ZmodPrimeList

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

def auxDef_5941 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : AuxNs1460 d n) {dep : ι → ℕ}
  (F : AuxStruct196 dep → auxDef_263) (z : ι → ℤ) (g : aux_sym_4202) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → aux_sym_10349 (auxDef_1178 g F) (G.aux_sym_53 dep z F) p' →
  AuxNs96.auxDef_12039 S F y e (p + p') m → AuxNs96.auxDef_12039 S F (g⁻¹ • y) e p m
def AuxNs1627 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (aux_sym_9930 : ι → ℕ) (z : ι → ℤ)
  (E : AuxStruct196 dep → aux_sym_1797 → ZMod N), IsUnit (q : ZMod N) →
  (AuxNs2909 (fun ω α => E α ω) → AuxNs2909 fun ω α => aux_decl_774 q aux_sym_9930 z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ aux_sym_9930 l * y l = z l) → G.aux_sym_53 dep y (aux_decl_774 q aux_sym_9930 0 E) = aux_decl_774 q aux_sym_9930 z E
def nnrealEvalDef_3 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), (∀ z s t b, a.auxDef_594 (a.aux_sym_4865 z s t b)) ∧
  ∀ {α : Type} (U : α → auxDef_1434 A n (AuxStruct196 dep)) (x : aux_sym_7815 α), (∀ i, a.auxDef_594 (U i)) → a.auxDef_594 fun P E => x.eval fun i => U i P E
def nnrealDef_113 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.aux_sym_8586 a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  N * (K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) - 3 * K.aux_sym_5656 9 * K.lam * K.J) ≤ d.D y
def nnrealDef_137 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (w : AuxStruct196 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.aux_sym_8586 a.F w x (K.aux_sym_5656 60) 100 1 →
  aux_sym_2804 x.aux_sym_2728 ≤ K.Q * K.lam → logDef_120 d a.q a.Λ x ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.aux_sym_5656 4 ∧ -(K.aux_sym_5656 4 * K.J) ≤ AuxNs3026 d a.q a.Λ (x.step l)
def nnrealDef_44 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.Std → AuxNs38 K dep τ → Nonempty a.AuxNs3819

def nnrealDef_225 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  nnrealDef_157 s t → K.aux_sym_8586 (G.aux_sym_53 dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.AuxNs915 (y.step l) (a.aux_sym_4865 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def nnrealDef_203 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : auxDef_1434 A n (AuxStruct196 dep)) (ϱ h_step_25787 : ℝ) (c c' : ℕ), a.AuxNs915 T U ϱ c →
  (ϱ ≤ h_step_25787 → c ≤ c' → a.AuxNs915 T U h_step_25787 c') ∧ (a.AuxNs915 T' U' h_step_25787 c' → c + c' ≤ K.Q ^ 9 →
    a.AuxNs915 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.AuxNs915 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def AuxNs6771 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → auxDef_1434 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) (x : aux_sym_7815 α),
    x.AuxNs366 (fun i => a.AuxNs915 (f i) (U i) ϱ c) → aux_decl_877 x * (c + 1) ≤ K.Q ^ 9 →
    a.AuxNs915 (x.eval f) (fun P E => x.eval fun i => U i P E) (aux_decl_877 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (aux_decl_877 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : auxDef_1434 A n (AuxStruct196 dep)) (ϱ h_step_25787 : ℝ) (c c' : ℕ), a.AuxNs915 T U ϱ c → a.AuxNs915 T' U h_step_25787 c' → c + c' ≤ K.Q ^ 9 →
    AuxStruct315.aux_decl_247 T T' ≤ 2 * (ϱ + h_step_25787 + 1 / (K.Q : ℝ) ^ 60)
def nnrealDef_142 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, (∀ (g : aux_sym_4202) z s t (l : ℤ), nnrealDef_157 s t → aux_sym_10349 (auxDef_1178 g a.F) (G.aux_sym_53 dep z a.F) K.π →
    a.AuxNs915 (aux_decl_657 A g ((V.x s t).step l)) (a.aux_sym_4865 z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.AuxNs915 (aux_decl_657 A g ((V.x s t).step l)) (a.aux_sym_4865 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.AuxNs149 x → a.AuxNs915 (V.val x) (V.aux_sym_3124 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.AuxNs915 (V.val x) (a.aux_sym_4865 x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def AuxNs4399 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ)), x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q →
  A.AuxNs457 (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    AuxNs96.auxDef_12039 K.S a.F ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def nnrealEvalDef : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).aux_sym_10069 p = 0 → distLogNnrealDef_3 K a.q a.Λ a.F ω p → x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q →
  AuxNs3026 d a.q p (x.eval V.val) ≤ K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).aux_sym_2728 + K.aux_sym_5656 3 * K.J
def auxDef_98 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, ∀ t : aux_sym_788 dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.aux_sym_5656 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : AuxNs97 K dep τ} (V : a.AuxNs3819)
def evalDef_22 : Prop := ∀ z (x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))), a.aux_sym_7570 z → x.AuxNs366 a.AuxNs149 → aux_decl_877 x ≤ K.Q → a.auxDef_140 z (x.eval V.val) ≤ K.aux_sym_5656 2 * K.J
def auxDef_12562 : Prop := ∀ z (x : G.AuxNs470 dep (ι → ℤ)), a.aux_sym_7570 z → a.AuxNs149 x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ auxDef_12699 K a.q a.aux_sym_9930 x.y) → -(K.aux_sym_5656 2 * K.J) ≤ a.auxDef_140 z (V.val x)
def nnrealDef_84 : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : aux_sym_788 dep → ℝ≥0), a.aux_sym_7570 z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.aux_sym_788.aux_sym_73 β = l then 1 else 0) →
  AuxNs1675.logSumDef_29 A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.aux_sym_5656 2 * K.J
def nnrealEvalDef_2 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))), a.aux_sym_7570 z → a.nnrealDef_178 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.AuxNs366 a.AuxNs149 → x'.AuxNs366 a.AuxNs149 → aux_decl_877 x + aux_decl_877 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.aux_sym_788.aux_sym_73 β), γ⟩ ≤ x'.eval V.val →
  logDef_89 A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * AuxStruct315.rel (x.eval V.val) (x'.eval V.val) -
    a.auxDef_140 z (x.eval V.val) - a.auxDef_140 0 (x'.eval V.val) + K.aux_sym_5656 2 * K.J
def listEvalDef : Prop := ∀ (𝒲 : List (aux_sym_7815 (G.AuxNs470 dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.AuxNs366 a.AuxNs149) → (𝒲.map aux_decl_877).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |AuxStruct315.val (x.eval V.val) -
      AuxStruct315.val (x.eval fun i => a.aux_sym_4865 i.y i.s i.t (i.β * K.sig) P E)| ≤ aux_decl_877 x * (6 / (K.Q : ℝ) ^ 4)
end

def AuxNs1772 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, evalDef_22 V
def nnrealDef_197 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, auxDef_12562 V
def AuxNs248 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.Std → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, nnrealDef_84 V
def Liouville : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, nnrealEvalDef_2 V
def AuxNs353 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : AuxNs97 K dep τ), K.AuxNs2514 → AuxNs38 K dep τ → ∀ V : a.AuxNs3819, listEvalDef V

def aux_sym_1845 {ι V : Type} (q : ℕ) (aux_sym_9930 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (aux_sym_9930 l - e v l)
def AuxNs4679 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} (T : AuxNs4834) (K : aux_sym_190 d T.n) (s : AuxNs4096.AuxStruct286) (m : ℕ),
  AuxNs3967.AuxNs327 T s m → K.Q = 100 * m ^ 3 → AuxNs38 K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def AuxNs1229 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} (T : AuxNs4834) {K : aux_sym_190 d T.n} (a : AuxNs97 K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.AuxNs2514 → K.Q ^ 12 ≤ Q' → LogStruct3 T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.aux_sym_9930 l) ∧ (∀ v, a.aux_sym_7570 (aux_sym_1845 a.q a.aux_sym_9930 y e v)) ∧ aux_sym_1845 a.q a.aux_sym_9930 y e T.o = 0 ∧
    ∀ v ∈ T.small, auxDef_12699 K a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e v)
def AuxNs3569 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} (T : AuxNs4834) {K : aux_sym_190 d T.n} (a : AuxNs97 K T.dep T.τ) (V : a.AuxNs3819)
  (s : AuxNs4096.AuxStruct286) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.AuxNs2514 → AuxNs3967.AuxNs327 T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → LogStruct3 T Q' K.J a.q y e → (∀ r ∈ T.rules, a.nnrealDef_178 r.ω) → evalDef_22 V → auxDef_12562 V → nnrealDef_84 V → nnrealEvalDef_2 V →
  ∃ L : AuxNs3967.AuxNs1724 T s m (fun v l => aux_sym_17 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T), AuxStruct315.val (x.eval L.val) =
      AuxStruct315.val ((x.map (G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T => aux_sym_1845 a.q a.aux_sym_9930 y e v.1)).eval V.val)
def AuxNs2908 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} (T : AuxNs4834) (K : aux_sym_190 d T.n) (s : AuxNs4096.AuxStruct286) (m Q' : ℕ), K.Std →
  AuxNs3967.AuxNs327 T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → AuxNs3967.zmodPrimeDef_9 T s m Q' K.J

end aux_sym_5167.E.AuxStruct286
