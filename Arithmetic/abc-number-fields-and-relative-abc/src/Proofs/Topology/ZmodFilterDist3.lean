import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasureZmodPrimeLe30

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

def AuxNs3522 : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : aux_sym_3844.{0} K} {k m' R : ℕ}
    (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, aux_sym_10033.AuxNs2652 (z s) R) → (∀ s, aux_sym_2804 (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : aux_sym_10033.AuxStruct29 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = aux_sym_9362 K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - aux_sym_2804 ((k : ℝ≥0)⁻¹ • E.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : AuxNs34] {A : aux_sym_279} (d : AuxNs273 A) (n a : ℕ)
def aux_sym_2818 (s : Sc) : ℝ≥0 := (8 * n * aux_decl_268 s ^ (2 * a)).toNNReal
def aux_sym_3741 (s : Sc) : ℝ := aux_sym_36 s + 2 / aux_sym_2818 n a s
def aux_sym_5421 (s : Sc) : ℝ := aux_decl_268 s ^ (2 * a + 2)
def aux_decl_401 (s : Sc) : ℝ := aux_sym_5656 s ((4 * a + 4) * (n + 1) + 1)
def aux_sym_358 (s : Sc) : ℝ := aux_decl_401 n a s * s.lam / aux_decl_268 s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.aux_decl_53 n 10 (3 * n + 51 - i)
structure AuxNs331 (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : AuxNs34.AuxNs149 s
variable {n}
structure AuxStruct127 {s : Sc} (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s) where
  D : ∀ p, AuxNs413 (𝒮 p).W
  low : ∀ p, AuxNs896 (D p) (aux_sym_36 s) s.aux_sym_9989
  high : ∀ p, AuxNs896 (D p) (aux_sym_3741 n a s) s.aux_sym_9989
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮)
structure AuxNs343 (c : AuxNs423 n (size n s)) (I : Finset aux_sym_247) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, aux_sym_34 (aux_sym_9859 I) (uo p)
  good : AuxNs6603 ς fun p => dist (A.auxDef_6224 p.1 u) ((𝒮 p).aux_decl_62 (uo p)) ≤ e ∧ AuxNs4698 (T.low p) c I δ (uo p)
def auxDef_161 (k j : ℕ) : Prop := ∃ y : ∀ p, aux_sym_6687 (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (AuxNs6603 (9 * aux_sym_5421 a s ^ k * aux_decl_401 n a s) fun p =>
    distDef_23 (aux_sym_5421 a s ^ k * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) (fun E => s.aux_sym_9989 • (T.low p).G j E) (y p) ∧
    distDef_23 (aux_sym_5421 a s ^ k * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) (y p)
            (fun E => s.aux_sym_9989 • aux_decl_293 (T.high p) (j - k) j E) ∧
    ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (y p E)) ≤ 2 * (aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam)) ∧
  ∀ V, AuxNs2627 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * aux_sym_5421 a s ^ k * s.lam * aux_decl_268 s ^ 2) (3 * aux_sym_5421 a s ^ k * s.lam ^ 255) ∧
      aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (9 * aux_sym_5421 a s ^ k * aux_decl_401 n a s) (aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam) u
          (fun p => (y p).up n) V
end Defs

def auxDef_11911 : Prop := ∀ [AuxNs34] {n a : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)],
    AuxNs331 n a s →
  ∀ p : aux_sym_4191 10 s.J, AuxNs4519 p.1 n s.aux_sym_9989 (nnrealDef_214 (aux_sym_3741 n a s) s.aux_sym_9989) (aux_sym_11024 (aux_sym_3741 n a s) s.aux_sym_9989) (aux_decl_268 s) s.J ∧
    aux_sym_1256.aux_sym_5591 p.1 (aux_sym_36 s) s.aux_sym_9989 ∧ aux_sym_1256.aux_sym_5591 p.1 (aux_sym_3741 n a s) s.aux_sym_9989 ∧ ((p.1 : ℕ) : ℝ) ^ n ≤
        s.aux_decl_53 n 10 1

def logDef_124 : Prop := ∀ [AuxNs34] {n a : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)],
    AuxNs331 n a s →
  1 ≤ aux_sym_2818 n a s ∧ 202 * (aux_sym_2818 n a s : ℝ) ≤ aux_sym_5421 a s ∧ aux_decl_268 s ^ 6 ≤ aux_decl_401 n a s ^ 3 * s.lam ∧
    aux_sym_5421 a s ^ (n + 1) * √(aux_decl_268 s * aux_decl_401 n a s) = 1 ∧ n * (aux_sym_197 (aux_sym_3741 n a s) - aux_sym_197 (aux_sym_36 s)) ≤
        aux_sym_5656 s a ^ 2 / 4 ∧
    n * aux_sym_197 (aux_sym_3741 n a s) ≤ 1 ∧ (∀ k, 2 * (s.aux_decl_53 n 10 k : ℝ) * s.J ^ 45 ≤ s.aux_decl_53 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ aux_decl_268 s ^ 2

def AuxNs2344 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮) {c : AuxNs423 n (size n s)} {I : Finset aux_sym_247}
  {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.aux_decl_646 C → AuxNs331 n a s →
      AuxNs343 d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * aux_decl_268 s ^ 2 → B ≤ s.J → aux_sym_2804 u ≤ 3 / 2 * s.lam * aux_decl_268 s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_step_6396 : ∀ p, (𝒮 p).W.M.F),
    AuxNs343 d T c (insert (c.name n) I) u' h_step_6396 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.aux_sym_1530 3) (e + 5)
        (δ + 2) ∧
    aux_sym_2804 u' ^ 2 ≤ aux_sym_2804 u ^ 2 - Ψ + 23 * s.lam * aux_decl_268 s ^ 2 ∧
    AuxNs6603 (ς + 2 * s.aux_sym_1530 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def distFinsetDef_2 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮), d.aux_decl_646 C → AuxNs331 n a s →
  ∃ (c : AuxNs423 n (size n s)) (I : Finset aux_sym_247) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    AuxNs343 d T c I u uo (2 * s.lam * aux_decl_268 s ^ 2) (s.lam ^ 5) (aux_decl_401 n a s) (aux_sym_358 n a s) (aux_sym_358 n a s) ∧
        c.name n ∉ I ∧
    AuxNs6603 (aux_decl_401 n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * aux_sym_358 n a s

def AuxNs6589 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, aux_sym_6687 (𝒮 p).W j}, d.aux_decl_646 C →
      AuxNs331 n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, AuxNs86 Z x (b p) j (2 * s.aux_decl_53 n 10 k) s.J) → (∀ p, nnrealDef_100 Z x (b p) s.aux_sym_9989 (Y p)) →
  (AuxNs6603 ς fun p => dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (b p)) ≤ e ∧
      AuxStruct325 Z x (b p) j (2 * s.aux_decl_53 n 10 k) s.J δ) →
  (AuxNs6603 (ς + 3 * s.aux_sym_1530 1) fun p => ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, AuxNs2627 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * aux_decl_268 s ^ 2 + 2) (B + s.lam ^ 138) ∧
      aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + 2 * s.aux_sym_1530 1) (e + δ + 4) u (fun p => (Y p).up n) V

def AuxNs6729 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} {k j : ℕ} (B : Box (s.aux_decl_53 n 10 k) (s.aux_decl_53 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, aux_sym_6687 (𝒮 p).W (j + 1)} {y' : ∀ p, aux_sym_6687 (𝒮 p).W j},
      d.aux_decl_646 C →
  AuxNs331 n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D →
      IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) →
      (∀ p, nnrealDef_24 θ (y p) (y' p) (y₄ p)) →
  aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e v (fun p => (y p).up n) (aux_sym_1850 B.X) →
      aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e v' (fun p => (y' p).up n) (aux_sym_1850 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * aux_decl_268 s ^ 2)
      (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, aux_sym_34 B.aux_sym_9640 (b p)) ∧ AuxNs6603 (2 * ς + s.aux_sym_1530 1) fun p =>
        dist (A.auxDef_6224 p.1 u) ((𝒮 p).aux_decl_62 (b p)) ≤ 7 * e ∧
      (∀ E E₂, AuxNs2909 (aux_sym_352 E E₂) → aux_sym_2804 (aux_sym_10645 (zmodNnrealDef_17 θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.aux_sym_9640) ω) ≤
          s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def auxDef_3008 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮), d.aux_decl_646 C → AuxNs331 n a s →
  ∀ j ≤ n, auxDef_161 d T 0 j

def auxDef_12816 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮), d.aux_decl_646 C → AuxNs331 n a s →
  ∀ k j, k ≤ j → j < n → auxDef_161 d T k (j + 1) → auxDef_161 d T k j → auxDef_161 d T (k + 1) (j + 1)

def auxDef_9060 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} (T : AuxStruct127 a 𝒮), d.aux_decl_646 C → AuxNs331 n a s →
  ∀ j ≤ n, auxDef_161 d T j j → ∀ V : aux_sym_1797 → ℤ, AuxNs2627 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 (ex n j)) →
  ∃ y, IsRat d y (aux_decl_268 s + 1) (s.lam ^ 256) ∧
      aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (aux_sym_5656 s a) (aux_sym_5656 s a) y (fun p => (𝒮 p).T.G j) V

end aux_sym_5167.E.AuxNs6906
