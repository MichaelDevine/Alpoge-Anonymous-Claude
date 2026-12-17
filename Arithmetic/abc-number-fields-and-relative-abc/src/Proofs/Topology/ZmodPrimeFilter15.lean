import Proofs.Topology.ZmodFilterDist3
import Proofs.Topology.PrimeFilterNnreal3
import Proofs.Measure.MeasureZmodPrimeLe30
import Proofs.Topology.ZmodPrimeFilter16

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118 aux_sym_5829)
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)
open aux_sym_5167.E.AuxNs6906 (auxDef_12567)

def auxDef_154 (n : ℕ) : ℕ := 84 * n + 94 + aux_sym_5687 2000 n

def logDef_108 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A), d.aux_decl_646 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (auxDef_154 n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  aux_sym_2357.AuxNs2910 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n 10 2 (auxDef_154 n)
      (auxDef_154 n * 530) J t

def aux_sym_1709 (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def aux_sym_182 {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def aux_sym_134 (t : ℝ) : ℝ≥0 := 2 + aux_sym_1709 t / 2
def auxDef_6913 (η l : ℝ) : ℝ := lo η l * (aux_sym_231 η l - lo η l)
def aux_decl_890 (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * aux_sym_197 η)
def auxDef_1071 (t η l ν e r : ℝ) : ℝ := auxDef_6913 η l / (ν - 1) + 4 * e + aux_sym_1709 t * e ^ 2 / ν + r *
    (aux_sym_1709 t + 2)
def auxDef_5248 (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure AuxNs1240 (p n : ℕ) (t η l : ℝ) : Prop where
  par : aux_sym_1256.aux_sym_5591 p η l
  width : η = t⁻¹ ^ 2
  aux_sym_7269 : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def distNnrealDef_5 (V : zmodPrimeDef_17 p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop :=
  ∀ σ, aux_sym_2804 (q σ) = ν ∧ (q σ).aux_sym_181 = 0 ∧
  ∀ g, g = aux_sym_5944 p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * auxDef_6913 η l ≤ aux_sym_2804 g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def aux_sym_215 {W : zmodPrimeDef_17 p} {n : ℕ} {l η : ℝ} (T : AuxStruct14 W n l η) (j : ℕ) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n))
    (σ : ℤ) : W.M.F :=
  aux_sym_5829 T j 1 (aux_decl_292 E₁ E₂ σ) E₂
end Prime

def AuxNs5356 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : zmodPrimeDef_17 p} (x y : V.M.F)
    (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ aux_sym_2804 x → aux_sym_2804 y / 2 - e ^ 2 / c ≤ aux_sym_2804 x - dist ((1 / 2 : ℝ≥0) • y) x

def dist_sum_aux : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : zmodPrimeDef_17 p} {n : ℕ} {t η l ν : ℝ}
    {q : ℤ → V.M.F},
  AuxNs1240 p n t η l → 2 ≤ ν → distNnrealDef_5 V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, aux_sym_2804 (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (aux_sym_1709 t + 2) → V.M.F, (∀ v, (a v).aux_sym_181 = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (aux_sym_118 _ v))) - auxDef_6913 η l / (ν - 1)) ≤
          aux_sym_6129 (aux_sym_5944 p (aux_sym_118 _) a σ) (γ σ)

def primeDistSumDef : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : zmodPrimeDef_17 p} {n : ℕ}
    {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (aux_sym_1709 t + 2) → V.M.F) (σ : ℤ), AuxNs1240 p n t η l → 10 ≤ ν → distNnrealDef_5 V t η l ν q →
      e ≤ ν / 5 →
  (∀ v, aux_sym_2804 (y v) = r ∧ dist (y v) (q (aux_sym_118 _ v)) ≤ e - 1 ∧ (a v).aux_sym_181 = 0 ∧
      dist (a v) (aux_sym_182 v • y v) ≤ r₀) →
  ∑ v, aux_sym_2804 (a v) - aux_sym_2804 (aux_sym_5944 p (aux_sym_118 _) a σ) ≤ auxDef_1071 t η l ν e (2 * r₀)

def AuxNs6237 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : zmodPrimeDef_17 p} {k : ℕ}
    (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → aux_sym_2804 (z v) ≤ r) →
      dist (aux_sym_5944 p (aux_sym_118 _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def auxDef_12235 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j : ℕ} {t η l : ℝ}
    (S : AuxNs2966 aux_sym_1473 n l η)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}, AuxNs1240 p n t η l → j < n → AuxNs2909 (aux_sym_352 E₁ E₂) →
  distNnrealDef_5 S.W t η l (aux_decl_890 η l j) (aux_sym_215 S.T j E₁ E₂) ∧
    distNnrealDef_5 aux_sym_1473 t η l (aux_decl_890 η l j) fun σ => S.aux_decl_62 (aux_sym_215 S.T j E₁ E₂ σ)

def AuxNs162 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j : ℕ} {η l : ℝ}
    (S : AuxNs2966 aux_sym_1473 n l η),
  aux_sym_1256.aux_sym_5591 p η l → auxDef_12567 S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (AuxStruct273 fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def zmodPrimeDistDef_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j : ℕ} {η l : ℝ}
    (S : AuxNs2966 aux_sym_1473 n l η)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (σ : ℤ), aux_sym_1256.aux_sym_5591 p η l → auxDef_12567 S → j < n →
      AuxNs2909 (aux_sym_352 E₁ E₂) →
  aux_sym_6129 (aux_sym_215 S.T j E₁ E₂ σ) (aux_sym_215 S.T j E₁ E₂ 0 ⊞₂ aux_sym_215 S.T j E₁ E₂ (-1)) =
           2 * aux_decl_890 η l j ^ 2 - lo η l ^ 2 * aux_sym_197 η ∧
    dist (aux_sym_215 S.T j E₁ E₂ 0 ⊞₂ aux_sym_215 S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • aux_sym_215 S.T j E₁ E₂ σ) ^ 2 =
        2 * lo η l ^ 2 * aux_sym_197 η

def zmodPrimeDistDef_6 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n j : ℕ} {t η l : ℝ}
    (S : AuxNs2966 aux_sym_1473 n l η)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (σ : ℤ), AuxNs1240 p n t η l → auxDef_12567 S → j < n → AuxNs2909 (aux_sym_352 E₁ E₂) →
  dist ((aux_sym_134 t)⁻¹ • aux_sym_5944 p (aux_sym_118 (aux_sym_1709 t + 2)) (fun v => aux_sym_182 v • aux_sym_215 S.T j E₁ E₂ (aux_sym_118 _ v)) σ)
    (aux_sym_215 S.T j E₁ E₂ σ) ≤ 3 * lo η l * (auxDef_5248 t + t⁻¹ ^ 8)

def auxDef_5060 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, AuxNs1240 p n t η l → j < n → 0 ≤ ε → ε ≤
    2 * t⁻¹ ^ 5 →
  10 ≤ aux_decl_890 η l j ∧ lo η l * ε + 6 ≤ aux_decl_890 η l j / 5 ∧
    (aux_decl_890 η l j + lo η l * ε + 14) * auxDef_1071 t η l (aux_decl_890 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * aux_sym_197 η

structure aux_sym_4585 [K : AuxNs34] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : AuxNs34.AuxNs149 s

def auxDef_4877 : Prop := ∀ [AuxNs34] {n : ℕ} {s : Sc} [aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)],
    aux_sym_4585 n s →
  ∀ p : aux_sym_4191 10 s.J, AuxNs1240 p.1 n (aux_decl_268 s) (aux_sym_36 s) s.lam

def AuxNs5684 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : aux_sym_5167.aux_sym_2357.AuxStruct10 d 𝒮 j (aux_sym_1709 (aux_decl_268 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.aux_decl_646 C →
      aux_sym_4585 n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (aux_sym_1709 (aux_decl_268 s) + 2) → A.M.F) (R : ℕ) (r : ℝ),
      (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.AuxNs1526 (z v) ∧ aux_sym_10033.AuxNs2652 (z v) R ∧ |(z v).aux_sym_181| ≤ 2 ∧ aux_sym_2804 (y v) = r ∧
        dist (z v) (aux_sym_182 v • y v) ≤ 2 ∧
      dist (z v).aux_sym_2728 (aux_sym_182 v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ aux_sym_134 (aux_decl_268 s) * (lo (aux_sym_36 s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    AuxNs6603 (ε₁ + ε₂ + s.aux_sym_1530 1) fun p => ∀ v,
      dist (A.auxDef_6224 p.1 (y v)) ((𝒮 p).aux_decl_62 (U.x p v)) ≤ lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 5

def zmodDistLogDef_2 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.AuxNs1526 (z v)) (hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R),
      d.aux_decl_646 C →
  AuxNs34.AuxNs149 s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤
      s.J ^ 4 →
  AuxNs6603 (2 * s.aux_sym_1530 1) fun p : aux_sym_4191 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.auxDef_6224 p.1 ((AuxNs284.aux_sym_2742 z R hf hz).aux_sym_347 (aux_sym_154 (Q, 1))))
      (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (aux_sym_118 k) x Q) ≤ ∑ v,
               dist (A.auxDef_6224 p.1 (z v)) (x v) + 1

def distLogDef_6 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : aux_sym_5167.aux_sym_2357.AuxStruct10 d 𝒮 j (aux_sym_1709 (aux_decl_268 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.aux_decl_646 C → aux_sym_4585 n s →
      j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ aux_sym_5656 s 5 → ε₂ ≤ aux_sym_5656 s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (aux_sym_134 (aux_decl_268 s) * lo (aux_sym_36 s) s.lam *
        (D₁ + D₂ + AuxNs336 s * Real.log Q + s.lam ^ 21)) ∧
    AuxNs6603 (ε₁ + ε₂ + 3 * s.aux_sym_1530 1) fun p => dist (A.auxDef_6224 p.1 h)
      ((𝒮 p).aux_decl_62 (aux_sym_5944 p.1 (aux_sym_118 _) (fun v => aux_sym_182 v • U.x p v) Q)) ≤
          aux_sym_134 (aux_decl_268 s) * (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 14)

def distLogDef_2 : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : aux_sym_5167.aux_sym_2357.AuxStruct10 d 𝒮 j (aux_sym_1709 (aux_decl_268 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.aux_decl_646 C → aux_sym_4585 n s →
  (∀ p, auxDef_12567 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ aux_sym_5656 s 5 → ε₂ ≤ aux_sym_5656 s 5 → D₁ ≤
      s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + AuxNs336 s * Real.log Q + s.lam ^ 21) ∧
    AuxNs6603 (ε₁ + ε₂ + 3 * s.aux_sym_1530 1) fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62
      ((𝒮 p).T.aux_sym_10526 j 1 (aux_decl_292 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * auxDef_5248 (aux_decl_268 s)

def logDef : Prop := ∀ [AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n j : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ),
      d.aux_decl_646 C →
  aux_sym_4585 n s → (∀ p, auxDef_12567 (𝒮 p)) → j < n → 30 * s.AuxNs4597 n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ aux_sym_5656 s 5 →
      ε₂ ≤ aux_sym_5656 s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.AuxNs4597 n 10) ε₁ D₁ →
  aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDef_26 z)) ε₂ D₂ →
  aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * auxDef_5248 (aux_decl_268 s))
    (D₁ + D₂ + AuxNs336 s * Real.log (expDef_26 z) + s.lam ^ 219)

def auxDef_5459 : Prop := ∀ [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s), d.aux_decl_646 C →
      AuxNs6906.AuxNs331 n 6 s →
  (∀ p, auxDef_12567 (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.AuxNs4597 n 10 ≤ z → z ≤ 30 * s.AuxNs4597 n 10 →
  aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * aux_sym_5656 s 6) (s.lam ^ 256)

def logDef_42 : Prop := ∀ [K : AuxNs34] {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n : ℕ} {s : Sc}
    [aux_sym_2357.aux_sym_5701 (n : ℝ)]
  [aux_sym_2357.aux_sym_5701 ((10 : ℕ) : ℝ)] [aux_sym_2357.aux_sym_5701 C] (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n 10 s), d.aux_decl_646 C →
      AuxNs6906.AuxNs331 n 6 s →
  (∀ p, auxDef_12567 (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(aux_decl_268 s) → ∀ j ≤ n, ∀ z : ℝ,
      10 * s.AuxNs4597 n 10 ≤ z →
  z ≤ 2 * s.J → aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * auxDef_5248 (aux_decl_268 s))
    (AuxNs336 s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def AuxNs2159 : Prop := dist_sum_aux → AuxNs5356 → primeDistSumDef
def AuxNs6392 : Prop := AuxNs162 → zmodPrimeDistDef_2
def AuxNs4510 : Prop := dist_sum_aux → AuxNs5356 → AuxNs6237 → auxDef_12235 → zmodPrimeDistDef_2 → zmodPrimeDistDef_6
def AuxNs4355 : Prop := auxDef_4877 → AuxNs5684 → zmodDistLogDef_2 → auxDef_12235 → primeDistSumDef → auxDef_5060 →
    distLogDef_6
def AuxNs3746 : Prop := auxDef_4877 → distLogDef_6 → zmodPrimeDistDef_6 → distLogDef_2
def auxDef_3806 : Prop := distLogDef_2 → logDef
def AuxNs2281 : Prop :=
  AuxNs6906.auxDef_11911 → AuxNs6906.auxDef_3008 → AuxNs6906.auxDef_12816 → AuxNs6906.auxDef_9060 → auxDef_5459
def auxDef_11754 : Prop := auxDef_5459 → logDef → logDef_42

theorem aux_lem_25162 (num : AuxNs6906.auxDef_11911) (zero : AuxNs6906.auxDef_3008) (succ : AuxNs6906.auxDef_12816)
    (small : AuxNs6906.auxDef_9060) (aux_sym_8482 : AuxNs5356) (test : dist_sum_aux) (two : AuxNs6237)
    (lines : auxDef_12235)
    (cons : AuxNs162) (h_step_50621 : auxDef_5060) (aux_sym_7415 : auxDef_4877) (aux_sym_4169 : AuxNs5684)
    (red : zmodDistLogDef_2)
    (aux_sym_3781 : AuxNs2159) (aux_sym_1903 : AuxNs6392) (aux_sym_3494 : AuxNs4510) (aux_sym_5632 : AuxNs4355)
    (fibre : AuxNs3746)
    (aux_sym_3228 : auxDef_3806) (least : AuxNs2281) (sizes : auxDef_11754) : logDef_42 :=
  sizes (least num zero succ small) (aux_sym_3228
      (fibre aux_sym_7415 (aux_sym_5632 aux_sym_7415 aux_sym_4169 red lines (aux_sym_3781 test aux_sym_8482) h_step_50621)
    (aux_sym_3494 test aux_sym_8482 two lines (aux_sym_1903 cons))))

end aux_sym_5167.E.AuxNs6720
