module

public import Proofs.Measure.MeasureTendstoEventually27

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028

open aux_sym_10020
namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
def X : Type := S.AuxNs5212
instance : AuxNs4291 S.X := AuxNs4291.nnrealDef S.AuxNs5212 S.aux_lem_15869 S.mem_of_nnreal_lem_2 S.aux_lem_22662
instance : MulAction aux_sym_7646 S.X where
  smul g x := ⟨S.auxDef_6148 g x.1, S.aux_mem_lem_311 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.aux_eq_lem_12742 x.1)
  mul_smul g h x := Subtype.ext (S.aux_eq_lem_15054 g h x.1)
def D (x : S.X) : ℝ := S.auxDef_2486 x.1
def aux_decl_379 (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.AuxNs1071 a}
def aux_decl_133 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.nnrealDef_37 a x.1, AuxNs1071.aux_sym_939 (S.mem_of_nnreal_lem_6 a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem aux_lem_28598 (x : S.X) : S.aux_sym_96 (S.rep x) x.1 := x.2.1.choose_spec

def aux_sym_22 (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := aux_decl_898 S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → auxDef_6683) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.aux_sym_7357 Z E ∧ S.aux_sym_22 x fun p => S.ζ p (E p) a then
    h.2.choose
  else 0
def aux_sym_9805 (x y z : S.A.M.F) : S.A.M.F := auxDef_205 S.A.mass (aux_sym_5246 ℚ) ![x, y, z] (0, 1)
def aux_sym_8373 (x y z : S.X) : ℝ :=
  aux_sym_10758 R.U fun i => aux_sym_10020.aux_sym_2804 (S.aux_sym_9805 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def aux_sym_1616 (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  aux_sym_10758 R.U fun i => S.A.aux_sym_5421 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure AuxNs3926 : Type 1 where
  B : Type
  [aux_sym_8287 : MetricSpace B]
  [aux_sym_519 : AuxNs355 B]
  [aux_sym_2081 : MulAction aux_sym_7646 B]
  [aux_sym_6562 : IsIsometricSMul aux_sym_7646 B]
  ν : S.X → B
  aux_sym_5047 : S.X → B → ℝ
attribute [instance] AuxNs3926.aux_sym_8287 AuxNs3926.aux_sym_519 AuxNs3926.aux_sym_2081 AuxNs3926.aux_sym_6562
variable {S}
structure AuxNs3926.AuxNs263 (v : S.AuxNs3926) : Prop where
  fld_1903 : ∀ (g : aux_sym_7646) x, v.ν (g • x) = g • v.ν x
  dist_fld_9 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  dist_fld_11 : ∀ x, dist (v.ν x) (v.ν 0) = aux_sym_2804 x
  aux_sym_1938 : ∀ x, AuxNs355.auxDef_7301 (v.aux_sym_5047 x)
  aux_sym_5405 : ∀ x, v.aux_sym_5047 x (v.ν 0) = 0
  aux_sym_1544 : ∀ (t : ℝ≥0) x p, v.aux_sym_5047 (t • x) p = t * v.aux_sym_5047 x p
  fld_1775 : ∀ (g : aux_sym_7646) x p, v.aux_sym_5047 (g • x) (g • p) = v.aux_sym_5047 x p
  aux_sym_2541 : ∀ x y p q, (v.aux_sym_5047 x p - v.aux_sym_5047 y p) - (v.aux_sym_5047 x q - v.aux_sym_5047 y q) ≤ dist x y * dist p q
  aux_sym_10076 : ∀ x z, aux_sym_6129 x z ≤ v.aux_sym_5047 x (v.ν z)
  dist_fld_8 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + aux_sym_2804 x ^ 2 - 2 * v.aux_sym_5047 x p
variable (S)
def aux_decl_429 (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev aux_sym_7939 := ℕ → ∀ ℓ, S.A.X ℓ
def distLogSumDef (u : ℕ → ℕ) (n n' : S.aux_sym_7939) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def AuxNs5439 (u : ℕ → ℕ) (n : S.aux_sym_7939) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).aux_sym_10069 (n i ℓ) = 0) ∧
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.distLogSumDef u n (fun _ _ => AuxNs423.o) i ≤ C
variable {S}
structure TendstoNhdsFilterStruct (u : ℕ → ℕ) (v : S.AuxNs3926) (pt : S.aux_sym_7939 → v.B) : Prop where
  surj : ∀ p, ∃ n, S.AuxNs5439 u n ∧ pt n = p
  aux_sym_9312 : ∀ n n', S.AuxNs5439 u n → S.AuxNs5439 u n' →
    Tendsto (S.distLogSumDef u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  aux_sym_9272 : ∀ (g : aux_sym_7646) n, S.AuxNs5439 u n →
    S.AuxNs5439 u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  fld_893 : ∀ (x : S.X) y, S.aux_sym_96 y x.1 →
    S.AuxNs5439 u (fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i)
  tendsto_fld : ∀ (x : S.X) y n, S.aux_sym_96 y x.1 → S.AuxNs5439 u n → Tendsto (fun i =>
    (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) /
      (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.aux_sym_5047 x (pt n)))
structure TendstoEventuallyNhdsStruct (u : ℕ → ℕ) (v : S.AuxNs3926) : Prop where
  aux_sym_8246 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0),
    S.aux_sym_96 y x.1 → S.aux_sym_96 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ aux_sym_10033.AuxNs2652 (y' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i =>
        S.d.aux_sym_8246 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.aux_sym_5047 x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.aux_sym_96 y x.1 → S.aux_sym_96 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (c * S.lam i) ∧ aux_sym_10033.AuxNs2652 (y' i) (c * S.lam i) ∧
      S.d.logSumDef_11 (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.aux_sym_5047 x n + v.aux_sym_5047 z n - e ≤ v.aux_sym_5047 (x ⊞ z) n
end AuxStruct10

end aux_sym_4249.AuxNs1028
