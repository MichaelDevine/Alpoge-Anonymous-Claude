import Proofs.NumberField.NumberFieldNnrealCard3
import Proofs.NumberField.NumberFieldMatrixDet55
import Proofs.NumberField.NumberFieldMatrixDist
import Proofs.Topology.ZmodPrimeFilter15

namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
def auxDef_5922 (n : ℕ) : ℕ := 12000 * n * (E.AuxNs6720.auxDef_154 n * 530) ^ 2
def auxDef_10138 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ auxDef_5922 n
end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField Module
open aux_sym_5167.E (AuxNs1460 aux_sym_25 aux_sym_6058 aux_sym_5687)

def numberFieldFinrankLogDef_71 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (numberFieldFinrankLogDef_102 F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev numberFieldDef (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  NumberFieldExpStruct F n (U ^ 13) (numberFieldLogDef_23 F n (U ^ 13)) (numberFieldDef_55 F n)
structure aux_decl_199 (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  fld_374 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * aux_decl_193 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : aux_decl_193 F ≤ U ∧ aux_sym_5225 F ≤ t
  size : 4 * numberFieldLogDef_23 F n (U ^ 13) ≤ V * J ∧ 0 ≤ logDef_110 F ∧ numberFieldFinrankLogDef_102 F ≤ aux_sym_9469 F ∧
    (Q : ℝ) ^ 100 * (logDef_110 F + aux_sym_9469 F + numberFieldDef_55 F n) ≤ J
  level : 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.AuxNs6720.auxDef_154 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def finsetIUnionDef_4 (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        aux_sym_1884.aux_sym_10276 (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : AuxStruct6} {n : ℕ}
def expDef_7 (S : AuxNs218 A n) (V U : ℕ) (J t : ℝ) : aux_sym_1884 A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def auxDef_14240 (S : AuxNs218 A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : aux_decl_392 A.F) : aux_sym_190 A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  fld_1778 := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  aux_sym_10236 := t ^ 2
  aux_sym_1296 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expDef_7 S V U J t).ρ
  ρ₁ := (expDef_7 S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure AuxStruct28 (S₀ : AuxNs1460 A.d₀ n) (S : AuxNs218 A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : numberFieldDef A.F n U) (Ω : aux_decl_392 A.F) :
    Prop where
  par : aux_decl_199 A.F n Q V U p j₀ J t
  num : aux_sym_25 S₀ b J t
  aux_sym_7269 : aux_sym_6058 n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = finsetIUnionDef_4 p G.r (V * J) G.ℓ t
  aux_sym_8652 : ZmodDistLogStruct3 A 2000

def numberFieldDef_63 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  numberFieldFinrankLogDef_71 (auxDef_5922 n) (auxDef_10138 n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ auxDef_10138 n m ∧ ∃ V U p j₀ t, aux_decl_199 F n (100 * m ^ 3) V U p j₀ J t
def cardDef_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : numberFieldDef F n U),
  aux_decl_199 F n Q V U p j₀ J t → (∀ z ∈ finsetIUnionDef_4 p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def expDef_54 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.aux_sym_9945 ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.aux_sym_5341 ∧ S.aux_sym_5341 ≤
        24 * J ^ 5 ∧ S.aux_sym_79 ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.aux_sym_4644 ∧ (S.aux_sym_4644 : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def auxDef_645 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
      (expDef_7 S V U J t).AuxNs220
def auxDef_8402 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ finsetIUnionDef_4 p G.r (V * J) G.ℓ t, (expDef_7 S V U J t).Base z
def auxDef_3444 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
  AuxNs1035 (expDef_7 S V U J t) G (6 * n * (p + 1) ^ n)
def AuxNs3043 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
      (auxDef_14240 S Q V U j₀ J t Ω).AuxNs2514
def auxDef_2254 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {S₀ : AuxNs1460 A.d₀ n} {S : AuxNs218 A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : numberFieldDef A.F n U} {Ω : aux_decl_392 A.F}, AuxStruct28 S₀ S b C Q V U p j₀ J t G Ω →
  (auxDef_14240 S Q V U j₀ J t Ω).auxDef_13466 ∧ (auxDef_14240 S Q V U j₀ J t Ω).expDef_45
def AuxNs1676 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : AuxNs4834) (s : AuxNs4096.AuxStruct286)
    (m : ℕ) (J : ℝ),
  E.AuxNs3967.AuxNs327 T s m → auxDef_2936 T → numberFieldFinrankLogDef_71 (auxDef_5922 T.n) (auxDef_10138 T.n m) F ≤ J →
    zmodPrimeDef_13 F T s m (auxDef_10138 T.n m) J

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
