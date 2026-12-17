module
public import Proofs.Measure.MeasureFilterNnreal4
public import Proofs.Measure.MeasureFilterContinuousDefs3
public import Proofs.Measure.MeasureFilterExp11

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)

abbrev AuxNs4330 : Type := ℕ → S.A.M.Sub Unit

theorem aux_lem_18631 :
    ∃ (N : Type) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 R.U (fun _ => S.A.M.Sub Unit) N) := by
  obtain ⟨N, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 R.U (fun _ => S.A.M) _ fun _ => le_rfl
  exact ⟨_, inferInstance, ⟨U.auxDef_7650 Unit⟩⟩

def aux_sym_2816 : Type := S.aux_lem_18631.choose

instance : aux_sym_7861 S.aux_sym_2816 := S.aux_lem_18631.choose_spec.choose

def aux_sym_7520 : aux_sym_7861.AuxNs398 R.U (fun _ => S.A.M.Sub Unit) S.aux_sym_2816 :=
  S.aux_lem_18631.choose_spec.choose_spec.some

abbrev aux_sym_205 : LatticeHom S.AuxNs4330 S.aux_sym_2816 := S.aux_sym_7520.cls

theorem aux_sym_7061 (T T' : S.AuxNs4330) : S.aux_sym_205 (T ⊔ T') = S.aux_sym_205 T ⊔ S.aux_sym_205 T' :=
  map_sup _ _ _

theorem aux_sym_4040 (T T' : S.AuxNs4330) : S.aux_sym_205 (T ⊓ T') = S.aux_sym_205 T ⊓ S.aux_sym_205 T' :=
  map_inf _ _ _

def aux_sym_249 (T : S.aux_sym_2816) : S.AuxNs4330 := (S.aux_sym_7520.surj T).choose

theorem aux_eq_lem_12112 (T : S.aux_sym_2816) : S.aux_sym_205 (S.aux_sym_249 T) = T :=
  (S.aux_sym_7520.surj T).choose_spec

def aux_decl_920 (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def aux_sym_240 (x : S.X) : aux_sym_6440 S.aux_sym_2816 := S.aux_sym_7520.aux_decl_25 (S.aux_decl_920 (S.rep x))

structure aux_sym_2464 (T : S.AuxNs4330) : Prop where
  word : ∀ i, S.A.AuxNs457 (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def aux_sym_10370 (T : S.AuxNs4330) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • aux_sym_6440.aux_sym_294 (T i)).aux_sym_366 (-(⌊(S.lam i : ℝ) * aux_sym_3844.aux_sym_6360 (T i)⌋ : ℤ))

open Classical in
def aux_decl_224 (T : S.AuxNs4330) : S.X := if h : ∃ x : S.X, S.aux_sym_96 (S.aux_sym_10370 T) x.1 then h.choose else 0

def aux_sym_92 (T : S.AuxNs4330) : ℝ := aux_sym_10758 R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : AuxNs6363) : aux_sym_360 := .inf (u₀ R)

def aux_sym_5482 (x z : S.X) : ℝ := S.aux_decl_135.aux_sym_5047 (P₀ R) x (S.aux_decl_135.ν (P₀ R) z)

def AuxNs5395 (z : S.X) (T : S.AuxNs4330) : ℝ := S.aux_sym_92 T + S.aux_sym_5482 (S.aux_decl_224 T) z

def AuxNs458 (z : S.X) (T : S.AuxNs4330) : Prop := S.aux_sym_2464 T ∧ S.AuxNs5395 z T = 0

def aux_decl_345 (T T' : S.AuxNs4330) : ℝ :=
  aux_sym_10758 R.U fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.auxDef_9267 ℓ (T i) (T' i)) / (S.lam i * R.J i)

def logSumDef_29 (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.aux_sym_2528 ℓ U)
      ((S.A.pl ℓ).T.aux_sym_3054 (φ * m.factorization ℓ) (S.A.aux_sym_2528 ℓ U'))).toReal

def aux_sym_272 (u : ℕ → ℕ) (g : ℝ) (T T' : S.AuxNs4330) : ℝ :=
  aux_sym_10758 R.U fun i => S.logSumDef_29 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev AuxNs2056 : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure AuxNs3353 (T : S.AuxNs4330) (V : S.AuxNs2056) : Prop where
  tm : S.aux_sym_2464 T
  aux_sym_3679 : Tendsto (fun p : ℕ × Nat.Primes => AuxStruct315.aux_decl_247 (S.A.red p.2 (T p.1)) (V p))
    R.filterComapDef (𝓝 0)

end AuxStruct10

def auxDef_7304 {L : Type*} [aux_sym_7861 L] (y y' : aux_sym_6440 L) : Prop :=
  ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end aux_sym_4249.AuxNs1028
