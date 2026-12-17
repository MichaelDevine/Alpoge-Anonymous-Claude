import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.Z

open aux_sym_8266.aux_sym_6392

noncomputable section

def weierstrassComplexDef_14 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def weierstrassComplexDef_25 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def weierstrassComplexDef_11 : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section h_step_30373

variable {l : ℂ} (Λ : AuxNs420 l)

def aux_decl_554 : Ideal aux_sym_7951 :=
  Ideal.span (Set.range fun i : Fin 4 => aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i))

def aux_sym_7276 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal aux_sym_7951 :=
  aux_decl_554 Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.aux_sym_7216 κ (mvpolyAlgHomComplexDef_14 F)}

def complexDef_528 (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.aux_sym_7739 i).lattice

def aux_sym_4529 (p : Ideal aux_sym_7951) : Set (Fin 4 → ℂ) :=
  {z | complexDef_528 Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.aux_sym_18 z) b = 0}

theorem aux_lem_16951 (v w : Fin 4 → ℂ) : Λ.aux_sym_3308 (v + w) = Λ.aux_sym_3308 v + Λ.aux_sym_3308 w := by
  simp [AuxNs420.aux_sym_3308, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_14524 (c : ℂ) (v : Fin 4 → ℂ) : Λ.aux_sym_3308 (c • v) = c • Λ.aux_sym_3308 v := by
  simp [AuxNs420.aux_sym_3308, Finset.smul_sum, smul_smul]

theorem aux_lem_4912 : Λ.aux_sym_3308 0 = 0 := by
  simp [AuxNs420.aux_sym_3308]

def Stab (p : Ideal aux_sym_7951) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.aux_sym_3308 v b ∈ p}
  add_mem' := by
    intro v w aux_sym_6589 hw b hb
    show Λ.aux_sym_3308 (v + w) b ∈ p
    rw [aux_lem_16951, Derivation.add_apply]
    exact p.add_mem (aux_sym_6589 b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [aux_lem_4912]
    simp
  smul_mem' := by
    intro c v aux_sym_6589 b hb
    show Λ.aux_sym_3308 (c • v) b ∈ p
    rw [aux_eq_lem_14524, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (aux_sym_6589 b hb)

end h_step_30373

def auxDef_222 (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v aux_sym_6589 i hi
    simp [aux_sym_6589 i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (auxDef_222 J).subtype ∘ₗ Submodule.projectionOnto (auxDef_222 J) V h

section h_step_20405

variable {l : ℂ} (Λ : AuxNs420 l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V) : ℕ :=
  Module.finrank ℂ (Λ.auxDef_13256.map (proj h))

def complexFinsetDef_12 (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.aux_sym_2064 ⊓ (auxDef_222 J).toAddSubgroup

end h_step_20405

def derivationComplexListDef {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def derivationRingHomComplexDef {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (derivationComplexListDef δ μ b)

def aux_sym_6263 (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section h_step_10317

variable {l : ℂ} (Λ : AuxNs420 l)

def mvpolyComplexAevalDef_6 {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : aux_sym_7951 → MvPowerSeries (Fin n) ℂ :=
  derivationRingHomComplexDef (fun j => Λ.aux_sym_3308 (u j)) (MvPolynomial.aeval (Λ.aux_sym_18 w)).toRingHom

def AuxStruct27 (p : Ideal aux_sym_7951) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ auxDef_222 J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.aux_sym_7739 i).lattice) ∧
    ∀ c : ℂ, aux_sym_1878 i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.aux_sym_7739 i).lattice ∧ Λ.aux_decl_281 i (p1 i) ≠ c ∧ Λ.aux_decl_281 i (2 * p1 i) ≠ c

def aux_sym_7570 (p : Ideal aux_sym_7951) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ aux_sym_4529 Λ p ∧ complexDef_528 Λ (z - p1) ∧
    ∀ γ ∈ Γ, complexDef_528 Λ (z + γ) ∧ ∀ i ∈ J, Λ.aux_decl_281 i (p1 i + γ i) ≠ Λ.aux_decl_281 i (z i - p1 i)

def mvpolyIdealComplexDef (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal aux_sym_7951) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : aux_sym_7951), aux_sym_7570 Λ p J Γ p1 z ∧ b ∈ aux_sym_7276 Λ F n ∧
    f = mvpolyComplexAevalDef_6 Λ u (z + γ) b}

end h_step_10317

abbrev mvpolyComplexDef_19 : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def aux_sym_3776 (i : Fin 4) : mvpolyComplexDef_19 := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def aux_sym_2423 (i : Fin 4) : mvpolyComplexDef_19 := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def aux_sym_4521 (i : Fin 4) : mvpolyComplexDef_19 := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def aux_sym_10625 (i : Fin 4) : mvpolyComplexDef_19 := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def aux_sym_10930 (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def aux_sym_8269 (l : ℂ) (i : Fin 4) : mvpolyComplexDef_19 :=
  (aux_sym_2423 i - aux_sym_10625 i) ^ 2 - (MvPolynomial.C (aux_decl_67 l) + aux_sym_3776 i + aux_sym_4521 i) * (aux_sym_3776 i - aux_sym_4521 i) ^ 2

def spec (a : Fin 8 → ℂ) : mvpolyComplexDef_19 →ₐ[ℂ] aux_sym_7951 :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section h_step_4442

variable {l : ℂ} (Λ : AuxNs420 l)

def derivationMvpolyPolyDef (i : Fin 4) : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19 :=
  (2 * aux_sym_10625 i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (aux_sym_4521 i) (Polynomial.derivative (Λ.aux_sym_3081 i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def derivationComplexSumDef (v : Fin 4 → ℂ) : Derivation ℂ mvpolyComplexDef_19 mvpolyComplexDef_19 := ∑ i, v i • derivationMvpolyPolyDef Λ i

def auxDef_1800 (κ : Fin 2 → ℕ) : mvpolyComplexDef_19 → mvpolyComplexDef_19 :=
  (⇑(derivationComplexSumDef Λ Λ.aux_sym_3055))^[κ 0] ∘ (⇑(derivationComplexSumDef Λ Λ.aux_sym_2416))^[κ 1]

def aux_sym_25 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : mvpolyComplexDef_19 :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (aux_sym_3776 i - aux_sym_4521 i) ^ (2 * D - 2 * m i) * aux_sym_8269 l i ^ m i
      else aux_sym_4521 i ^ m i

def mvpolyIdealComplexDef_12 (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal aux_sym_7951) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set aux_sym_7951 :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ aux_sym_7570 Λ p J Γ p1 z ∧
    b = spec (Λ.aux_sym_18 (z - p1)) (auxDef_1800 Λ κ (aux_sym_25 l J D F))}

end h_step_4442

def auxDef_7184 : Prop :=
  ∀ (I : ℕ → Ideal aux_sym_7951) (q : Ideal aux_sym_7951), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal aux_sym_7951, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : aux_sym_7951, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def auxDef_10614 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (z : Fin 4 → ℂ), complexDef_528 Λ z →
    ∀ b ∈ aux_decl_554 Λ, MvPolynomial.aeval (Λ.aux_sym_18 z) b = 0

def mvpolyComplexDerivDef_3 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (z v : Fin 4 → ℂ) (t : ℂ) (b : aux_sym_7951), complexDef_528 Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.aux_sym_18 (z + s • v)) b)
      (MvPolynomial.aeval (Λ.aux_sym_18 (z + t • v)) (Λ.aux_sym_3308 v b)) t

def idealComplexDef_13 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (p : Ideal aux_sym_7951) (z v : Fin 4 → ℂ), z ∈ aux_sym_4529 Λ p → v ∈ Stab Λ p →
    complexDef_528 Λ (z + v) → z + v ∈ aux_sym_4529 Λ p

def mvpolyIdealComplexDef_33 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (p : Ideal aux_sym_7951) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → mvpolyAlgHomComplexDef_14 F ∈ p →
    (aux_sym_4529 Λ p).Nonempty → Stab Λ p ≠ ⊤

def complexDef_337 : Prop :=
  weierstrassComplexDef_14 → ∀ (l : ℂ) (Λ : AuxNs420 l) (i : Fin 4), (Λ.aux_sym_3081 i).Separable

def mvpolyIdealComplexDef_10 : Prop :=
  weierstrassComplexDef_14 → ∀ (l : ℂ) (Λ : AuxNs420 l) (p : Ideal aux_sym_7951), p.IsPrime → aux_decl_554 Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), aux_sym_1878 i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def aux_sym_8426 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = derivationRingHomComplexDef δ α b

def mvpolyIdealComplexDef_16 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal aux_sym_7951)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ mvpolyIdealComplexDef_12 Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (aux_sym_10930 J) ∧ b.totalDegree ≤ 12 * D

def mvpolyIdealComplexDef_18 : Prop :=
  weierstrassComplexDef_25 → ∀ (l : ℂ) (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal aux_sym_7951)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ auxDef_222 J) →
      (∀ γ ∈ Γ, γ ∈ auxDef_222 J) → AuxStruct27 Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + γ) '' mvpolyIdealComplexDef_12 Λ F D n p J Γ p1) =
          mvpolyIdealComplexDef Λ F n p J Γ p1 u γ

def idealComplexFinsetDef : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (p : Ideal aux_sym_7951), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, AuxStruct27 Λ p J Γ p1

def mvpolyIdealComplexDef_43 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal aux_sym_7951)
    (J : Finset (Fin 4)) (h : IsCompl (auxDef_222 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    aux_sym_7276 Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.auxDef_13256.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ mvpolyIdealComplexDef Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def mvpolyLinIndepIdealDef : Prop :=
  weierstrassComplexDef_11 → weierstrassComplexDef_14 → ∀ (l : ℂ) (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal aux_sym_7951)
    (e : aux_sym_7951) (J : Finset (Fin 4)) (h : IsCompl (auxDef_222 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → aux_decl_554 Λ ≤ p → aux_sym_7276 Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ aux_sym_7276 Λ F n →
    (aux_sym_4529 Λ p).Nonempty → m = J.card → (∀ j, u j ∈ auxDef_222 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = γ) → AuxStruct27 Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, aux_sym_6263 m ^ (4 * c) ≤ mvpolyIdealComplexDef Λ F n p J Γ p1 u γ ⊔ aux_sym_6263 m ^ k

def AuxNs2366 : Prop :=
  weierstrassComplexDef_14 → ∀ (l : ℂ) (Λ : AuxNs420 l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set aux_sym_7951),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ auxDef_222 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ auxDef_222 J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ complexFinsetDef_12 Λ J → γ = γ') →
    p1 ∈ auxDef_222 J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.aux_sym_7739 i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (aux_sym_10930 J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, aux_sym_6263 m ^ (4 * c) ≤ Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + γ) '' L) ⊔ aux_sym_6263 m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def AuxNs2307 : Prop :=
  ∀ (l : ℂ) (Λ : AuxNs420 l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (auxDef_222 J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ complexFinsetDef_12 Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem of_complex_lem_868 {l : ℂ} (Λ : AuxNs420 l) : complexDef_528 Λ (fun i => Λ.complexDef_473 i / 2) := by
  intro i
  fin_cases i <;>
    simp [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem le_of_mvpoly_complex_lem_8 {l : ℂ} (Λ : AuxNs420 l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    aux_sym_7276 Λ F n ≤ aux_sym_7276 Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def auxDef_755 : Prop :=
  auxDef_7184 → auxDef_10614 → mvpolyIdealComplexDef_33 → mvpolyIdealComplexDef_16 → mvpolyIdealComplexDef_18 → idealComplexFinsetDef → mvpolyIdealComplexDef_43 → mvpolyLinIndepIdealDef → AuxNs2366 → AuxNs2307 → weierstrassComplexDef_14 → weierstrassComplexDef_25 → weierstrassComplexDef_11 → complexDef_390

end

end aux_sym_8266.aux_sym_6392.Z
