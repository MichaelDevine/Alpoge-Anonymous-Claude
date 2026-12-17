module
public import Proofs.NumberField.NumberFieldPolyRingHom5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

def AuxNs4991 (F : Type) [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] (J : ℝ) (x y : K)
    (n : ℕ) (w : K) : Prop :=
  ∃ P Q : F[X][Y], (auxDef_6454 F J).aux_sym_3472.size P ≤ n ∧ (auxDef_6454 F J).aux_sym_3472.size Q ≤ n ∧
    aevalAeval x y Q ≠ 0 ∧ w * aevalAeval x y Q = aevalAeval x y P

structure aux_sym_2482.AuxNs5980 {g d c : ℕ} (X : aux_sym_2482 g d) (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K)
    (la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)) (k n : ℕ) (t : X.K) : Prop where
  mem : t ∈ X.aux_sym_4787 k
  small : AuxNs4991 X.F J (auxDef_2065 (auxDef_11738 e la)) (auxDef_13601 (auxDef_11738 e la)) n
    (t / aux_sym_1376 X.F X.x (auxDef_2065 (auxDef_11738 e la)) ^ k)

variable {s : AuxNs1294} {d : ℕ} {Ω Ω' : Type}

structure AuxStruct320.AuxNs5898 (V : AuxStruct320 s d Ω) (n : ℕ) : Prop where
  poly : ∀ o, (auxDef_6454 (V.X o).F (V.J o)).aux_decl_80.size (V.C o).π ≤ n
  value : ∀ o a, (auxDef_6454 (V.X o).F (V.J o)).size ((V.C o).a a) ≤ n

structure AuxNs1083.AuxNs5898 {hT : AuxStruct81} (V : AuxNs1083 hT s d Ω) (n : ℕ) : Prop where
  aux_sym_3527 : V.toAuxStruct320.AuxNs5898 n
  basis : ∀ o a, (V.X o).AuxNs5980 (V.J o) (V.e o) (V.aux_sym_7090 s.σ.aux_decl_918) a.1.1 n (V.f o a)
  aux_sym_7170 : V.aux_sym_7170 ≤ n
  aux_sym_10485 : V.aux_sym_10485 ≤ n

variable {m n : ℕ}

theorem AuxNs4991.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ}
    {x y w : K} (h : AuxNs4991 F J x y m w) (hm : m ≤ n) : AuxNs4991 F J x y n w :=
  let ⟨P, Q, hP, hQ, h⟩ := h
  ⟨P, Q, hP.trans hm, hQ.trans hm, h⟩

theorem aux_sym_2482.AuxNs5980.mono {g c k : ℕ} {X : aux_sym_2482 g d} {J : ℝ} {e : Fin (aux_sym_8316 g d) → X.K}
    {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {t : X.K} (h : X.AuxNs5980 J e la k m t) (hm : m ≤ n) :
    X.AuxNs5980 J e la k n t :=
  ⟨h.mem, h.small.mono hm⟩

theorem AuxStruct320.AuxNs5898.mono {V : AuxStruct320 s d Ω} (h : V.AuxNs5898 m) (hm : m ≤ n) : V.AuxNs5898 n :=
  ⟨fun o => (h.poly o).trans hm, fun o a => (h.value o a).trans hm⟩

theorem AuxNs1083.AuxNs5898.mono {hT : AuxStruct81} {V : AuxNs1083 hT s d Ω} (h : V.AuxNs5898 m) (hm : m ≤ n) :
    V.AuxNs5898 n :=
  ⟨h.aux_sym_3527.mono hm, fun o a => (h.basis o a).mono hm, h.aux_sym_7170.trans hm, h.aux_sym_10485.trans (Nat.cast_le.2 hm)⟩

def AuxNs2762 (Γ : ℕ → ℕ) : Prop :=
  ∀ g d m b : ℕ, 2 ≤ g → 0 < m → g ≤ b → d ≤ b → m ≤ b → ∀ X : aux_sym_2482 g d, X.auxDef_12194 (auxDef_3974 g) →
    ∀ (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K), X.AuxNs63 J e → Γ b * X.size ≤ J → X.AuxNs154 (J / m)

end aux_sym_5167.aux_sym_3096
