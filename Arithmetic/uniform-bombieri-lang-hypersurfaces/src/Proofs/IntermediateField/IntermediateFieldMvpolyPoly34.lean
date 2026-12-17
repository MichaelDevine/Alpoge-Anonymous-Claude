import Proofs.MvPolynomial.Mvpoly21
import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter
noncomputable section

def aux_sym_79 (κ : Type) {Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (s : Set Ω) : Cardinal := Algebra.trdeg κ (adjoin κ s)

def aux_sym_138 {ι Ω : Type} [Field Ω] (y : ι → Ω) : Set Ω := {a | ∃ i j, a = y i / y j}

def aux_sym_407 (k : Type) {ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (y : ι → Ω) : Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval y : MvPolynomial ι k →ₐ[k] Ω)

def Over (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) : Prop :=
  ∀ c : k, algebraMap k Ω c ∈ O

def auxDef_1495 {k ι Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω)
    (D : Ideal (MvPolynomial ι k)) : Prop :=
  Over k O ∧ (∀ i, y i ∈ O) ∧ ∀ P, P ∈ D ↔ O.valuation (aeval y P) < 1

def auxDef_13906 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (E' E : Set Ω) : Prop :=
  ∀ a ∈ E', ∃ b ∈ E, O.valuation a = O.valuation b

def aux_sym_9734 {ι Ω : Type} [Fintype ι] [Field Ω] (O : ValuationSubring Ω) (y : ι → Ω) : O.ValueGroup :=
  Finset.univ.sup fun i => O.valuation (y i)

def AuxNs3220 (s : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((s ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 0)

structure AuxStruct217 (k : Type) [Field k] where
  n : ℕ
  M : ℕ
  d : ℕ
  two_le : 2 ≤ d
  I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k)
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ I)
  indep : ∀ P : MvPolynomial (Fin n) k, rename Sum.inl P ∈ I → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j)) ∈ I
  F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  pole : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
    I ≤ aux_sym_407 k y → max 1 (aux_sym_9734 O fun i => aeval y (F (.inl i))) = max 1 (aux_sym_9734 O fun i => y (.inl i)) ^ d

namespace AuxStruct217
variable {k : Type} [Field k] (S : AuxStruct217 k) {Ω : Type} [Field Ω] [Algebra k Ω]

abbrev ι : Type := Fin S.n ⊕ Fin S.M
abbrev R : Type := MvPolynomial S.ι k
def aux_sym_7508 (y : S.ι → Ω) : Prop := S.I ≤ aux_sym_407 k y
def AuxStruct27 (y : S.ι → Ω) : Prop := aux_sym_407 k y = S.I
def aux_sym_387 (y : S.ι → Ω) : S.ι → Ω := fun i => aeval y (S.F i)
def aux_sym_4696 (y : S.ι → Ω) : IntermediateField k Ω := adjoin k (Set.range y)
def push (D : Ideal S.R) : Ideal S.R := D.comap (bind₁ S.F)
def AuxNs190 (D : Ideal S.R) : Prop := D.IsPrime ∧ S.I ≤ D ∧ Algebra.trdeg k (S.R ⧸ D) + 1 = S.n
def aux_sym_311 (C : Set (Ideal S.R)) (D : Ideal S.R) : Prop := ∀ j, ∀ c ∈ C, S.push^[j] c ≠ D
def AuxNs5436 (D : Ideal S.R) : Prop := {D' | S.AuxNs190 D' ∧ ∃ j, S.push^[j] D' = D}.Finite
def AuxNs5212 : Prop := ∀ (p : ℕ), p.Prime → (p : k) = 0 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω), S.AuxStruct27 y →
  (adjoin k (Set.range fun i => y (.inl i))).relfinrank (S.aux_sym_4696 y) * S.d ^ S.n < p
def aux_sym_3679 (O : ValuationSubring Ω) (l : ℕ) (y : S.ι → Ω) : Set (S.ι → Ω) :=
  {y' | S.aux_sym_7508 y' ∧ S.aux_sym_387^[l] y' = S.aux_sym_387^[l] y ∧ ∀ i, O.valuation (y' i - y i) < 1}
def Loc (l : ℕ) (D : Ideal S.R) (e : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω), S.AuxStruct27 y → auxDef_1495 O y D → (S.aux_sym_3679 O l y).ncard = e
def AuxNs1192 (D : Ideal S.R) : Prop := ¬ S.Loc 1 D 1
def auxDef_4875 (y : ℤ → S.ι → Ω) : Prop := (∀ b, S.AuxStruct27 (y b)) ∧ ∀ b, S.aux_sym_387 (y (b + 1)) = y b
def idealDef_54 (C : Set (Ideal S.R)) (y y' : ℤ → S.ι → Ω) : Prop := ∀ b (O : ValuationSubring Ω) D D', S.AuxNs190 D →
  auxDef_1495 O (y b) D → auxDef_1495 O (y' b) D' → S.aux_sym_311 C D → S.aux_sym_311 C D' →
    auxDef_13906 O (S.aux_sym_4696 (y' b)) (S.aux_sym_4696 (y b)) ∧ auxDef_13906 O (S.aux_sym_4696 (y b)) (S.aux_sym_4696 (y' b))
def AuxNs6656 (y y' : ℤ → S.ι → Ω) : Prop := ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ b (O : ValuationSubring Ω) D D', S.AuxNs190 D →
  auxDef_1495 O (y b) D → auxDef_1495 O (y' b) D' → S.aux_sym_311 C D → S.aux_sym_311 C D' → auxDef_13906 O (S.aux_sym_4696 (y' b)) (S.aux_sym_4696 (y b))
structure AuxNs124 (y y' : ℤ → S.ι → Ω) : Prop where
  fld_1271 : S.auxDef_4875 y
  fld_2404 : S.auxDef_4875 y'
  meet : ∃ a, y a = y' a
  exact : ∃ C : Set (Ideal S.R), C.Finite ∧ S.idealDef_54 C y y'
def evalDef_18 (z : S.ι → k) : Prop := ∀ P ∉ S.I, ∃ (j : ℕ) (z' : S.ι → k), S.aux_sym_7508 z' ∧ S.aux_sym_387^[j] z' = z ∧ eval z' P ≠ 0
end AuxStruct217

def Hom {k ι : Type} [Field k] (I : Ideal (MvPolynomial ι k)) : Prop := ∀ P ∈ I, ∀ m, homogeneousComponent m P ∈ I

structure aux_sym_10109 (k : Type) [Field k] extends AuxStruct217 k where
  pos : 0 < n
  hom : Hom I
  aux_sym_2222 : ∀ i, (F i).IsHomogeneous d

namespace aux_sym_10109
variable {k : Type} [Field k] (S : aux_sym_10109 k)
def AuxNs235 (x : S.ι → k) : Prop := S.aux_sym_7508 x ∧ ∀ (a b m : ℕ) (P : S.R), 0 < b → P.IsHomogeneous m → P ∉ S.I →
  ∃ j, eval (S.aux_sym_387^[a + b * j] x) P ≠ 0
def auxDef_10555 : Prop := ∀ x, S.AuxNs235 x → ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I →
  {n | eval (S.aux_sym_387^[n] x) P = 0}.Finite
end aux_sym_10109

structure Quot {k : Type} [Field k] (S : aux_sym_10109 k) where
  T : aux_sym_10109 k
  b : ℕ
  m : ℕ
  b_pos : 0 < b
  deg : T.d = S.d ^ b
  dim : T.n + m = S.n
  D : Ideal (MvPolynomial (S.ι ⊕ T.ι) k)
  prime : D.IsPrime
  left : D.comap (rename Sum.inl) = S.I
  right : D.comap (rename Sum.inr) = T.I
  scale : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω) (c c' : Ω),
    D ≤ aux_sym_407 k (Sum.elim y q) → D ≤ aux_sym_407 k (Sum.elim (c • y) (c' • q))
  trdeg : Algebra.trdeg k (MvPolynomial (S.ι ⊕ T.ι) k ⧸ D) = S.n + 1
  step : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), aux_sym_407 k (Sum.elim y q) = D →
    aux_sym_407 k (Sum.elim (S.aux_sym_387^[b] y) (T.aux_sym_387 q)) = D ∧ aux_sym_138 q ⊆ adjoin k (aux_sym_138 y ∪ aux_sym_138 (T.aux_sym_387 q))
  aux_sym_1139 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (q : T.ι → Ω), S.aux_sym_7508 y →
    D ≤ aux_sym_407 k (Sum.elim (S.aux_sym_387^[b] y) q) → ∃ q', D ≤ aux_sym_407 k (Sum.elim y q') ∧ T.aux_sym_387 q' = q
  fibre : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : T.ι → Ω), D ≤ aux_sym_407 k (Sum.elim y q) → q ≠ 0 →
    aux_sym_79 (adjoin k (aux_sym_138 q)) (aux_sym_138 y) ≤ m

end
end aux_sym_10583
