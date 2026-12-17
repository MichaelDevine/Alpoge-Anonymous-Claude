module

public import Proofs.Measure.MeasureIntegralFilterExists
public import Proofs.Measure.MeasureMatrixFilterDefs
public import Proofs.General.AuxModule56
import Proofs.Measure.MeasureTendstoNhdsLt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

abbrev aux_sym_7243 (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (aux_sym_7243 P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (aux_sym_7243 P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (aux_sym_7243 P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure aux_sym_279 extends AuxStruct53 ℚ where
  prod : AuxNs2568 aux_sym_1917.AuxNs392 F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toAuxStruct53.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε
  pl : Nat.Primes → aux_sym_9762 (M.Sub Unit)
  fld_550 : ∀ ℓ, (pl ℓ).B = Set.univ
  aux_sym_3447 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    AuxStruct26.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.aux_sym_9569 (padicValInt ℓ q) S
  aux_sym_2528 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toAuxStruct26.Sub ι
  fld_2772 : ∀ ℓ S, aux_sym_2528 ℓ S = (pl ℓ).aux_sym_2528 S
  fld_288 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.AuxNs94 (aux_sym_2528 ℓ S) ∧ (pl ℓ).T.aux_sym_332 (aux_sym_2528 ℓ S) = aux_sym_3844.aux_sym_6360 S
  fld_2377 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 ℓ (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (aux_sym_2528 ℓ S).aux_sym_6126 (aux_sym_2528 ℓ S')
  aux_sym_4424 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    aux_sym_2528 ℓ (S ⊓ S'.aux_sym_254 (aux_sym_9362 ℚ t)) = aux_sym_2528 ℓ S ⊓ (aux_sym_2528 ℓ S').aux_sym_254 t
  aux_sym_6195 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (aux_sym_2528 ℓ S).map t ≤ aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ t))
  aux_sym_2198 : ∀ ℓ, (pl ℓ).T.AuxStruct247 (aux_sym_4202 aux_sym_247)
  fld_1185 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (aux_sym_2198 ℓ).app g (aux_sym_2528 ℓ S) = aux_sym_2528 ℓ ((act.hom g).app ι S)
  fld_1892 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toAuxStruct53.aux_decl_72) → S 0 = aux_sym_10033.aux_sym_3244 U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, MatrixSumStruct2 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => aux_sym_3844.aux_sym_6360 (U j)) fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (aux_sym_2528 ℓ (S (i + 1)))
        (aux_sym_2528 ℓ (S i) ⊔ AuxStruct26.Sub.aux_sym_139 (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (matrixLogSumDef (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, AuxStruct53 (aux_sym_7243 P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  aux_sym_9838 : ∀ P {ι} [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := (res P).M) (red P S) = aux_sym_3844.aux_sym_6360 S
  aux_sym_4630 : ∀ P (x : aux_sym_1917 aux_sym_247) a, x.AuxNs392 → red P ((F x).step a) = ((res P).F x).step a
  aux_sym_510 : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  aux_sym_1430 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (red P S).aux_sym_6126 (red P S')
  aux_sym_8319 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (aux_sym_9362 _ t) ≤ red P (S.map (aux_sym_9362 ℚ t)) ∧
    (res P).M.rel (red P (S.map (aux_sym_9362 ℚ t))) ((red P S).map (aux_sym_9362 _ t)) ≤
      (pl P).T.rel (aux_sym_2528 P (S.map (aux_sym_9362 ℚ t))) ((aux_sym_2528 P S).map t)

namespace aux_sym_279
variable (A : aux_sym_279) {ι κ : Type} [Fintype ι] [Fintype κ]
def aux_sym_9836 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (S.map (aux_sym_9362 ℚ t))) ((A.aux_sym_2528 ℓ S).map t)).toReal
def aux_sym_358 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_9836 ℓ t S
theorem aux_eq_lem_1295 (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  aux_sym_7861.aux_eq_lem_10454 (L := (A.res P).M.Sub Unit) (((A.aux_sym_9838 P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def auxDef_6224 (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  aux_sym_6440.aux_decl_211 (L' := (A.res P).M.Sub Unit) (A.red P) (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P) y
def AuxNs1526 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toAuxStruct53.AuxNs457 (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toAuxStruct262.X
instance (ℓ : Nat.Primes) : MulAction (aux_sym_4202 aux_sym_247) (A.X ℓ) := (A.aux_sym_2198 ℓ).auxDef_183
instance (ℓ : Nat.Primes) : IsIsometricSMul (aux_sym_4202 aux_sym_247) (A.X ℓ) := ⟨(A.aux_sym_2198 ℓ).aux_lem_24831⟩
theorem aux_eq_lem_12039 (ℓ) (g : aux_sym_4202 aux_sym_247) (n : A.X ℓ) :
    (A.pl ℓ).aux_sym_10069 (g • n) = (A.pl ℓ).aux_sym_10069 n ∧ g • (AuxNs423.o : A.X ℓ) = AuxNs423.o :=
  ⟨(A.aux_sym_2198 ℓ).aux_sym_10069 g n.pt.2, (A.aux_sym_2198 ℓ).aux_eq_lem_13819 g⟩
theorem aux_lem_13515 (ℓ : Nat.Primes) : (A.pl ℓ).T.AuxNs4 ℓ := A.aux_sym_3447 ℓ
theorem aux_eq_zero_lem_467 (y : A.M.F) (h : ∀ g : aux_sym_4202 aux_sym_247, A.toAuxStruct53.aux_sym_192 g y = y) : y.aux_sym_2728 = 0 :=
  A.toAuxStruct53.aux_eq_zero_lem_467 A.prod (A.dense Unit) y h
def aux_sym_6286 (ℓ : Nat.Primes) : AuxNs3899 A.M (A.pl ℓ).T :=
  ⟨A.aux_sym_2528 ℓ, A.fld_288 ℓ, A.fld_2377 ℓ, A.aux_sym_4424 ℓ, A.aux_sym_6195 ℓ⟩
theorem aux_eq_lem_9831 (P : Nat.Primes) {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : A.auxDef_6224 P (A.F x) = (A.res P).F x :=
  aux_sym_6440.ext (funext fun a => A.aux_sym_4630 P x a h)
private theorem aux_eq_lem_11099 (ℓ) (g : aux_sym_4202 aux_sym_247) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).fld_2693 (A.toAuxStruct53.aux_sym_192 g y) = (A.aux_sym_2198 ℓ).aux_decl_812 g ((A.pl ℓ).fld_2693 y) := by
  have hy' : (Set.range (A.toAuxStruct53.aux_sym_192 g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).aux_sym_2528 S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine AuxNs423.ext (Subtype.ext ((A.aux_sym_2198 ℓ).aux_eq_lem_13191 g (fun β => (A.pl ℓ).T.aux_sym_7336 _ _ (hC _))
    ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 y).pt.2) ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 _).pt.2) ((A.pl ℓ).fld_791 y hy) ?_))
  simp only [(A.aux_sym_2198 ℓ).aux_sym_9569 g _ _ (hC _)]
  simpa only [← A.fld_2772, A.fld_1185, AuxStruct53.aux_sym_4406] using (A.pl ℓ).fld_791 _ hy'
theorem aux_eq_lem_8588 (ℓ) (g : aux_sym_4202 aux_sym_247) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).aux_sym_344 (A.toAuxStruct53.aux_sym_192 g y) = g • (A.pl ℓ).aux_sym_344 y ∧
    (A.pl ℓ).b (A.toAuxStruct53.aux_sym_192 g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).aux_sym_7223 _ ((A.aux_sym_2198 ℓ).aux_lem_24831 g) (A.toAuxStruct53.aux_sym_192 g)
    (A.toAuxStruct53.aux_lem_11934 g).continuous (A.toAuxStruct53.eq_of_nnreal_lem_290 g)
    (fun y => by rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757, A.toAuxStruct53.aux_eq_lem_2644])
    fun _ hy => A.aux_eq_lem_11099 ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end aux_sym_279

end aux_sym_4249
