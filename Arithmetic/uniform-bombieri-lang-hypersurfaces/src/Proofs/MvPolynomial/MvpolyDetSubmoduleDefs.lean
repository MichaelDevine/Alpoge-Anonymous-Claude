module
public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

structure AuxNs1802 (k : Type) [Field k] where
  Base : Type
  Red : Type
  AuxStruct121 : Type
  Func : Type
  AuxNs781 : Type
  Frame : Type
  Coord : Type
  [algHomSubringDef_7 : CommRing Base]
  [h_step_41116 : CommRing Red]
  [h_step_26441 : Algebra k Red]
  [h_step_37927 : Fintype AuxNs781]
  [h_step_14867 : Fintype Func]
  [h_step_53888 : Fintype Coord]
  [h_step_43588 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  aux_sym_10907 : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [aux_sym_6678 : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  fld_1684 : ℕ
  fld_1201 : ∀ f, red (jacobian f) ∈ grade fld_1684
  fld_139 : ℤ
  aux_sym_4039 : ℤ
  fld_1433 : ℤ

attribute [instance] AuxNs1802.algHomSubringDef_7 AuxNs1802.h_step_41116 AuxNs1802.h_step_26441 AuxNs1802.h_step_37927
  AuxNs1802.h_step_14867 AuxNs1802.h_step_53888 AuxNs1802.h_step_43588 AuxNs1802.aux_sym_6678

variable {k : Type} [Field k]

abbrev AuxNs1802.AuxNs214 (𝒮 : AuxNs1802 k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.AuxNs781)

def AuxNs1802.aux_sym_257 (𝒮 : AuxNs1802 k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.fld_139 + (𝒮.dim + 𝒮.rank) * 𝒮.aux_sym_4039 +
    p * (𝒮.fld_1433 + 𝒮.dim * 𝒮.fld_1684)

structure AuxNs400 (𝒮 : AuxNs1802 k) (R : Type) [CommRing R] [Algebra k R] where
  fld_850 : Type
  Lift : Type
  Total : Type
  [h_step_37271 : CommRing fld_850]
  [h_step_47750 : CommRing Lift]
  [h_step_53070 : CommRing Total]
  [algHomDef_128 : Algebra 𝒮.Base fld_850]
  [liftAlgebra : Algebra fld_850 Lift]
  [h_step_46818 : Algebra R Total]
  aux_sym_3970 : aux_sym_2482 𝒮.dim 𝒮.order 𝒮.aux_sym_10907 𝒮.AuxStruct121 fld_850 Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  alg_hom_fld_30 : ∀ t, aux_sym_3970.base (algebraMap 𝒮.Base fld_850 t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ fld_850
  fld_2353 : Algebra.FormallySmooth 𝒮.Base fld_850
  aux_sym_9004 : ∀ f, AuxNs1260 ℤ (fun i => algebraMap 𝒮.Base fld_850 (𝒮.frame f i))
    (algebraMap 𝒮.Base fld_850 (𝒮.jacobian f))
  aux_sym_9223 : aux_sym_3970.aux_sym_5061 𝒮.Func 𝒮.AuxNs781
  aux_sym_10019 : aux_sym_9223.AuxNs506 𝒮.rank

attribute [instance] AuxNs400.h_step_37271 AuxNs400.h_step_47750 AuxNs400.h_step_53070 AuxNs400.algHomDef_128
  AuxNs400.liftAlgebra AuxNs400.h_step_46818

structure AuxNs400.alg_hom_aux {𝒮 : AuxNs1802 k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : AuxNs400 𝒮 R) (M' : AuxNs400 𝒮 R')
    extends M.aux_sym_3970.AuxStruct150 M'.aux_sym_3970 where
  alg_hom_fld_11 : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.fld_850 t
  fld_1938 : ∀ a, aux_sym_9295 (M.coord a) = M'.coord a
  fld_2922 : Function.Injective aux_sym_9295
  compatible : M.aux_sym_9223.AuxNs178 M'.aux_sym_9223 toAuxStruct202 1 1
  det_fld_2 : matrix.det = 1

structure AuxNs400.AuxNs6431 {𝒮 : AuxNs1802 k} {R : Type} [CommRing R] [Algebra k R] (M : AuxNs400 𝒮 R)
    (Γ : M.aux_sym_3970.RingHomAlgHomIUnionStruct) (t : kˣ) extends M.aux_sym_3970.AuxStruct202 M.aux_sym_3970 where
  alg_hom_fld_27 : 𝒮.Red →ₐ[k] 𝒮.Red
  fld_1172 : ∀ d, ∀ a ∈ 𝒮.grade d, alg_hom_fld_27 a = (t : k) ^ d • a
  fld_1938 : ∀ a, aux_sym_9295 (M.coord a) = M.coord (alg_hom_fld_27 a)
  fld_2482 : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.aux_sym_3970.red v) = algebraMap k R ((t : k) ^ d) • M.aux_sym_3970.red v
  compatible : M.aux_sym_9223.AuxNs178 M.aux_sym_9223 toAuxStruct202 (algebraMap k R (t ^ 𝒮.fld_139))
    (algebraMap k R (t ^ 𝒮.aux_sym_4039))
  det_fld_2 : matrix.det = algebraMap k R (t ^ 𝒮.fld_1433)

structure AuxStruct20 (𝒮 : AuxNs1802 k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [h_step_38671 : CommRing Gen]
  [h_step_48939 : Nontrivial Gen]
  [h_step_17471 : Algebra k Gen]
  [valuationSubringDef : ∀ a, CommRing (Loc a)]
  [h_step_10461 : ∀ a, Algebra k (Loc a)]
  gen : AuxNs400 𝒮 Gen
  loc : ∀ a, AuxNs400 𝒮 (Loc a)
  res : ∀ a, (loc a).alg_hom_aux gen
  aux_sym_10295 : Function.Injective gen.coord
  aux_sym_7249 : ∀ z : Gen, (∀ a, ∃ w, (res a).aux_sym_9295 w = z) → ∃ w, gen.coord w = z
  fld_2763 : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).aux_sym_9223.AuxStruct11
  aux_sym_3532 : gen.aux_sym_3970.RingHomAlgHomIUnionStruct
  alg_hom_fld_2 : ∀ f i, algebraMap _ gen.fld_850 (𝒮.frame f i) ∈ aux_sym_3532.fld_600 1
  aux_sym_930 : ∀ t, gen.AuxNs6431 aux_sym_3532 t

attribute [instance] AuxStruct20.h_step_38671 AuxStruct20.h_step_48939 AuxStruct20.h_step_17471 AuxStruct20.valuationSubringDef
  AuxStruct20.h_step_10461

namespace AuxStruct20

variable {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) {A : Type} [CommRing A]

def AuxNs295 (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def AuxNs315 (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).aux_sym_3970.aux_sym_7565 (𝒜.loc a).aux_sym_3970.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).aux_sym_9223.aux_sym_77 y
      ((𝒜.loc a).aux_sym_3970.linearMapDef_2 ((𝒜.loc a).aux_sym_9223.func (β b)))

end AuxStruct20

noncomputable def AuxNs1802.aux_sym_42 (𝒮 : AuxNs1802 k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure AuxStruct20.AuxNs6166 {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.aux_sym_257 p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AuxNs295 x →
    AuxNs1965 p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.aux_sym_42 x δ f' (P f')

def mvpolyEvalDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮), ∃ P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.AuxNs6166 p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.AuxNs315 x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def ringHomAlgHomPrimeDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : AuxNs1802 k)
    (𝒜 : AuxStruct20 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.AuxNs315 (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.AuxNs6166 p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end aux_sym_5167.aux_sym_6953.AuxNs60
