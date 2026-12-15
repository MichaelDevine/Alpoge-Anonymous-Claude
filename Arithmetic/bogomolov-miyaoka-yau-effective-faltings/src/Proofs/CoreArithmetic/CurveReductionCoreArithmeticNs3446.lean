module
public import Proofs.CoreArithmetic.CurveReductionLevelCoreArithmeticExists
public import Proofs.CoreArithmetic.CurveReductionCardProdNe
public import Proofs.CoreArithmetic.CurveReductionMvpolyPolyNat

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R] (ν : IsSubadditiveTensorNorm R) {s : ArtinGaloisNs502} {ψ φ : Type}

structure ArtinGaloisNs1328.CoreArithmeticNs3446 {κ : Type} (L : ArtinGaloisNs1328 κ R) (n : ℕ) : Prop where
  mvpolyPolyDef_636 : ν.CombinatoricsGraphNs350.size L.G ≤ n
  poly : ν.witt_subspace_eq_of_mvpoly_poly_lem.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  coreArithmeticDef_2306 : ν.size L.val_fld_4166 ≤ n
  denom : ν.witt_subspace_eq_of_mvpoly_poly_lem.size L.D ≤ n
  num : ∀ c, ν.CombinatoricsGraphNs350.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure CoreArithmeticNs704.CoreArithmeticNs3446 {κ : Type} {N : ℕ} (t : CoreArithmeticNs704 κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.CombinatoricsGraphNs350.size (t.χ c) ≤ n
  trace : ∀ γ, ν.witt_subspace_eq_of_mvpoly_poly_lem.size (t.τ γ) ≤ n

structure CoreArithmeticNs1012.CoreArithmeticNs3446 (t : CoreArithmeticNs1012 s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  prop_fld_1488 : ν.size t.prop_fld_1488 ≤ n
  q : ν.size t.q ≤ n
  abs_eq_lem_636 : ν.size t.abs_eq_lem_636 ≤ n
  mvpolyPolyMvpolyDef_354 : ∀ η, ν.CombinatoricsGraphNs350.size (t.mvpolyPolyMvpolyDef_354 η) ≤ n
  denom : ∀ η, ν.witt_subspace_eq_of_mvpoly_poly_lem.size (t.denom η) ≤ n
  prop_fld_1540 : ∀ η, ν.witt_subspace_eq_of_mvpoly_poly_lem.size (t.prop_fld_1540 η) ≤ n
  prop_fld_352 : ∀ η, t.prop_fld_352 η ≤ n

structure CoreArithmeticNs3828.CoreArithmeticNs3446 (t : CoreArithmeticNs3828 s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).CoreArithmeticNs3446 ν n

structure CoreArithmeticNs244.CoreArithmeticNs3446 (P : CoreArithmeticNs244 R) (n : ℕ) : Prop where
  num : ν.CombinatoricsGraphNs350.size P.num ≤ n
  den : ν.CombinatoricsGraphNs350.size P.den ≤ n
  prop_fld_1980 : ν.CombinatoricsGraphNs350.size P.prop_fld_1980 ≤ n
  prop_fld_684 : ν.CombinatoricsGraphNs350.size P.prop_fld_684 ≤ n
  poly : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P.n ≤ n
  prop_fld_1234 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P.prop_fld_1234 ≤ n
  prop_fld_352 : P.prop_fld_352 ≤ n
  inverse : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P.a ≤ n
  eqn : ν.CombinatoricsGraphNs350.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure CoreArithmeticNs970.CoreArithmeticNs3446 (t : CoreArithmeticNs970 s φ R) (n : ℕ) : Prop where
  base : t.base.CoreArithmeticNs3446 ν n
  classes : t.classes.CoreArithmeticNs3446 ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure CoreArithmeticNs2456.CoreArithmeticNs3446 (t : CoreArithmeticNs2456 s ψ φ R) (n : ℕ) : Prop where
  base : t.base.CoreArithmeticNs3446 ν n
  classes : t.classes.CoreArithmeticNs3446 ν n
  pair : ∀ f, (t.pair f).CoreArithmeticNs3446 ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  prop_fld_1516 : ∀ f k l, ν.size (t.prop_fld_1516 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem ArtinGaloisNs1328.CoreArithmeticNs3446.mono {κ : Type} {L : ArtinGaloisNs1328 κ R} (h : L.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : L.CoreArithmeticNs3446 ν n :=
  ⟨h.mvpolyPolyDef_636.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.coreArithmeticDef_2306.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem CoreArithmeticNs704.CoreArithmeticNs3446.mono {κ : Type} {N : ℕ} {t : CoreArithmeticNs704 κ N R} (h : t.CoreArithmeticNs3446 ν m) (hm : m ≤ n) :
    t.CoreArithmeticNs3446 ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem CoreArithmeticNs1012.CoreArithmeticNs3446.mono {t : CoreArithmeticNs1012 s R} (h : t.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : t.CoreArithmeticNs3446 ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.prop_fld_1488.trans hm, h.q.trans hm, h.abs_eq_lem_636.trans hm, fun η => (h.mvpolyPolyMvpolyDef_354 η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.prop_fld_1540 η).trans hm, fun η => (h.prop_fld_352 η).trans hm⟩

theorem CoreArithmeticNs3828.CoreArithmeticNs3446.mono {t : CoreArithmeticNs3828 s φ R} (h : t.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : t.CoreArithmeticNs3446 ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem CoreArithmeticNs244.CoreArithmeticNs3446.mono {P : CoreArithmeticNs244 R} (h : P.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : P.CoreArithmeticNs3446 ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.prop_fld_1980.trans hm, h.prop_fld_684.trans hm, h.poly.trans hm,
    h.prop_fld_1234.trans hm, h.prop_fld_352.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem CoreArithmeticNs970.CoreArithmeticNs3446.mono {t : CoreArithmeticNs970 s φ R} (h : t.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : t.CoreArithmeticNs3446 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.mono {t : CoreArithmeticNs2456 s ψ φ R} (h : t.CoreArithmeticNs3446 ν m) (hm : m ≤ n) : t.CoreArithmeticNs3446 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.prop_fld_1516 f k l).trans hm⟩

end Arithmetic2.CurveReduction
