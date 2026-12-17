module
public import Proofs.Polynomial.PolyRingHomFinset10
public import Proofs.Polynomial.PolyRingHomFinset4
public import Proofs.Polynomial.PolyRingHomFinset7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R] (ν : AuxStruct2 R) {s : AuxNs1294} {ψ φ : Type}

structure AuxNs3029.AuxNs5898 {κ : Type} (L : AuxNs3029 κ R) (n : ℕ) : Prop where
  aux_sym_4716 : ν.aux_sym_3472.size L.G ≤ n
  poly : ν.aux_decl_80.size L.π ≤ n
  centre : ν.size L.b ≤ n
  radius : ν.size L.ρ ≤ n
  aux_sym_8676 : ν.size L.fld_1836 ≤ n
  denom : ν.aux_decl_80.size L.D ≤ n
  num : ∀ c, ν.aux_sym_3472.size (L.num c) ≤ n
  weight : ∀ c, L.wt c ≤ n

structure AuxNs1363.AuxNs5898 {κ : Type} {N : ℕ} (t : AuxNs1363 κ N R) (n : ℕ) : Prop where
  eqn : ∀ c, ν.aux_sym_3472.size (t.χ c) ≤ n
  trace : ∀ γ, ν.aux_decl_80.size (t.τ γ) ≤ n

structure AuxNs1848.AuxNs5898 (t : AuxNs1848 s R) (n : ℕ) : Prop where
  core : ∀ l, ν.size (t.core l) ≤ n
  branch : ∀ l, ν.size (t.branch l) ≤ n
  left : ∀ k a c, ν.size (t.left k a c) ≤ n
  U : ν.size t.U ≤ n
  aux_sym_7085 : ν.size t.aux_sym_7085 ≤ n
  q : ν.size t.q ≤ n
  aux_sym_4614 : ν.size t.aux_sym_4614 ≤ n
  aux_sym_9082 : ∀ η, ν.aux_sym_3472.size (t.aux_sym_9082 η) ≤ n
  denom : ∀ η, ν.aux_decl_80.size (t.denom η) ≤ n
  fld_1956 : ∀ η, ν.aux_decl_80.size (t.fld_1956 η) ≤ n
  fld_462 : ∀ η, t.fld_462 η ≤ n

structure aux_sym_10522.AuxNs5898 (t : aux_sym_10522 s φ R) (n : ℕ) : Prop where
  scale : ∀ f c, ν.size (t.scale f c) ≤ n
  table : ∀ f η, (t.table f η).AuxNs5898 ν n

structure AuxNs484.AuxNs5898 (P : AuxNs484 R) (n : ℕ) : Prop where
  num : ν.aux_sym_3472.size P.num ≤ n
  den : ν.aux_sym_3472.size P.den ≤ n
  fld_2484 : ν.aux_sym_3472.size P.fld_2484 ≤ n
  fld_918 : ν.aux_sym_3472.size P.fld_918 ≤ n
  poly : ν.aux_decl_80.size P.n ≤ n
  fld_1584 : ν.aux_decl_80.size P.fld_1584 ≤ n
  fld_462 : P.fld_462 ≤ n
  inverse : ν.aux_decl_80.size P.a ≤ n
  eqn : ν.aux_sym_3472.size P.χ ≤ n
  lcInv : ν.size P.lcInv ≤ n

structure AuxNs1784.AuxNs5898 (t : AuxNs1784 s φ R) (n : ℕ) : Prop where
  base : t.base.AuxNs5898 ν n
  classes : t.classes.AuxNs5898 ν n
  quotient : ∀ f a, ν.size (t.θ f a) ≤ n
  matrix : ∀ f a, ν.size (t.M f a) ≤ n

structure AuxNs4206.AuxNs5898 (t : AuxNs4206 s ψ φ R) (n : ℕ) : Prop where
  base : t.base.AuxNs5898 ν n
  classes : t.classes.AuxNs5898 ν n
  pair : ∀ f, (t.pair f).AuxNs5898 ν n
  part : ∀ f k l, ν.size (t.part f k l) ≤ n
  fld_1917 : ∀ f k l, ν.size (t.fld_1917 f k l) ≤ n

variable {ν} {m n : ℕ}

theorem AuxNs3029.AuxNs5898.mono {κ : Type} {L : AuxNs3029 κ R} (h : L.AuxNs5898 ν m) (hm : m ≤ n) : L.AuxNs5898 ν n :=
  ⟨h.aux_sym_4716.trans hm, h.poly.trans hm, h.centre.trans hm, h.radius.trans hm, h.aux_sym_8676.trans hm,
    h.denom.trans hm, fun c => (h.num c).trans hm, fun c => (h.weight c).trans hm⟩

theorem AuxNs1363.AuxNs5898.mono {κ : Type} {N : ℕ} {t : AuxNs1363 κ N R} (h : t.AuxNs5898 ν m) (hm : m ≤ n) :
    t.AuxNs5898 ν n :=
  ⟨fun c => (h.eqn c).trans hm, fun γ => (h.trace γ).trans hm⟩

theorem AuxNs1848.AuxNs5898.mono {t : AuxNs1848 s R} (h : t.AuxNs5898 ν m) (hm : m ≤ n) : t.AuxNs5898 ν n :=
  ⟨fun l => (h.core l).trans hm, fun l => (h.branch l).trans hm, fun k a c => (h.left k a c).trans hm,
    h.U.trans hm, h.aux_sym_7085.trans hm, h.q.trans hm, h.aux_sym_4614.trans hm, fun η => (h.aux_sym_9082 η).trans hm,
    fun η => (h.denom η).trans hm, fun η => (h.fld_1956 η).trans hm, fun η => (h.fld_462 η).trans hm⟩

theorem aux_sym_10522.AuxNs5898.mono {t : aux_sym_10522 s φ R} (h : t.AuxNs5898 ν m) (hm : m ≤ n) : t.AuxNs5898 ν n :=
  ⟨fun f c => (h.scale f c).trans hm, fun f η => (h.table f η).mono hm⟩

theorem AuxNs484.AuxNs5898.mono {P : AuxNs484 R} (h : P.AuxNs5898 ν m) (hm : m ≤ n) : P.AuxNs5898 ν n :=
  ⟨h.num.trans hm, h.den.trans hm, h.fld_2484.trans hm, h.fld_918.trans hm, h.poly.trans hm,
    h.fld_1584.trans hm, h.fld_462.trans hm, h.inverse.trans hm, h.eqn.trans hm, h.lcInv.trans hm⟩

theorem AuxNs1784.AuxNs5898.mono {t : AuxNs1784 s φ R} (h : t.AuxNs5898 ν m) (hm : m ≤ n) : t.AuxNs5898 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f a => (h.quotient f a).trans hm, fun f a => (h.matrix f a).trans hm⟩

theorem AuxNs4206.AuxNs5898.mono {t : AuxNs4206 s ψ φ R} (h : t.AuxNs5898 ν m) (hm : m ≤ n) : t.AuxNs5898 ν n :=
  ⟨h.base.mono hm, h.classes.mono hm, fun f => (h.pair f).mono hm, fun f k l => (h.part f k l).trans hm,
    fun f k l => (h.fld_1917 f k l).trans hm⟩

end aux_sym_5167.aux_sym_3096
