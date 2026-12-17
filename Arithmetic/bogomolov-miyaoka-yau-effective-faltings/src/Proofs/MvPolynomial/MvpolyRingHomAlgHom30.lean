module
public import Proofs.MvPolynomial.MvpolyAlgHomAeval3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328

abbrev AuxNs73 (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def cardDef_61 (r t : ℕ) : ℕ := Fintype.card (AuxNs73 r t) - 1

theorem card_eq_lem_27 (r t : ℕ) : Fintype.card (AuxNs73 r t) = cardDef_61 r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (cardDef_61 r t + 1) ≃ AuxNs73 r t :=
  (Fintype.equivFinOfCardEq (card_eq_lem_27 r t)).symm

def aux_sym_10923 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem aux_eq_lem_12209 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : aux_sym_10923 u none = 1 := rfl

theorem eq_of_option_lem_34 {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    aux_sym_10923 (u * s) ε = aux_sym_10923 u ε * aux_sym_10923 s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [aux_sym_10923, mul_comm]

theorem eq_of_ring_hom_option_lem_6 {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : aux_sym_10923 (fun j => Units.map (f : R →* S) (u j)) ε = f (aux_sym_10923 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [aux_sym_10923]

theorem of_option_lem_54 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (aux_sym_10923 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [aux_sym_10923]

variable {T : AuxNs3260 ρ} {t : ℕ}

structure AuxNs260 (E : AuxNs3328 T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.aux_sym_3628 R
  fld_2431 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.aux_sym_6738 (E.proj (sec b R x)) b x.1
  fld_2428 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  mvpoly_fld_6 : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  fld_98 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.aux_sym_3628 R) x, T.aux_sym_6738 Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  fld_179 : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.aux_sym_3628 R) (x x' : Fin (r + 1) → R)
    (hx : T.aux_sym_6738 Q b x) (hx' : T.aux_sym_6738 Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.aux_sym_4737 hx⟩ - sec b' R ⟨x', T.aux_sym_4737 hx'⟩ = E.aux_sym_2624 (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * aux_sym_10923 s ε
  fld_1875 : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.aux_sym_3628 L) x, T.aux_sym_6738 Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : AuxNs3328 T t}

def AuxNs260.aux_sym_313 (D : E.AuxNs260) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (cardDef_61 r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * aux_sym_10923 u (index r t c).2.2

end AuxNs3328
end AuxNs3019.AuxNs3294
