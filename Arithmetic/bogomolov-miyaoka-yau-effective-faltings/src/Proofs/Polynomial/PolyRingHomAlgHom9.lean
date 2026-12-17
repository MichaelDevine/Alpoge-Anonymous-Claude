import Mathlib

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4821

open Filter Polynomial

abbrev filterDef_2 (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def ringHomDef_63 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : filterDef_2 A →+* filterDef_2 B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : filterDef_2 (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : filterDef_2 B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : filterDef_2 B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : filterDef_2 B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : filterDef_2 B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem eq_of_ring_hom_lem_176 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    ringHomDef_63 φ (a : filterDef_2 A) = ((fun n => φ n (a n) : ℕ → B) : filterDef_2 B) := rfl

def aux_decl_431 (A : Type) [Semiring A] : A →+* filterDef_2 A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem aux_eq_lem_11 [Semiring A] (a : A) : aux_decl_431 A a = ((fun _ => a : ℕ → A) : filterDef_2 A) := rfl

theorem injective_of_ring_hom_lem [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (ringHomDef_63 φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [eq_of_ring_hom_lem_176, eq_of_ring_hom_lem_176, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem aux_eq_lem_4677 {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : filterDef_2 F) = (a : filterDef_2 F) / b := rfl

theorem aux_eq_lem_6750 {a b : ℕ → A} (h : (a : filterDef_2 A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def polyRingHomEvalDef_7 (A : Type) [CommSemiring A] : (filterDef_2 A)[X] →+* filterDef_2 A[X] :=
  eval₂RingHom (ringHomDef_63 fun _ => C) (aux_decl_431 _ X)

theorem poly_coeff_eq_lem_5 [CommSemiring A] (p : (filterDef_2 A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (polyRingHomEvalDef_7 A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (polyRingHomEvalDef_7 A p) (polyRingHomEvalDef_7 A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : filterDef_2 A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [polyRingHomEvalDef_7, coe_eval₂RingHom, eval₂_monomial, eq_of_ring_hom_lem_176, aux_eq_lem_11, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : filterDef_2 A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : filterDef_2 A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem aux_injective_lem_372 [CommRing A] : Function.Injective (polyRingHomEvalDef_7 A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← poly_coeff_eq_lem_5, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : filterDef_2 A)) (funext fun _ => Polynomial.coeff_zero k)

theorem ring_hom_alg_hom_injective_lem {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (ringHomDef_63 fun _ => algebraMap Ω F) (t : filterDef_2 F)) := by
  have he : eval₂RingHom (ringHomDef_63 fun _ => algebraMap Ω F) (t : filterDef_2 F) =
      (ringHomDef_63 fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (polyRingHomEvalDef_7 Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [polyRingHomEvalDef_7, eq_of_ring_hom_lem_176]
    · simp [polyRingHomEvalDef_7, aux_eq_lem_11, eq_of_ring_hom_lem_176]
  rw [he]
  refine (injective_of_ring_hom_lem _ fun n => ?_).comp aux_injective_lem_372
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4821
