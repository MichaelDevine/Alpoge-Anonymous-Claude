import Mathlib

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818

open Filter Polynomial

abbrev TensorLiouvilleStruct8 (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def tensorLiouvilleDef_100 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : TensorLiouvilleStruct8 A →+* TensorLiouvilleStruct8 B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : TensorLiouvilleStruct8 (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : TensorLiouvilleStruct8 B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : TensorLiouvilleStruct8 B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : TensorLiouvilleStruct8 B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : TensorLiouvilleStruct8 B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem tensor_liouville_eq_lem_334 [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    tensorLiouvilleDef_100 φ (a : TensorLiouvilleStruct8 A) = ((fun n => φ n (a n) : ℕ → B) : TensorLiouvilleStruct8 B) := rfl

def prod_eq_lem_8 (A : Type) [Semiring A] : A →+* TensorLiouvilleStruct8 A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem inj_eq_lem [Semiring A] (a : A) : prod_eq_lem_8 A a = ((fun _ => a : ℕ → A) : TensorLiouvilleStruct8 A) := rfl

theorem inj_prop_lem_50 [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (tensorLiouvilleDef_100 φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [tensor_liouville_eq_lem_334, tensor_liouville_eq_lem_334, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem tensor_liouville_eq_lem_264 {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : TensorLiouvilleStruct8 F) = (a : TensorLiouvilleStruct8 F) / b := rfl

theorem abs_eq_lem_642 {a b : ℕ → A} (h : (a : TensorLiouvilleStruct8 A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def coeffDef_96 (A : Type) [CommSemiring A] : (TensorLiouvilleStruct8 A)[X] →+* TensorLiouvilleStruct8 A[X] :=
  eval₂RingHom (tensorLiouvilleDef_100 fun _ => C) (prod_eq_lem_8 _ X)

theorem coeff_eq_lem_270 [CommSemiring A] (p : (TensorLiouvilleStruct8 A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (coeffDef_96 A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (coeffDef_96 A p) (coeffDef_96 A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : TensorLiouvilleStruct8 A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [coeffDef_96, coe_eval₂RingHom, eval₂_monomial, tensor_liouville_eq_lem_334, inj_eq_lem, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : TensorLiouvilleStruct8 A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : TensorLiouvilleStruct8 A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem poly_inj_coeff_eq_lem_2 [CommRing A] : Function.Injective (coeffDef_96 A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← coeff_eq_lem_270, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : TensorLiouvilleStruct8 A)) (funext fun _ => Polynomial.coeff_zero k)

theorem inj_eq_lem_540 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (tensorLiouvilleDef_100 fun _ => algebraMap Ω F) (t : TensorLiouvilleStruct8 F)) := by
  have he : eval₂RingHom (tensorLiouvilleDef_100 fun _ => algebraMap Ω F) (t : TensorLiouvilleStruct8 F) =
      (tensorLiouvilleDef_100 fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (coeffDef_96 Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [coeffDef_96, tensor_liouville_eq_lem_334]
    · simp [coeffDef_96, inj_eq_lem, tensor_liouville_eq_lem_334]
  rw [he]
  refine (inj_prop_lem_50 _ fun n => ?_).comp poly_inj_coeff_eq_lem_2
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818
