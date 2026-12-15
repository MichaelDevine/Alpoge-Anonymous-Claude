module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CoreArithmeticNs2052
open PlacedTensorLiouville AnalyticZeroFree.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_zmod_eq_of_prime_lem {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* PrimeZmodPrimeStruct P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : convexMeasureDef_696 D N) :
    ι (core_arithmetic_iff_lem_206 b x) = ∑ c, ZMod.castHom hPN (PrimeZmodPrimeStruct P) (x c) * ι (b c) := by
  simp only [core_arithmetic_iff_lem_206, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem core_arithmetic_eq_of_prime_lem_38 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* PrimeZmodPrimeStruct P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : convexMeasureDef_696 D N) :
    ι (core_arithmetic_iff_lem_206 b (x + y)) = ι (core_arithmetic_iff_lem_206 b x) + ι (core_arithmetic_iff_lem_206 b y) := by
  rw [sum_zmod_eq_of_prime_lem b ι hPN, sum_zmod_eq_of_prime_lem b ι hPN, sum_zmod_eq_of_prime_lem b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem core_arithmetic_eq_of_prime_lem_100 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* PrimeZmodPrimeStruct P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : convexMeasureDef_696 D N) (t : O) :
    ι (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x t)) = ι (core_arithmetic_iff_lem_206 b x) + ι t := by
  rw [coreArithmeticDef_818, core_arithmetic_eq_of_prime_lem_38 b ι hPN]
  congr 1
  rw [sum_zmod_eq_of_prime_lem b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zmodDef_370, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem ideal_eq_of_prime_surj_lem {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* PrimeZmodPrimeStruct P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : convexMeasureDef_696 D N => Ideal.Quotient.mk (RingHom.ker ι) (core_arithmetic_iff_lem_206 b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨coreArithmeticDef_818 b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, core_arithmetic_eq_of_prime_lem_100 b ι hPN, sub_eq_zero]
  simp [core_arithmetic_iff_lem_206]

theorem IdealPrimeStruct38 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* PrimeZmodPrimeStruct P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : convexMeasureDef_696 D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (core_arithmetic_iff_lem_206 b x) := by
  classical
  let f : convexMeasureDef_696 D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (core_arithmetic_iff_lem_206 b x)
      map_zero' := by simp [core_arithmetic_iff_lem_206]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (core_arithmetic_iff_lem_206 b (x + y)) = Ideal.Quotient.mk _ (core_arithmetic_iff_lem_206 b x) + Ideal.Quotient.mk _ (core_arithmetic_iff_lem_206 b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          core_arithmetic_eq_of_prime_lem_38 b ι hPN, sub_self] }
  have hf : Function.Surjective f := ideal_eq_of_prime_surj_lem b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end AnalyticZeroFree.Field.CoreArithmeticNs2052
