module
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.IdealRingHomNs
open aux_sym_4249 aux_sym_9833.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem zmod_sum_eq_of_ring_hom_lem_2 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* aux_sym_7243 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : aux_sym_8728 D N) :
    ι (aux_sym_1850 b x) = ∑ c, ZMod.castHom hPN (aux_sym_7243 P) (x c) * ι (b c) := by
  simp only [aux_sym_1850, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem eq_of_ring_hom_lem_150 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* aux_sym_7243 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : aux_sym_8728 D N) :
    ι (aux_sym_1850 b (x + y)) = ι (aux_sym_1850 b x) + ι (aux_sym_1850 b y) := by
  rw [zmod_sum_eq_of_ring_hom_lem_2 b ι hPN, zmod_sum_eq_of_ring_hom_lem_2 b ι hPN, zmod_sum_eq_of_ring_hom_lem_2 b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem eq_of_ring_hom_lem_356 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* aux_sym_7243 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : aux_sym_8728 D N) (t : O) :
    ι (aux_sym_1850 b (auxDef_3892 b x t)) = ι (aux_sym_1850 b x) + ι t := by
  rw [auxDef_3892, eq_of_ring_hom_lem_150 b ι hPN]
  congr 1
  rw [zmod_sum_eq_of_ring_hom_lem_2 b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zmodDef_268, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem ideal_ring_hom_surjective_lem {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* aux_sym_7243 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : aux_sym_8728 D N => Ideal.Quotient.mk (RingHom.ker ι) (aux_sym_1850 b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨auxDef_3892 b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (aux_sym_1850 b (auxDef_3892 b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, eq_of_ring_hom_lem_356 b ι hPN, sub_eq_zero]
  simp [aux_sym_1850]

theorem ideal_ring_hom_eq_lem_4 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* aux_sym_7243 P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : aux_sym_8728 D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (aux_sym_1850 b x) := by
  classical
  let f : aux_sym_8728 D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (aux_sym_1850 b x)
      map_zero' := by simp [aux_sym_1850]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (aux_sym_1850 b (x + y)) = Ideal.Quotient.mk _ (aux_sym_1850 b x) + Ideal.Quotient.mk _ (aux_sym_1850 b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          eq_of_ring_hom_lem_150 b ι hPN, sub_self] }
  have hf : Function.Surjective f := ideal_ring_hom_surjective_lem b ι hPN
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

end aux_sym_9833.Field.IdealRingHomNs
