import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff3

set_option autoImplicit false
namespace aux_sym_7646.B
open MvPolynomial
theorem aux_lem_26384 : AlgHomStruct → AuxNs4333 := by
  intro o N n d K R _ _ _ _ O π I x aux_sym_3308 ir m aux_sym_10448 aux_sym_5926
  obtain ⟨-, -, p0, ord⟩ := o.order N n d 0 0 K O I aux_sym_3308 m aux_sym_10448 π ir
  obtain ⟨ev, aux_sym_398⟩ : ∃ ev : aux_sym_123 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f := ⟨(aeval x : aux_sym_123 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have aux_sym_4936 : ∀ i, ev (X i) = x i := fun i => by rw [← aux_sym_398, map_X, aeval_X]
  have aux_sym_2158 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← aux_sym_398, map_C, aeval_C]
    rfl
  have aux_sym_5952 : ∀ f k, f.IsHomogeneous k → (f ∈ I.comap (map O.subtype) ↔ ev f = 0) := fun f k h => aux_sym_398 f ▸ aux_sym_5926.1 _ k (h.map _)
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.aux_sym_8186 N n O _).2 aux_sym_10448).2.2 inferInstance)⟩
  obtain ⟨V, v1, v2, v3, aux_sym_5719⟩ := aux_sym_1183.aux_sym_3533 ev p0 (fun f k h z => (o.sat N O _).1 (Ideal.mem_sup_left ((aux_sym_5952 f k h).2 z))) (aux_sym_2158 π)
    ((map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z)) ((o.sat N O _).1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))) (ord l).1 (fun f k h z => by
      obtain ⟨a, e, f₀, b, c, q⟩ := (ord l).2 f k (mt (aux_sym_5952 f k h).1 z) h
      have := (aux_sym_5952 _ (e + k) (((isHomogeneous_X_pow l e).mul h).sub (map_pow (C : O →+* aux_sym_123 N O) π a ▸ b.C_mul _))).1 q
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aux_sym_2158, sub_eq_zero] at this
      exact ⟨a, e, f₀, b, c, this⟩) (aux_sym_1183.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [aux_sym_2158, aux_sym_2158]; exact map_div₀ _ _ _⟩) (by simp only [aux_sym_4936]; exact aux_sym_5926.2))
  refine ⟨V, v1, v2, fun f k i h => ?_, by simp only [aux_sym_398]; exact aux_sym_5719⟩
  rw [aux_sym_398, ← aux_sym_4936, ← map_pow]
  exact v3 f _ k h (isHomogeneous_X_pow i k) fun c => (ord i).1 (p0.mem_of_pow_mem k c)
end aux_sym_7646.B
