import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff3
import Proofs.MvPolynomial.MvpolyIdealLocalRingIff

set_option autoImplicit false
namespace aux_sym_7646.D
open MvPolynomial
theorem aux_lem_20921 : AuxStruct94 → auxDef_193 → auxDef_5131 := by
  intro o aux_sym_1771 N n d a b K _ _ O I m aux_sym_10448 R _ _ x aux_sym_5926
  obtain ⟨-, p0, aux_sym_10766, e, cn⟩ := aux_sym_1771 N n d a b K O I m aux_sym_10448
  obtain ⟨ev, aux_sym_398⟩ : ∃ ev : aux_sym_123 N O →+* R, ∀ f, aeval x (map O.subtype f) = ev f :=
    ⟨(aeval x : aux_sym_123 N K →ₐ[K] R).toRingHom.comp (map O.subtype), fun _ => rfl⟩
  have aux_sym_4936 : ∀ i, ev (X i) = x i := fun i => by rw [← aux_sym_398, map_X, aeval_X]
  have aux_sym_2158 : ∀ c : O, ev (C c) = algebraMap K R c := fun c => by
    rw [← aux_sym_398, map_C, aeval_C]
    rfl
  have h0 : ∀ (f : aux_sym_123 N O) k, f.IsHomogeneous k → ev f = 0 → f ∈ aux_sym_2069 (I.comap (map O.subtype)) := fun f k h z =>
    (o.sat N _ _).1 (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 ((aux_sym_5926.1 _ k (h.map _)).2 ((aux_sym_398 f).trans z))))
  have l : Fin N := ⟨0, lt_of_lt_of_le n.succ_pos (((o.aux_sym_8186 N n O _).2 aux_sym_10448).2.2 inferInstance)⟩
  have x0 : ev (X l) ^ e ≠ 0 := pow_ne_zero e (mt (h0 _ 1 (isHomogeneous_X _ l)) (aux_sym_10766 l))
  obtain ⟨V, v1, v2, v3⟩ := AuxNs475.aux_sym_3533 ev aux_sym_2158 p0 h0 (fun c h => Ideal.mem_comap.2 (by
      rw [map_C, (IsLocalRing.residue_eq_zero_iff c).2 h, C_0]
      exact zero_mem _)) (B.aux_sym_1183.aux_sym_7444 ev p0 h0) x0 (e := e) (fun f k h z => by
      have q := ((isHomogeneous_X_pow l e).mul h).map O.subtype
      obtain ⟨c, f₀, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := cn _ _ (Nat.le_add_right e k) q fun t => mul_ne_zero x0 z (by
        rw [← map_pow, ← map_mul, ← aux_sym_398]
        exact (aux_sym_5926.1 _ _ q).1 t)
      have := (aux_sym_5926.1 _ _ (q.sub ((aux_sym_8407.map _).C_mul c))).1 aux_sym_5404
      rw [map_sub, aux_sym_398, map_mul ev, map_pow, map_mul, aeval_C, aux_sym_398, sub_eq_zero] at this
      exact ⟨c, f₀, aux_sym_8407, aux_sym_6691, this⟩) (B.aux_sym_1183.all ev (K := K) (fun c => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective O c
      exact ⟨a, b, by rw [aux_sym_2158, aux_sym_2158]; exact map_div₀ _ _ _⟩) (by simp only [aux_sym_4936]; exact aux_sym_5926.2))
  refine ⟨V, v1, fun f k i h => ?_, by simp only [aux_sym_398]; exact v3⟩
  rw [aux_sym_398, ← aux_sym_4936, ← map_pow]
  exact v2 f _ k h (isHomogeneous_X_pow i k) fun c => aux_sym_10766 i (p0.mem_of_pow_mem k c)
end aux_sym_7646.D
