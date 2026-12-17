import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldValuationMvpolyLe3
import Proofs.NumberField.NumberFieldMvpolyFinrankLe11
import Proofs.NumberField.NumberFieldValuationMatrixEq3

set_option autoImplicit false
namespace aux_sym_7646.E
open MvPolynomial NumberField aux_sym_4033 aux_sym_4033.aux_sym_7037

theorem NumberFieldMvpolyNs32.dim {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (MvPolynomial (Fin N) K)} (h : AuxNs6188 n d a b I) : n + 1 ≤ N := by
  obtain ⟨P, pp, hP, lin⟩ := h.integral K (RingHom.id K)
  obtain ⟨e, γ, -, c⟩ := h.canonical
  let ψ : MvPolynomial (Fin N) K →+* P.ResidueField := algebraMap _ _
  have ker : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => Ideal.algebraMap_residueField_eq_zero
  obtain ⟨w, -, li, -⟩ := c P.ResidueField (ψ.comp C) (fun i => ψ (X i))
    (fun z => pp.ne_top ((Ideal.eq_top_iff_one _).2 ((hP 1).2 fun l => (X_ne_zero l (lin _ ((ker _).1 (congrFun z l)) (isHomogeneous_X K l))).elim))) fun f m => by
      have := Ideal.mem_map_of_mem (map (RingHom.id K)) m
      rw [map_id] at this
      rw [← map_mvPolynomial_eq_eval₂]
      exact (ker f).2 ((hP f).2 fun l => ⟨0, by rwa [pow_zero, one_mul]⟩)
  simpa using li.fintype_card_le_finrank

theorem aux_mono_lem_126 : AuxStruct3 → AuxStruct338 → finrankIdealFinsetDef → ∀ ok, (∀ b r, Monotone (ok b r)) → finrankCoeffDef_2 ok → numberFieldFinrankIdealDef_31 ok := by
  intro o aux_sym_8995 ⟨cg, aux_sym_9338, h₁⟩ ok aux_sym_1403 ⟨cm, km, h₂⟩
  have B := o.toAuxStruct206
  have aux_sym_8265 := o.fld_484
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((aux_sym_8995.fld_1204 f g).2 h h').1
  obtain ⟨τ, h_step_11866, hτ⟩ : ∃ τ : ℕ → ℕ, Computable τ ∧ ∀ σ, τ σ = (σ + 1) ^ σ + (σ + σ) :=
    ⟨_, ad ((aux_sym_8995.fld_1204 _ _).2 Computable.succ Computable.id).2.2.1 (ad Computable.id Computable.id), fun _ => rfl⟩
  refine ⟨fun σ => cm (τ σ) + cm (τ σ) + (cg (τ σ) + cg (τ σ)) + 4, ad (ad (ad (km.comp h_step_11866) (km.comp h_step_11866)) (ad (aux_sym_9338.comp h_step_11866) (aux_sym_9338.comp h_step_11866))) (.const 4),
    fun σ N n d a b K _ _ S I hσ a0 k h ln aux_sym_8744 => ?_⟩
  obtain ⟨P0, D1, aux_sym_6360⟩ := AuxNs6148.aux_sym_2804 S
  have h_step_43083 := add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.2 P0))) (Real.log_nonneg D1)
  rw [aux_sym_4033.AuxNs954.aux_decl_449, ← aux_sym_6360]
  rcases o.aux_sym_7134 N n d a b K I a0 h ln with z | ⟨s, hs, F, aux_sym_6713, rfl⟩
  · refine ⟨1, {g | g ∈ I ∧ g.IsHomogeneous d}, by rw [(B.move N K I 1).1]; exact h.cut, fun f hf => ⟨hf.2, fun α => ?_⟩⟩
    obtain rfl : f = 0 := z.le hf.1
    exact Height.logHeight₁_zero.trans_le (mul_nonneg (by positivity) h_step_43083)
  have s1 : _ ≤ (σ + 1) ^ σ := (aux_sym_8256.aux_lem_451 N d).trans ((Nat.pow_le_pow_left (show d + 1 ≤ σ + 1 by omega) N).trans (Nat.pow_le_pow_right σ.succ_pos (show N ≤ σ by omega)))
  have s2 := NumberFieldMvpolyNs32.dim h
  have aux_sym_7098 := hτ σ
  have le : s + N + n + d + a + b ≤ τ σ := by omega
  obtain ⟨u, g, t, t0, ht, fl⟩ := h₁ _ s N n d a b K F le a0 aux_sym_6713 S h aux_sym_8744
  obtain ⟨g1, e1⟩ := ((aux_sym_8265 s N n d a b K F).1 aux_sym_6713).1 g
  obtain ⟨g2, e2⟩ := ((aux_sym_8265 s N n d a b K _).1 g1).2.1 u
  obtain ⟨g', hg⟩ := h₂ _ s N n d a b K _ le a0 g2 (aux_sym_1403 _ _ (show σ ≤ τ σ by omega) k) _ (mul_pos t0 P0) fl
  obtain ⟨aux_sym_8244, aux_sym_7858⟩ := ((aux_sym_8265 s N n d a b K _).1 g2).1 g'
  rw [e2, e1, (B.move N K _ g).2.2.1] at aux_sym_7858
  obtain ⟨e, -, he⟩ := (B.aux_sym_6351 s N d).1
  refine ⟨g * g', Set.range (aux_sym_6351 d (aux_sym_6299 g'.val (C (u : K) * aux_sym_6299 g.val F))), fun f => by rw [← aux_sym_7858]; exact Iff.rfl, ?_⟩
  rintro _ ⟨β, rfl⟩
  refine ⟨aux_sym_8244.nice.1.1 β, fun α => ?_⟩
  have r1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨H, H1, nb, H2⟩ := aux_sym_7054.aux_sym_373 aux_sym_8995.aux_sym_9467 (cm (τ σ)) r1 D1 t0 one_pos P0 ht (Nat.cast_one.trans_le (D1.trans (aux_sym_8995.aux_sym_9467 _ 0 _ 0 0 _ 0 r1 D1).1))
  rw [mul_one] at nb
  have := ((o.fld_2969 K _).2.1 _ H1 ⟨(hg (e β α)).1, fun ι => ((hg (e β α)).2 ι).trans nb⟩).trans H2
  rwa [← he] at this
end aux_sym_7646.E
