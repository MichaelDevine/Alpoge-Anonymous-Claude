import Proofs.NumberField.NumberFieldPolyRingHom4
import Proofs.NumberField.NumberFieldLocalRingRingHom

namespace AuxNs1944.AuxNs3187

open CategoryTheory AlgebraicGeometry MonObj Filter AuxNs5077 Algebra.TensorProduct
open scoped TensorProduct
variable {M : AuxStruct297} [NumberField M] {A : AuxNs4256 M} (C : AuxStruct121 A.X.hom) {C₀ : AuxStruct121 A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = aux_sym_251 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] aux_sym_4014} (h1 : aux_sym_96 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M aux_sym_4014 (ε a))
include hε h2

theorem aux_lem_22550 : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, AuxNs6464 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', aux_sym_96 C P w → aux_sym_96 C P' w' → AuxNs5183 C.x e r w w' → ∃ u, aux_sym_96 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := aux_lem_16761 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((alg_hom_norm_le_lem_7 C.x C.gen f).aux_decl_400 (AuxNs6464.all fun l => alg_hom_norm_le_lem_7 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657 => ?_⟩
  have h5 := (h.1 r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
  obtain ⟨u, aux_sym_10106, h7⟩ := h4 P P' w w' aux_sym_5336 aux_sym_5555 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, aux_sym_10106, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem aux_le_lem_7506 : AuxNs6464 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', aux_sym_96 C P w → aux_sym_96 C P' w' →
    AuxNs5183 C.x e r w w' → ∃ u, aux_sym_96 C₀ (P / P') u ∧ AuxNs5183 C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := aux_lem_22550 C hε h2
  refine (h3.aux_decl_400 ((AuxNs6464.all fun l => alg_hom_norm_le_lem_7 C.x C.gen (H l)).aux_decl_400
    (AuxNs6464.all fun l => alg_hom_norm_le_lem_8 (ε (C₀.x l))))).mono fun p _ e h r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 aux_sym_3657
  obtain ⟨u', aux_sym_10106, h7⟩ := h.1 r aux_sym_6612 r1 P P w w aux_sym_5336 aux_sym_5336 (aux_sym_3657.aux_sym_169 aux_sym_6612)
  obtain rfl := h1.aux_lem_392 (div_self' P ▸ aux_sym_10106)
  have h_step_21241 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have aux_sym_9236 := (h.2.1 l r aux_sym_6612 _ _ _ _ (aux_sym_3657.aux_sym_169 aux_sym_6612) aux_sym_3657.symm).2.1
    have aux_sym_4183 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [norm_eq_lem_41 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, aux_sym_4183,
      _root_.mul_one] at aux_sym_9236
  have h_step_256 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using aux_sym_266 ((h_step_21241 l).trans r1.le) (h_step_256 l), h_step_256, h_step_21241⟩

omit C in
theorem norm_le_lem_83 : AuxNs6464 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, aux_sym_96 C₀ P w →
    aux_sym_96 C₀ P' w' → aux_sym_96 C₀ (P / P') u → AuxNs5183 C₀.x e r w o → AuxNs5183 C₀.x e r w' o →
    AuxNs5183 C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := aux_lem_22550 C₀ hε h2
  refine (h3.aux_decl_400 (AuxNs6464.all fun l => alg_hom_norm_le_lem_7 C₀.x C₀.gen (H l))).mono
    fun p _ e h r aux_sym_6612 r1 P P' w w' u aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183 aux_sym_7150 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r aux_sym_6612 r1 P P' w w' aux_sym_5336 aux_sym_5555 (aux_sym_9236.trans aux_sym_4183.symm)
  obtain ⟨_, aux_sym_8407, aux_sym_6691⟩ := h.1 r aux_sym_6612 r1 P 1 w o aux_sym_5336 h1 aux_sym_9236
  obtain ⟨_, c1, c2⟩ := h.1 r aux_sym_6612 r1 P' 1 w' o aux_sym_5555 h1 aux_sym_4183
  obtain ⟨_, d1, d2⟩ := h.1 r aux_sym_6612 r1 P' P' w' w' aux_sym_5555 aux_sym_5555 (aux_sym_4183.aux_sym_169 aux_sym_6612)
  obtain rfl := aux_sym_3657.aux_lem_392 a1
  obtain rfl := aux_sym_5336.aux_lem_392 (div_one P ▸ aux_sym_8407)
  obtain rfl := aux_sym_5555.aux_lem_392 (div_one P' ▸ c1)
  obtain rfl := h1.aux_lem_392 (div_self' P' ▸ d1)
  have s1 := (h.2 l r aux_sym_6612 _ _ _ _ aux_sym_9236 aux_sym_4183).2.2
  have s2 := (h.2 l r aux_sym_6612 _ _ _ _ aux_sym_4183 aux_sym_4183).2.2
  convert aux_lem_490 (aux_sym_266 (aux_lem_490 (aux_lem_490 s1 s2) (mul_le' (aux_sym_7150.sub l) (a2 l).1))
    (mul_le' (aux_sym_9236.sub l) (aux_sym_6691 l).1)) (mul_le' (aux_sym_4183.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (aux_sym_6691 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem coprime_lt_lem_3 : AuxNs6464 fun p _ e => ∀ Q u, aux_sym_96 C₀ Q u → ∀ r < 1, AuxNs5183 C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((aux_le_lem_7506 C₀ hε h1 h2).aux_decl_400 (norm_le_lem_83 hε h1 h2)).mono
    fun p hp e h Q u aux_sym_5336 r₀ r1 aux_sym_5555 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have aux_sym_6612 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (aux_sym_5555.sub l).trans_lt r1
  have aux_sym_3657 : AuxNs5183 C₀.x e r u o := ⟨aux_sym_5555.left, aux_sym_5555.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, aux_sym_96 C₀ (Q⁻¹ ^ n) v ∧ AuxNs5183 C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, aux_sym_3657.symm.aux_sym_169 aux_sym_6612, fun l => by simpa using mul_nonneg aux_sym_6612 aux_sym_6612⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', aux_sym_8407, aux_sym_6691⟩ := h.1 r aux_sym_6612 r2 _ _ _ _ a1 aux_sym_5336 (a2.trans aux_sym_3657.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], aux_sym_6691, fun l => ?_⟩
      convert aux_sym_266 (h.2 r aux_sym_6612 r2 _ _ _ _ _ a1 aux_sym_5336 aux_sym_8407 a2 aux_sym_3657 aux_sym_6691 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.aux_lem_392 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (norm_iff_lem_26.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg aux_sym_6612 aux_sym_6612)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact aux_sym_5336.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ aux_sym_3657.sub l)))

omit C hε h1 h2 in
theorem aux_sym_8922 : numberFieldRingHomAlgHomDef_25 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := aux_lem_15981 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := ring_hom_eq_lem_93 C hC
  obtain ⟨o, h1, h2⟩ := aux_lem_21447 hε
  obtain ⟨m, hm⟩ := ((alg_hom_norm_le_lem_5 C hC).aux_decl_400 ((AuxNs6464.all fun j => aux_le_lem_7506 (C j) hε h1 h2).aux_decl_400
    (coprime_lt_lem_3 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := aux_sym_5336 P
  obtain ⟨w', aux_sym_8407, aux_sym_6691⟩ := a1.aux_sym_47 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [aux_sym_6691] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := aux_sym_5555 j _ (norm_nonneg _) c2 _ _ _ _ aux_sym_8407 a1
    ⟨fun l => by simpa using aux_sym_266 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (SchemeRingHomNs.aux_iff_lem_1669 ⟨ψ, hψ⟩).2 (div_eq_one.1 (aux_sym_3657 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end AuxNs1944.AuxNs3187
