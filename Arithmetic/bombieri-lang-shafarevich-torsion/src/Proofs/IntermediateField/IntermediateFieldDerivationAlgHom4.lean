import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.Derivation.DerivationMvpolyPolyEqZero3

set_option autoImplicit false
namespace aux_sym_9017.aux_sym_7871
open IntermediateField AuxNs5267.aux_sym_2504.J

theorem aux_decl_95 (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) : aux_sym_9017.auxDef_13449 := by
  intro k L _ _ _ _ fg σ _ _ z D hz O i π D' aux_sym_6589 hπ hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hO, -, -, up, -⟩ := aux_sym_1466 k L fg σ O z i aux_sym_6589
  have keep : ∀ a, ∀ x ∈ O, D' a x ∈ O := by
    intro a x hx
    refine aux_sym_1508 k L fg σ O _ i ((D' a).restrictScalars ℤ) (up π hπ) (by rwa [Function.update_self]) ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩) _
    · show D' a (algebraMap k L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O
    · show D' a (Function.update z i π b) ∈ O
      rw [hD.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O
  obtain ⟨h_step_47251, h_step_31248, un⟩ := hπ
  obtain ⟨e, ε, h_step_49238, aux_sym_3994⟩ := aux_sym_111 O hO.1 h_step_31248 un (hz.tb.1.ne_zero i) aux_sym_6589.2.1
  obtain ⟨ε0, h_step_5374, h_step_21222⟩ := aux_lem_15727 O h_step_49238
  have h_step_51074 : ∀ a, D' a π = if a = i then 1 else 0 := fun a => by
    have h := hD.dual a i
    rwa [Function.update_self] at h
  have s1 : O.valuation (π * (D' i ε * ε⁻¹)) < 1 := small O h_step_31248 (mul_mem (keep i ε h_step_5374) h_step_21222)
  have h_step_43465 : D' i (z i) = (((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹)) * ε * π ^ e := by
    rw [aux_sym_3994, of_derivation_lem_202, h_step_51074, if_pos rfl]
    field_simp
  refine ⟨⟨e + 1, e.succ_pos, ?_⟩, fun S _ _ φ w Δ lo hc hw hΔ j f => ?_⟩
  · have e1 : aux_sym_7980 D' z = D' i (z i) := det_eq_of_matrix_lem_9 _ i fun a b c => by
      have h := hD.dual a b
      rwa [Function.update_of_ne c] at h
    have e2 : aux_sym_7980 D' z * π / z i - ((e + 1 : ℕ) : L) = π * (D' i ε * ε⁻¹) := by
      rw [e1, h_step_43465, aux_sym_3994]
      field_simp
      ring
    rw [e2]
    exact s1
  · have := hD.tb.isAlgebraic_field
    have ch : ∀ x, D j.1 x = D' j.1 x + D j.1 π * D' i x := by
      intro x
      have h1 : ∀ b, D j.1 (Function.update z i π b) = (if j.1 = b then 1 else 0) + if b = i then D j.1 π else 0 := by
        intro b
        by_cases c : b = i
        · rw [c, Function.update_self, if_neg j.2, if_pos rfl, zero_add]
        · rw [Function.update_of_ne c, hz.dual, if_neg c, add_zero]
      have h2 : D j.1 x = ∑ b, D j.1 (Function.update z i π b) * D' b x :=
        aux_decl_49 (du := hD.dual) (j := AlgHom.id k L) (D j.1) x
      rw [h2]
      simp [h1, add_mul, Finset.sum_add_distrib]
    have v1 : O.valuation ((e + 1 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap k L)]
      exact alg_hom_eq_lem_71 O hO.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)
    obtain ⟨aux_sym_5940, -, h_step_35128⟩ := aux_lem_15727 O ((O.valuation.map_add_eq_of_lt_left (s1.trans_eq v1.symm)).trans v1)
    have h3 := ch (z i)
    rw [hz.dual, if_neg j.2, h_step_43465] at h3
    generalize ((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹) = η at h3 aux_sym_5940 h_step_35128
    rw [aux_sym_3994, of_derivation_lem_202, h_step_51074, if_neg j.2] at h3
    have h4 : D j.1 π = π * (-D' j.1 ε * ε⁻¹ * η⁻¹) := by
      have h5 : (π * D' j.1 ε + D j.1 π * η * ε) * π ^ e = 0 := by linear_combination -h3
      have aux_sym_10106 := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero e h_step_47251)
      field_simp
      linear_combination aux_sym_10106
    have s2 : O.valuation (D j.1 π) < 1 := by
      rw [h4]
      exact small O h_step_31248 (mul_mem (mul_mem (neg_mem (keep _ ε h_step_5374)) h_step_21222) h_step_35128)
    have aux_sym_4428 : ∀ x ∈ O, D j.1 x ∈ O := fun x hx => by
      rw [ch]
      exact add_mem (keep _ x hx) (mul_mem ((O.valuation_le_one_iff _).1 s2.le) (keep _ x hx))
    refine ⟨aux_sym_4428 f f.2, aux_decl_86 O (D j.1) (Δ j) φ lo aux_sym_4428 h_step_31248 un s2 (fun j => z j.1) w hΔ.tb hc hw (fun b => ?_) f⟩
    rw [hz.dual, hΔ.dual]
    by_cases c : j = b
    · exact Or.inr ⟨if_pos (congrArg Subtype.val c), if_pos c⟩
    · exact Or.inl ⟨if_neg fun h => c (Subtype.ext h), if_neg c⟩

end aux_sym_9017.aux_sym_7871
