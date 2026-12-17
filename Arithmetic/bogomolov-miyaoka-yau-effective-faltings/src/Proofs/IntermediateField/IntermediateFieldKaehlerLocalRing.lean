import Proofs.Scheme.SchemeIntermediateFieldDerivationEq2

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs6399

theorem aux_lem_23510 {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : AuxNs2477 U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end AuxNs6399
open AuxNs6399

theorem aux_lem_28218 (_h : AuxStruct40) : AuxStruct27 := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := aux_lem_310 S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (aux_sym_8186 Φ.toAuxStruct323).2.1
  have ne := aux_ne_zero_lem_300 co
  have : ∀ y, ∃ w, aux_sym_234 S.q ⤳ y → w ≠ 0 ∧ algHomDef_4 S.q (e₀ * (Φ.aux_decl_95 y / Φ.aux_decl_95 (aux_sym_234 S.q))⁻¹) w := fun y => by
    by_cases h : aux_sym_234 S.q ⤳ y
    · have u := aux_lem_133 u₀ (aux_lem_15727 (aux_lem_122 co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(aux_iff_lem_6 hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, aux_sym_783⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (aux_iff_lem_6 (ha i₀)).2 (aux_sym_9398 h us)
  have aux_sym_3389 := (aux_iff_lem_6 (hb j₀)).2 (aux_sym_9398 h aux_sym_783)
  have key : ∀ f e f' e', Φ.AuxNs215 (Φ.aux_decl_95 y) f e → algHomDef_4 S.q f f' → algHomDef_4 S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.aux_decl_95 y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have aux_sym_6643 := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ aux_sym_6643)]
    ring
  have aux_sym_6713 : d t / w y ≠ 0 := fun z => S.fld_1149 (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right aux_sym_3389)
  have t0 : d t ≠ 0 := fun z => aux_sym_6713 (by rw [z, zero_div])
  refine ⟨aux_sym_6713, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.aux_decl_95 y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.aux_decl_95 y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (aux_sym_234 S.q)
    convert mul (hw z h').2 (aux_decl_130 (hw y h).2 aux_sym_6643) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.fld_781
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, aux_sym_783.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have aux_sym_9440 := fun i => aux_lem_40 (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have aux_sym_9404 := fun j => aux_lem_40 (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact aux_lem_23510 aux_sym_6713 k₁ aux_sym_9440 aux_sym_9404 (aux_lem_319 a0 (aux_sym_9440 _) (aux_lem_40 (m _ (.inl rfl)) (aux_decl_130 (ha _) a0)))
      (aux_lem_319 aux_sym_3389 (aux_sym_9404 _) (aux_lem_40 (m _ (.inr (.inl rfl))) (aux_decl_130 (hb _) aux_sym_3389)))

end aux_sym_5167.AuxNs99.aux_sym_5586
