module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe5

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [aux_sym_6047 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [aux_sym_6047 k'' G]

omit [aux_sym_6047 k F] [aux_sym_6047 k' E] in
theorem aux_lem_17747 (m : aux_sym_328 k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  alg_hom_iff_lem_7.2 fun ⟨a, ha⟩ => alg_hom_iff_lem_7.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_ne_zero_lem_1015 {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [aux_sym_6047 k F] [IsAlgClosed k'] [aux_sym_6047 k' E] in
theorem aux_eq_lem_537 (m : aux_sym_328 k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [aux_sym_6047 k F] [IsAlgClosed k'] [aux_sym_6047 k' E] in
theorem finrank_eq_of_subfield_lem (m : aux_sym_328 k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.aux_sym_377 := by
  rw [aux_sym_328.aux_sym_377, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem aux_lem_13791 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) : m.Over Q (m.aux_sym_81 Q) := by
  obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := aux_lem_11728 (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.aux_lem_12156 (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => alg_hom_iff_lem_7.1 (aux_lem_17747 m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.aux_lem_29087 _).1 (by rw [m.comm, Q.alg_hom_eq_zero_lem_20])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem aux_iff_lem_1612 (P : aux_sym_360 k F) : ∃ t : F, Transcendental k t ∧ ∀ R : aux_sym_360 k F, 0 < R.aux_sym_61 t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := aux_lem_10713 P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ aux_sym_2217 (n • aux_sym_283 P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : aux_sym_360 k F, 0 < R.aux_sym_61 s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (aux_iff_lem_1910 (aux_ne_zero_lem_1015 s2)).1 s1 R
    rw [← zpow_neg_one, R.aux_eq_lem_11419] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := aux_lem_5192 i 0
  rw [map_zero, sub_zero, ← R'.aux_lem_281 (aux_ne_zero_lem_1015 i)] at h
  rwa [e, ← k R' h]

theorem aux_sym_328.aux_lem_200 (m : aux_sym_328 k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := k) (F := F)
  have := aux_lem_9664 (aux_lem_17747 m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [aux_eq_lem_537, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem aux_sym_328.aux_lem_386 (m : aux_sym_328 k F k' E) : 0 < m.aux_sym_377 := have := m.aux_lem_200; finrank_pos

theorem aux_sym_328.aux_lem_22717 (n : aux_sym_328 k' E k'' G) (m : aux_sym_328 k F k' E) :
    (n.comp m).aux_sym_377 = n.aux_sym_377 * m.aux_sym_377 := by
  rw [mul_comm, aux_sym_328.aux_sym_377, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_eq_of_subfield_lem n _

theorem aux_sym_328.aux_iff_lem_962 (m : aux_sym_328 k F k' E) : m.aux_sym_377 = 1 ↔ Function.Surjective m.φ := by
  rw [aux_sym_328.aux_sym_377, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem aux_sym_328.aux_iff_lem_10 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) (P : aux_sym_360 k F) :
    m.Over Q P ↔ m.aux_sym_81 Q = P := ⟨fun h => aux_sym_360.aux_eq_lem_13716 fun f hf => (h f).1 ((aux_lem_13791 m Q f).2 hf), fun h => h ▸ aux_lem_13791 m Q⟩

theorem aux_sym_328.aux_lem_823 (m : aux_sym_328 k F k' E) {Q : aux_sym_360 k' E} {P : aux_sym_360 k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.aux_sym_81 Q = P := (aux_sym_360.aux_eq_lem_13716 fun f hf => (aux_lem_13791 m Q f).1 (h f hf)).symm

theorem aux_sym_328.aux_sym_1729 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) : 0 < m.e Q := by
  have h := (m.aux_sym_81 Q).exp_ne_zero_lem_2
  by_contra! c
  have := (aux_sym_360.aux_lem_29087 _ _).2 ((aux_lem_13791 m Q ((m.aux_sym_81 Q).u ^ (-1 : ℤ))).1 ((Q.aux_lem_29087 _).1 (by
    rw [map_zpow₀, Q.aux_eq_lem_11419]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [aux_sym_360.aux_eq_lem_11419, h.2.1] at this
  omega

theorem aux_sym_328.aux_eq_lem_12350 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) (f : F) :
    Q.aux_sym_61 (m.φ f) = m.e Q * (m.aux_sym_81 Q).aux_sym_61 f := by
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · simp [aux_sym_360.aux_sym_61]
  obtain ⟨-, u1, u0⟩ := (m.aux_sym_81 Q).exp_ne_zero_lem_2
  have z := zpow_ne_zero (-(m.aux_sym_81 Q).aux_sym_61 f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.aux_sym_61 (m.φ ((f * (m.aux_sym_81 Q).u ^ (-(m.aux_sym_81 Q).aux_sym_61 f)) ^ n)) := fun n =>
    (Q.aux_lem_29087 _).2 ((aux_lem_13791 m Q _).2 ((aux_sym_360.aux_lem_29087 _ _).1 (by
      rw [aux_sym_360.aux_eq_lem_11419, aux_sym_360.aux_lem_136 _ aux_sym_1305 z, aux_sym_360.aux_eq_lem_11419, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.aux_eq_lem_11419, map_mul, Q.aux_lem_136 ((map_ne_zero _).2 aux_sym_1305) ((map_ne_zero _).2 z),
    map_zpow₀, Q.aux_eq_lem_11419] at a b
  rw [aux_sym_328.e]
  linarith

theorem aux_iff_lem_1133 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.aux_sym_81 Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · simp
  rw [← Q.aux_lem_281 ((map_ne_zero _).2 aux_sym_1305), ← aux_sym_360.aux_lem_281 _ aux_sym_1305, m.aux_eq_lem_12350, mul_pos_iff_of_pos_left (m.aux_sym_1729 Q)]

theorem aux_sym_328.aux_lem_7174 (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.aux_sym_81 Q).ev f) := by
  rcases le_or_gt ((m.aux_sym_81 Q).1 f) 1 with h | h
  · refine Q.aux_sym_4299 ?_
    rw [← m.comm, ← map_sub, aux_iff_lem_1133]
    exact aux_sym_360.aux_lem_12156 _ h
  · rw [aux_sym_360.aux_eq_zero_lem_1553 _ h, map_zero, Q.aux_eq_zero_lem_1553 (not_le.1 fun c => h.not_ge ((aux_lem_13791 m Q f).1 c))]

theorem aux_sym_328.aux_eq_lem_2257 (n : aux_sym_328 k' E k'' G) (m : aux_sym_328 k F k' E) (Q : aux_sym_360 k'' G) :
    (n.comp m).aux_sym_81 Q = m.aux_sym_81 (n.aux_sym_81 Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.aux_sym_81 Q) := by
  have h : (n.comp m).aux_sym_81 Q = m.aux_sym_81 (n.aux_sym_81 Q) :=
    ((n.comp m).aux_iff_lem_10 _ _).1 fun f => (aux_lem_13791 n Q _).trans (aux_lem_13791 m _ f)
  exact ⟨h, by rw [aux_sym_328.e, h]; exact n.aux_eq_lem_12350 Q _⟩

theorem aux_sym_328.aux_lem_27988 (P : aux_sym_360 k F) : (1 : aux_sym_328 k F k F).aux_sym_81 P = P := aux_sym_328.aux_lem_823 _ fun _ h => h

theorem aux_sym_328.aux_surjective_lem_15 (m : aux_sym_328 k F k' E) : Function.Surjective m.aux_sym_81 := fun P => by
  obtain ⟨t, ht, h⟩ := aux_iff_lem_1612 P
  obtain ⟨Q, hQ⟩ := aux_lem_5192 (aux_lem_17747 m ht) 0
  rw [map_zero, sub_zero, aux_iff_lem_1133] at hQ
  exact ⟨Q, (h _).1 ((aux_sym_360.aux_lem_281 _ (aux_ne_zero_lem_1015 ht)).2 hQ)⟩

theorem aux_sym_328.aux_lem_16053 (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) : {Q | m.aux_sym_81 Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := aux_iff_lem_1612 P
  exact (aux_lem_573 (aux_ne_zero_lem_1015 (aux_lem_17747 m ht))).subset fun Q hQ =>
    ((aux_iff_lem_1133 m Q t).2 ((aux_sym_360.aux_lem_281 _ (aux_ne_zero_lem_1015 ht)).1 ((h _).2 hQ))).ne

theorem sum_eq_lem_379 {A : Type} [AddCommMonoid A] (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) (f : aux_sym_360 k' E → A) :
    ∑ᶠ (Q) (_ : m.aux_sym_81 Q = P), f Q = ∑ Q ∈ (m.aux_lem_16053 P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.aux_lem_16053 P)

theorem sum_eq_lem_244 (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) :
    m.pull (aux_sym_283 P) = ∑ Q ∈ (m.aux_lem_16053 P).toFinset, m.e Q • aux_sym_283 Q := by
  rw [aux_sym_328.pull, Finsupp.linearCombination_single, one_smul, sum_eq_lem_379]

open Classical in
theorem aux_eq_lem_11155 (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) (Q : aux_sym_360 k' E) :
    m.pull (aux_sym_283 P) Q = if m.aux_sym_81 Q = P then m.e Q else 0 := by
  simp [sum_eq_lem_244, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem aux_sym_328.sum_eq_lem_221 (m : aux_sym_328 k F k' E) (P : aux_sym_360 k F) :
    ∑ᶠ (Q) (_ : m.aux_sym_81 Q = P), m.e Q = m.aux_sym_377 := by
  classical
  obtain ⟨t, ht, h⟩ := aux_iff_lem_1612 P
  have p := (h P).2 rfl
  have a : (aux_sym_3308 k t)⁺ = P.aux_sym_61 t • aux_sym_283 P := Finsupp.ext fun R => by
    change (aux_sym_3308 k t R)⁺ = _
    rw [aux_eq_lem_1001, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (aux_sym_3308 k' (m.φ t))⁺ = P.aux_sym_61 t • m.pull (aux_sym_283 P) := Finsupp.ext fun Q => by
    change (aux_sym_3308 k' (m.φ t) Q)⁺ = _
    rw [aux_eq_lem_1001, m.aux_eq_lem_12350, Finsupp.smul_apply, aux_eq_lem_11155]
    have := m.aux_sym_1729 Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := finrank_eq_lem_89 ht
  have d := finrank_eq_lem_89 (aux_lem_17747 m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, aux_eq_lem_537, finrank_eq_of_subfield_lem,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, sum_eq_lem_244] at d
  rw [sum_eq_lem_379]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem aux_sym_328.AuxNs454.card {m : aux_sym_328 k F k' E} (h : m.AuxNs454) (P : aux_sym_360 k F) :
    {Q | m.aux_sym_81 Q = P}.ncard = m.aux_sym_377 := by
  have := m.sum_eq_lem_221 P
  rw [sum_eq_lem_379, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.aux_lem_16053 P)]
  simpa using this

theorem aux_sym_328.aux_eq_lem_14644 (m : aux_sym_328 k F k' E) (D : aux_sym_4569 k F) (Q : aux_sym_360 k' E) :
    m.pull D Q = m.e Q * D (m.aux_sym_81 Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, aux_eq_lem_11155]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem aux_sym_328.aux_iff_lem_1037 (m : aux_sym_328 k F k' E) (D : aux_sym_4569 k F) (f : F) :
    m.φ f ∈ aux_sym_2217 (m.pull D) ↔ f ∈ aux_sym_2217 D := by
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · simp
  simp only [aux_iff_lem_1910 aux_sym_1305, aux_iff_lem_1910 ((map_ne_zero m.φ).2 aux_sym_1305), m.aux_eq_lem_14644, m.aux_eq_lem_12350, ← mul_neg,
    mul_le_mul_iff_right₀ (m.aux_sym_1729 _)]
  exact ⟨fun h => m.aux_surjective_lem_15.forall.2 h, fun h Q => h _⟩

theorem aux_sym_328.aux_eq_lem_279 (m : aux_sym_328 k F k' E) (D : aux_sym_4569 k F) : m.push (m.pull D) = m.aux_sym_377 • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, sum_eq_lem_244,
      map_sum, ← natCast_zsmul, ← m.sum_eq_lem_221 P, sum_eq_lem_379, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [aux_sym_328.push]

theorem aux_sym_328.aux_eq_lem_5889 (m : aux_sym_328 k F k' E) (D : aux_sym_4569 k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [aux_sym_328.push, Finsupp.mapDomain_add]

theorem aux_sym_328.aux_eq_lem_4986 (m : aux_sym_328 k F k' E) (D : aux_sym_4569 k F) :
    (m.pull D).degree = m.aux_sym_377 * D.degree := by
  rw [← m.aux_eq_lem_5889, m.aux_eq_lem_279, map_nsmul, nsmul_eq_mul]

end aux_sym_6463.V

end
