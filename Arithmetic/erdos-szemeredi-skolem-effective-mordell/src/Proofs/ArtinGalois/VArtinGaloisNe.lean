module
public import Proofs.MatrixLinear.VArtinGaloisMem

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [CoreArithmeticNs2252 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [CoreArithmeticNs2252 k'' G]

omit [CoreArithmeticNs2252 k F] [CoreArithmeticNs2252 k' E] in
theorem artin_galois_ne_zero_lem_474 (m : ArtinGaloisNs82 k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  artin_galois_iff_lem_116.2 fun ⟨a, ha⟩ => artin_galois_iff_lem_116.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_ne_zero_lem_768 {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] [IsAlgClosed k'] [CoreArithmeticNs2252 k' E] in
theorem finrank_eq_lem_4 (m : ArtinGaloisNs82 k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] [IsAlgClosed k'] [CoreArithmeticNs2252 k' E] in
theorem finrank_eq_lem_246 (m : ArtinGaloisNs82 k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.deg_ne_lem := by
  rw [ArtinGaloisNs82.deg_ne_lem, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem artin_galois_eq_lem_4244 (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) : m.Over Q (m.tensor_liouville_le_lem_2 Q) := by
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.schemes_curves_le_lem_178 (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => artin_galois_iff_lem_116.1 (artin_galois_ne_zero_lem_474 m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.val_eq_zero_lem_16 _).1 (by rw [m.comm, Q.artin_galois_ne_zero_lem_566])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem artin_galois_iff_lem_656 (P : CoreArithmeticNs226 k F) : ∃ t : F, Transcendental k t ∧ ∀ R : CoreArithmeticNs226 k F, 0 < R.nat_deg_exists_lem t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := convex_measure_eq_lem_2444 P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ matrixDef_200 (n • IsConvexMeasureExistsPred2 P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : CoreArithmeticNs226 k F, 0 < R.nat_deg_exists_lem s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (artin_galois_iff_lem_798 (artin_galois_ne_zero_lem_768 s2)).1 s1 R
    rw [← zpow_neg_one, R.artin_galois_eq_zero_lem_668] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := prime_spectrum_ideal_prop_lem i 0
  rw [map_zero, sub_zero, ← R'.val_lt_lem_2 (artin_galois_ne_zero_lem_768 i)] at h
  rwa [e, ← k R' h]

theorem ArtinGaloisNs82.convex_measure_eq_of_measurable_lem (m : ArtinGaloisNs82 k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
  have := separable_exists_lem_6 (artin_galois_ne_zero_lem_474 m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [finrank_eq_lem_4, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem ArtinGaloisNs82.matrix_linear_lt_lem_2 (m : ArtinGaloisNs82 k F k' E) : 0 < m.deg_ne_lem := have := m.convex_measure_eq_of_measurable_lem; finrank_pos

theorem ArtinGaloisNs82.artin_galois_eq_lem_7092 (n : ArtinGaloisNs82 k' E k'' G) (m : ArtinGaloisNs82 k F k' E) :
    (n.comp m).deg_ne_lem = n.deg_ne_lem * m.deg_ne_lem := by
  rw [mul_comm, ArtinGaloisNs82.deg_ne_lem, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_eq_lem_246 n _

theorem ArtinGaloisNs82.finrank_surj_iff_lem (m : ArtinGaloisNs82 k F k' E) : m.deg_ne_lem = 1 ↔ Function.Surjective m.φ := by
  rw [ArtinGaloisNs82.deg_ne_lem, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem ArtinGaloisNs82.schemes_curves_iff_lem (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) (P : CoreArithmeticNs226 k F) :
    m.Over Q P ↔ m.tensor_liouville_le_lem_2 Q = P := ⟨fun h => CoreArithmeticNs226.artin_galois_iff_lem_710 fun f hf => (h f).1 ((artin_galois_eq_lem_4244 m Q f).2 hf), fun h => h ▸ artin_galois_eq_lem_4244 m Q⟩

theorem ArtinGaloisNs82.artin_galois_eq_lem_202 (m : ArtinGaloisNs82 k F k' E) {Q : CoreArithmeticNs226 k' E} {P : CoreArithmeticNs226 k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.tensor_liouville_le_lem_2 Q = P := (CoreArithmeticNs226.artin_galois_iff_lem_710 fun f hf => (artin_galois_eq_lem_4244 m Q f).1 (h f hf)).symm

theorem ArtinGaloisNs82.polynomial_rings_lt_lem_40 (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) : 0 < m.e Q := by
  have h := (m.tensor_liouville_le_lem_2 Q).artin_galois_ne_zero_lem_570
  by_contra! c
  have := (CoreArithmeticNs226.val_eq_zero_lem_16 _ _).2 ((artin_galois_eq_lem_4244 m Q ((m.tensor_liouville_le_lem_2 Q).u ^ (-1 : ℤ))).1 ((Q.val_eq_zero_lem_16 _).1 (by
    rw [map_zpow₀, Q.artin_galois_eq_zero_lem_668]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [CoreArithmeticNs226.artin_galois_eq_zero_lem_668, h.2.1] at this
  omega

theorem ArtinGaloisNs82.artin_galois_iff_lem_626 (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) (f : F) :
    Q.nat_deg_exists_lem (m.φ f) = m.e Q * (m.tensor_liouville_le_lem_2 Q).nat_deg_exists_lem f := by
  rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
  · simp [CoreArithmeticNs226.nat_deg_exists_lem]
  obtain ⟨-, u1, u0⟩ := (m.tensor_liouville_le_lem_2 Q).artin_galois_ne_zero_lem_570
  have z := zpow_ne_zero (-(m.tensor_liouville_le_lem_2 Q).nat_deg_exists_lem f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.nat_deg_exists_lem (m.φ ((f * (m.tensor_liouville_le_lem_2 Q).u ^ (-(m.tensor_liouville_le_lem_2 Q).nat_deg_exists_lem f)) ^ n)) := fun n =>
    (Q.val_eq_zero_lem_16 _).2 ((artin_galois_eq_lem_4244 m Q _).2 ((CoreArithmeticNs226.val_eq_zero_lem_16 _ _).1 (by
      rw [CoreArithmeticNs226.artin_galois_eq_zero_lem_668, CoreArithmeticNs226.artin_galois_ne_zero_lem_4 _ linear_recurrence_eq_lem_96 z, CoreArithmeticNs226.artin_galois_eq_zero_lem_668, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.artin_galois_eq_zero_lem_668, map_mul, Q.artin_galois_ne_zero_lem_4 ((map_ne_zero _).2 linear_recurrence_eq_lem_96) ((map_ne_zero _).2 z),
    map_zpow₀, Q.artin_galois_eq_zero_lem_668] at a b
  rw [ArtinGaloisNs82.e]
  linarith

theorem abs_iff_lem_118 (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.tensor_liouville_le_lem_2 Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
  · simp
  rw [← Q.val_lt_lem_2 ((map_ne_zero _).2 linear_recurrence_eq_lem_96), ← CoreArithmeticNs226.val_lt_lem_2 _ linear_recurrence_eq_lem_96, m.artin_galois_iff_lem_626, mul_pos_iff_of_pos_left (m.polynomial_rings_lt_lem_40 Q)]

theorem ArtinGaloisNs82.witt_subspace_eq_lem_746 (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.tensor_liouville_le_lem_2 Q).ev f) := by
  rcases le_or_gt ((m.tensor_liouville_le_lem_2 Q).1 f) 1 with h | h
  · refine Q.mvpoly_poly_eq_lem_994 ?_
    rw [← m.comm, ← map_sub, abs_iff_lem_118]
    exact CoreArithmeticNs226.schemes_curves_le_lem_178 _ h
  · rw [CoreArithmeticNs226.artin_galois_iff_lem_592 _ h, map_zero, Q.artin_galois_iff_lem_592 (not_le.1 fun c => h.not_ge ((artin_galois_eq_lem_4244 m Q f).1 c))]

theorem ArtinGaloisNs82.artin_galois_eq_lem_1292 (n : ArtinGaloisNs82 k' E k'' G) (m : ArtinGaloisNs82 k F k' E) (Q : CoreArithmeticNs226 k'' G) :
    (n.comp m).tensor_liouville_le_lem_2 Q = m.tensor_liouville_le_lem_2 (n.tensor_liouville_le_lem_2 Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.tensor_liouville_le_lem_2 Q) := by
  have h : (n.comp m).tensor_liouville_le_lem_2 Q = m.tensor_liouville_le_lem_2 (n.tensor_liouville_le_lem_2 Q) :=
    ((n.comp m).schemes_curves_iff_lem _ _).1 fun f => (artin_galois_eq_lem_4244 n Q _).trans (artin_galois_eq_lem_4244 m _ f)
  exact ⟨h, by rw [ArtinGaloisNs82.e, h]; exact n.artin_galois_iff_lem_626 Q _⟩

theorem ArtinGaloisNs82.surj_eq_lem_66 (P : CoreArithmeticNs226 k F) : (1 : ArtinGaloisNs82 k F k F).tensor_liouville_le_lem_2 P = P := ArtinGaloisNs82.artin_galois_eq_lem_202 _ fun _ h => h

theorem ArtinGaloisNs82.surj_eq_lem_14 (m : ArtinGaloisNs82 k F k' E) : Function.Surjective m.tensor_liouville_le_lem_2 := fun P => by
  obtain ⟨t, ht, h⟩ := artin_galois_iff_lem_656 P
  obtain ⟨Q, hQ⟩ := prime_spectrum_ideal_prop_lem (artin_galois_ne_zero_lem_474 m ht) 0
  rw [map_zero, sub_zero, abs_iff_lem_118] at hQ
  exact ⟨Q, (h _).1 ((CoreArithmeticNs226.val_lt_lem_2 _ (artin_galois_ne_zero_lem_768 ht)).2 hQ)⟩

theorem ArtinGaloisNs82.abs_eq_lem_744 (m : ArtinGaloisNs82 k F k' E) (P : CoreArithmeticNs226 k F) : {Q | m.tensor_liouville_le_lem_2 Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := artin_galois_iff_lem_656 P
  exact (convex_measure_lt_lem_4 (artin_galois_ne_zero_lem_768 (artin_galois_ne_zero_lem_474 m ht))).subset fun Q hQ =>
    ((abs_iff_lem_118 m Q t).2 ((CoreArithmeticNs226.val_lt_lem_2 _ (artin_galois_ne_zero_lem_768 ht)).1 ((h _).2 hQ))).ne

theorem sum_mem_lem_822 {A : Type} [AddCommMonoid A] (m : ArtinGaloisNs82 k F k' E) (P : CoreArithmeticNs226 k F) (f : CoreArithmeticNs226 k' E → A) :
    ∑ᶠ (Q) (_ : m.tensor_liouville_le_lem_2 Q = P), f Q = ∑ Q ∈ (m.abs_eq_lem_744 P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.abs_eq_lem_744 P)

theorem sum_mem_lem_588 (m : ArtinGaloisNs82 k F k' E) (P : CoreArithmeticNs226 k F) :
    m.pull (IsConvexMeasureExistsPred2 P) = ∑ Q ∈ (m.abs_eq_lem_744 P).toFinset, m.e Q • IsConvexMeasureExistsPred2 Q := by
  rw [ArtinGaloisNs82.pull, Finsupp.linearCombination_single, one_smul, sum_mem_lem_822]

open Classical in
theorem artin_galois_eq_lem_7016 (m : ArtinGaloisNs82 k F k' E) (P : CoreArithmeticNs226 k F) (Q : CoreArithmeticNs226 k' E) :
    m.pull (IsConvexMeasureExistsPred2 P) Q = if m.tensor_liouville_le_lem_2 Q = P then m.e Q else 0 := by
  simp [sum_mem_lem_588, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem ArtinGaloisNs82.sum_eq_lem_652 (m : ArtinGaloisNs82 k F k' E) (P : CoreArithmeticNs226 k F) :
    ∑ᶠ (Q) (_ : m.tensor_liouville_le_lem_2 Q = P), m.e Q = m.deg_ne_lem := by
  classical
  obtain ⟨t, ht, h⟩ := artin_galois_iff_lem_656 P
  have p := (h P).2 rfl
  have a : (val_iff_lem_160 k t)⁺ = P.nat_deg_exists_lem t • IsConvexMeasureExistsPred2 P := Finsupp.ext fun R => by
    change (val_iff_lem_160 k t R)⁺ = _
    rw [supp_eq_lem_4, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (val_iff_lem_160 k' (m.φ t))⁺ = P.nat_deg_exists_lem t • m.pull (IsConvexMeasureExistsPred2 P) := Finsupp.ext fun Q => by
    change (val_iff_lem_160 k' (m.φ t) Q)⁺ = _
    rw [supp_eq_lem_4, m.artin_galois_iff_lem_626, Finsupp.smul_apply, artin_galois_eq_lem_7016]
    have := m.polynomial_rings_lt_lem_40 Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := finrank_deg_eq_lem_6 ht
  have d := finrank_deg_eq_lem_6 (artin_galois_ne_zero_lem_474 m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, finrank_eq_lem_4, finrank_eq_lem_246,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, sum_mem_lem_588] at d
  rw [sum_mem_lem_822]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem ArtinGaloisNs82.ArtinGaloisNs90.card {m : ArtinGaloisNs82 k F k' E} (h : m.ArtinGaloisNs90) (P : CoreArithmeticNs226 k F) :
    {Q | m.tensor_liouville_le_lem_2 Q = P}.ncard = m.deg_ne_lem := by
  have := m.sum_eq_lem_652 P
  rw [sum_mem_lem_822, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.abs_eq_lem_744 P)]
  simpa using this

theorem ArtinGaloisNs82.core_arithmetic_eq_lem_22726 (m : ArtinGaloisNs82 k F k' E) (D : CoreArithmeticNs1746 k F) (Q : CoreArithmeticNs226 k' E) :
    m.pull D Q = m.e Q * D (m.tensor_liouville_le_lem_2 Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, artin_galois_eq_lem_7016]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem ArtinGaloisNs82.artin_galois_iff_lem_396 (m : ArtinGaloisNs82 k F k' E) (D : CoreArithmeticNs1746 k F) (f : F) :
    m.φ f ∈ matrixDef_200 (m.pull D) ↔ f ∈ matrixDef_200 D := by
  rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
  · simp
  simp only [artin_galois_iff_lem_798 linear_recurrence_eq_lem_96, artin_galois_iff_lem_798 ((map_ne_zero m.φ).2 linear_recurrence_eq_lem_96), m.core_arithmetic_eq_lem_22726, m.artin_galois_iff_lem_626, ← mul_neg,
    mul_le_mul_iff_right₀ (m.polynomial_rings_lt_lem_40 _)]
  exact ⟨fun h => m.surj_eq_lem_14.forall.2 h, fun h Q => h _⟩

theorem ArtinGaloisNs82.abs_eq_lem_36 (m : ArtinGaloisNs82 k F k' E) (D : CoreArithmeticNs1746 k F) : m.push (m.pull D) = m.deg_ne_lem • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, sum_mem_lem_588,
      map_sum, ← natCast_zsmul, ← m.sum_eq_lem_652 P, sum_mem_lem_822, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [ArtinGaloisNs82.push]

theorem ArtinGaloisNs82.deg_lt_lem_16 (m : ArtinGaloisNs82 k F k' E) (D : CoreArithmeticNs1746 k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [ArtinGaloisNs82.push, Finsupp.mapDomain_add]

theorem ArtinGaloisNs82.matrix_linear_eq_lem_4196 (m : ArtinGaloisNs82 k F k' E) (D : CoreArithmeticNs1746 k F) :
    (m.pull D).degree = m.deg_ne_lem * D.degree := by
  rw [← m.deg_lt_lem_16, m.abs_eq_lem_36, map_nsmul, nsmul_eq_mul]

end ArtinGaloisNs1868.V

end
