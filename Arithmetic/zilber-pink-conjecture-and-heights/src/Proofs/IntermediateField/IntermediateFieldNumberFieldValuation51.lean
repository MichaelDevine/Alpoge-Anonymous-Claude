import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLt4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixSubmoduleLinearMap117

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open MvPolynomial aux_sym_6671 AuxNs6218
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (AuxNs39 mvpolyComplexCoeffDef_14)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht finrankLogDef_3 complexDef_221 AuxNs3849 aux_sym_7939 aux_sym_10014 eq_of_complex_lem_200 eq_of_ring_hom_complex_lem_67)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {κ κ' : Type}

def numberFieldFinrankDef_112 : Prop := ∀ g, aux_sym_9078.AuxNs1460 fun M => ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ (𝔥 : aux_sym_9078.Lie (g + r)) (N : ℕ), aux_sym_2832.aux_sym_7570 𝔥 T ∧ 𝔥 ≤ aux_sym_10014 ⊥ T ∧ aux_sym_2832.aux_sym_1601 𝔥 N ∧ (N : ℝ) ≤ (finrank ℚ k + ht y + 2) ^ c
theorem aux_lem_19877 (l : aux_sym_2832.aux_sym_3875) (h : aux_sym_2832.aux_sym_7288.auxDef_1879) : numberFieldFinrankDef_112 := fun g => aux_sym_2832.AuxNs1460.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (aux_sym_2832.aux_sym_7288.aux_le_lem_5655 l aux_sym_2832.aux_sym_7288.aux_lem_21913 p.1).1, le_rfl, u⟩
theorem aux_lem_30152 (l : aux_sym_2832.aux_sym_3875) (h : aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_8) : numberFieldFinrankDef_112 := fun g => aux_sym_2832.AuxNs1460.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p => by
  obtain ⟨𝔥, N, a, b, c⟩ := h T k y p
  refine ⟨𝔥, N, a, le_inf (fun A m => ?_) fun A m => (aux_sym_2832.aux_sym_7288.aux_iff_lem_698 l).2 (a.2.1 A m), c⟩
  rw [aux_sym_2832.aux_sym_2974, sup_eq_left.2 (show aux_sym_2832.aux_decl_215 g ⊥ ≤ aux_sym_2832.aux_decl_364 T from LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, (rfl : S = 0), rfl⟩; simp))]
  exact (LieSubalgebra.mem_normalizer_iff _ _).2 fun B n => b A m B (((l.fld_1691 g r).2.2 T p.1).2.1 𝔥 a.2.2 n)
theorem aux_lem_15110 (l : aux_sym_2832.aux_sym_3875) {𝔲 : aux_sym_2832.Sub r} (hu : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {p T : aux_sym_3628 (g + r)} (pm : p ∈ aux_sym_2832.aux_sym_10858 g r) (aux_sym_6157 : T ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) p)
    {𝔥 : aux_sym_9078.Lie (g + r)} (a1 : aux_sym_2832.aux_sym_7570 𝔥 T) (a2 : 𝔥 ≤ aux_sym_10014 ⊥ T) :
    aux_sym_2832.aux_sym_7570 (aux_sym_2832.aux_decl_215 g 𝔲 ⊔ 𝔥) T ∧ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲 ⊔ 𝔥) T = aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_sym_2974 𝔲 p) p := by
  have le : aux_sym_2832.aux_decl_215 g ⊥ ≤ aux_sym_2832.aux_decl_215 g 𝔲 := LieSubalgebra.lieSpan_mono fun _ ⟨S, x, e⟩ => ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, aux_sym_8753, -⟩ := aux_sym_2832.aux_sym_7288.finrank_lt_lem_10 l hu (a1.aux_sym_9307 l) ((aux_sym_2832.aux_subset_lem_45 a2 T).trans ((aux_sym_2832.aux_sym_7288.aux_subset_lem_186 l aux_sym_2832.aux_sym_7288.aux_lem_21913 aux_sym_6157.1).trans
    (aux_sym_2832.aux_subset_lem_45 (sup_le_sup_left le _) T)))
  rw [← aux_sym_2832.aux_sym_7288.aux_eq_lem_6997 l hu pm aux_sym_6157]
  exact ⟨a1.up le_sup_right u1.2.1, aux_sym_8753.antisymm (aux_sym_2832.aux_subset_lem_45 (sup_le ((((l.fld_1691 g r).2.2 T aux_sym_6157.1).2.1 𝔥 a1.2.2).trans le_sup_right)
    le_sup_left) T)⟩

theorem aux_lem_12394 {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : aux_sym_5591 a a') (h' : aux_sym_5591 b b') :
    aux_sym_5591 (fun i : κ × κ' => a i.1 * b i.2) fun i => a' i.1 * b' i.2 := by
  obtain ⟨⟨s, s0, rfl⟩, t, t0, rfl⟩ := And.intro h h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem aux_lem_18609 (σ : ℂ ≃+* ℂ) {a a' : κ → ℂ} {b b' : κ' → ℂ} (h : aux_sym_5591 (fun i => σ (a i)) a') (h' : aux_sym_5591 (fun i => σ (b i)) b') :
    aux_sym_5591 (fun i : κ × κ' => σ (a i.1 * b i.2)) fun i => a' i.1 * b' i.2 := by simpa only [map_mul] using aux_lem_12394 h h'
theorem of_complex_lem_627 {a : κ → ℂ} {b : κ' → ℂ} (h : a ≠ 0) (h' : b ≠ 0) {P : ℂ → Prop}
    (u : ∀ i, P (aux_sym_638 (fun i : κ × κ' => a i.1 * b i.2) i)) : (∀ i, P (aux_sym_638 a i)) ∧ ∀ i, P (aux_sym_638 b i) := by
  obtain ⟨⟨s, s0⟩, t, t0⟩ := And.intro (Function.ne_iff.1 h) (Function.ne_iff.1 h')
  exact ⟨fun i => (mul_div_mul_right _ _ t0).subst (u ((i.1, t), (i.2, t))), fun i => (mul_div_mul_left _ _ s0).subst (u ((s, i.1), (s, i.2)))⟩
theorem of_complex_lem_447 {ξ aux_sym_444 : κ → ℂ} {O : ValuationSubring ℂ} (h : complexDef_221 ξ aux_sym_444 O) (e : κ' → κ) : complexDef_221 (ξ ∘ e) (aux_sym_444 ∘ e) O := by
  obtain ⟨σ, s, rfl⟩ := h
  exact ⟨σ, s, rfl⟩
theorem of_complex_lem_36 {ξ aux_sym_444 : κ → ℂ} {O : ValuationSubring ℂ} (h : complexDef_221 ξ aux_sym_444 O) : complexDef_221 aux_sym_444 ξ O := by
  obtain ⟨σ, s, rfl⟩ := h
  refine ⟨σ.symm, fun a al m => ?_, funext fun i => (σ.symm_apply_apply _).symm⟩
  have h_step_41827 := aux_sym_9078.aux_sym_6397.aux_lem_2838 (σ.symm : ℂ →+* ℂ) al
  obtain ⟨b, rfl⟩ := σ.surjective a
  rw [RingHom.coe_coe, σ.symm_apply_apply] at h_step_41827
  rw [σ.symm_apply_apply, Valuation.map_sub_swap]
  refine s b h_step_41827 (by_contra fun n => ?_)
  have u := not_le.1 (mt (O.valuation_le_one_iff b).1 n)
  have v : O.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u
  have w := O.valuation.map_add_lt (s _ h_step_41827.inv ((O.valuation_le_one_iff _).1 v.le)) v
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 fun e : b = 0 => n (e ▸ zero_mem O))))] at w
  exact w.not_ge ((O.valuation_le_one_iff _).2 m)
theorem number_field_finrank_le_of_intermediate_field_lem_2 (σ : ℂ ≃+* ℂ) {K k k₃ : AuxStruct297} [NumberField k] {ξ : κ → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ))
    (h1 : ∀ a ∈ K, σ a ∈ k₃) (h2 : ∀ i, σ (ξ i) ∈ k₃) : ∃ (k' : AuxStruct297) (_ : NumberField k') (_ : NumberField (k ⊔ k' : AuxStruct297)),
      finrankLogDef_3 k' = finrankLogDef_3 k ∧ (finrank ℚ (k ⊔ k' : AuxStruct297) : ℝ) ≤ finrank ℚ k ^ 2 ∧ (∀ a ∈ k, σ a ∈ k') ∧ k' ≤ k₃ := by
  have e := k.equivMap (σ : ℂ →+* ℂ).toRatAlgHom
  haveI := e.toLinearEquiv.finiteDimensional
  haveI : NumberField (k.map (σ : ℂ →+* ℂ).toRatAlgHom) := {}
  refine ⟨_, this, {}, by rw [finrankLogDef_3, finrankLogDef_3, NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq], ?_,
    fun a m => ⟨a, m, rfl⟩, IntermediateField.map_le_iff_le_comap.2 (hk.trans_le (sup_le h1
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h2))))⟩
  exact_mod_cast (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.toLinearEquiv.finrank_eq, sq])
theorem aux_lem_32774 (k : AuxStruct297) [NumberField k] {x : κ → ℂ} (h : ∀ i, aux_sym_638 x i ∈ k) : aux_sym_9078.F.AuxNs823 ⊥ (finrank ℚ k) x := by
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun a => bot_le (a := k.toSubfield) a.2
  haveI : FiniteDimensional ℚ L := (inferInstance : FiniteDimensional ℚ k)
  exact ⟨L, Module.Finite.of_restrictScalars_finite ℚ _ _, Nat.le_of_dvd Module.finrank_pos
    (Dvd.intro_left _ (Module.finrank_mul_finrank ℚ (⊥ : Subfield ℂ) L)), fun i j => h (j, i)⟩

theorem aux_sym_4106 [Fintype κ] [Fintype κ'] {μ : Type} {P : MvPolynomial (κ × κ') ℂ} {d : ℕ} (h : P.IsHomogeneous d) (ι : P.support → μ)
    (c : κ') : ∃ F : MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) d ∧
      ∀ (a : μ → ℂ) x y, (∀ m, a (ι m) = P.coeff m) →
        aeval (Sum.elim (Sum.elim a (aux_sym_638 y)) x) F = (y c)⁻¹ ^ d * eval (fun i => x i.1 * y i.2) P := by
  refine ⟨∑ m, X (.inl (.inl (ι m))) * ∏ e, (X (.inr e.1) * X (.inl (.inr (e.2, c)))) ^ m.1 e,
    IsWeightedHomogeneous.sum _ _ _ fun m _ => ?_, fun a x y e => ?_⟩
  · rw [← h (mem_support_iff.1 m.2), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
    exact (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun e _ =>
      ((isWeightedHomogeneous_X ℤ _ (Sum.inr e.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl (Sum.inr (e.2, c))))).pow (m.1 e))
  · rw [← aux_sym_2832.aux_lem_5346 h, eval_eq', ← Finset.sum_coe_sort P.support]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, e, aux_sym_638, Pi.smul_apply, smul_eq_mul,
      div_eq_inv_mul, mul_left_comm (x _)]
theorem aux_sym_347 [Fintype κ] [Fintype κ'] {A A' : Type} {X : Set A} {X' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {K : AuxStruct297} {V}
    (h : aux_sym_9078.F.aux_sym_223 (X ×ˢ X') (mvpolyComplexCoeffDef_14 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) V) : ∃ (μ : Type) (_ : Fintype μ)
    (a : μ → K) (𝒢 : Finset (MvPolynomial ((μ ⊕ κ' × κ') ⊕ κ) ℤ)),
      (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) ∧ ∀ y ∈ X', θ' y ≠ 0 →
      {T | (T, y) ∈ V} = {T ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim (Sum.elim (fun i => (a i : ℂ)) (aux_sym_638 (θ' y))) (θ T)) F = 0} := by
  classical
  obtain ⟨𝒯, h_step_12787, rfl⟩ := h
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (κ × κ') ℂ) {P : MvPolynomial (κ × κ') ℂ |
    (∃ k, P.IsHomogeneous k) ∧ (∀ m, P.coeff m ∈ K) ∧ (fun x : A × A' => eval (fun i => θ x.1 i.1 * θ' x.2 i.2) P) ∈ 𝒯}).1
      (IsNoetherian.noetherian _)
  choose d hd using fun P : s => (s1 P.2).1
  choose F f1 f2 using fun p : s × κ' => aux_sym_4106 (μ := Σ P : s, P.1.support) (hd p.1) (fun m => ⟨p.1, m⟩) p.2
  refine ⟨Σ P : s, P.1.support, inferInstance, fun i => ⟨_, (s1 i.1.2).2.1 i.2⟩, Finset.univ.image F,
    Finset.forall_mem_image.2 fun p _ => ⟨_, f1 p⟩, fun y m n => Set.ext fun T => and_congr (and_iff_left m)
      ⟨fun u => Finset.forall_mem_image.2 fun p _ => (f2 p _ _ _ fun _ => rfl).trans (mul_eq_zero_of_right _ (u _ (s1 p.1.2).2.2)),
        fun u f hf => ?_⟩⟩
  obtain ⟨k, P, p1, p2, rfl⟩ := h_step_12787 hf
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  have : Submodule.span _ ↑s ≤ RingHom.ker (eval fun i : κ × κ' => θ T i.1 * θ' y i.2) := Submodule.span_le.2 fun Q q =>
    (mul_eq_zero.1 ((f2 (⟨Q, q⟩, c) _ _ _ fun _ => rfl).symm.trans (u _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))).resolve_left
      (pow_ne_zero _ (inv_ne_zero hc))
  exact this (s2.le (Submodule.subset_span ⟨⟨k, p1⟩, p2, hf⟩))

theorem aux_sym_3750 {A : Type} {θ : A → κ → ℂ} {P J : A → Prop} {C X : ℝ} {c : ℕ} (aux_sym_5471 : 2 ≤ X) (h : ∀ F : Finset A, (∀ p ∈ F, P p) →
    (∀ p ∈ F, ∀ q ∈ F, aux_sym_5591 (θ p) (θ q) → p = q) → C * ((X ^ 2) ^ c) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < F.card → ∃ p ∈ F, J p)
    (S : Finset (κ × κ → ℂ)) (hS : ∀ a ∈ S, ∃ p, P p ∧ ¬ J p ∧ aux_sym_638 (θ p) = a) : (S.card : ℝ) ≤ |C| * X := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, a1⟩
  · simpa using mul_nonneg (abs_nonneg C) (zero_le_two.trans aux_sym_5471)
  haveI : Nonempty A := ⟨(hS a₀ a1).choose⟩
  choose! f aux_sym_1305 f1 f2 using hS
  have := mt (h (S.image f) (Finset.forall_mem_image.2 aux_sym_1305) (Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2
    fun a' ha' e => by rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', eq_of_complex_lem_200 e]])) fun ⟨_, h, jp⟩ =>
      (Finset.mem_image.1 h).elim fun a u => f1 a u.1 (u.2 ▸ jp)
  rw [Finset.card_image_of_injOn fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha'], not_lt] at this
  refine this.trans (mul_le_mul (le_abs_self C) ((Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by nlinarith) (Nat.le_succ c)) (by positivity)).trans_eq ?_) (by positivity) (abs_nonneg C))
  rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]

theorem aux_le_lem_2576 {h h' R β U P : ℝ} (h0 : 0 ≤ h') (aux_sym_7579 : 0 ≤ R) (h_step_31829 : 0 ≤ β) (aux_sym_7338 : 0 ≤ U) (aux_sym_918 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (aux_sym_7858 : h ≤ P * (R + P * β + U + P * h')) : h ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u aux_sym_918
  have aux_sym_2765 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U aux_sym_7338]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (aux_sym_2765 (by linarith))
  have a3 := aux_sym_7858.trans (aux_sym_2765 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [aux_sym_2765 a2, aux_sym_2765 s0, aux_sym_2765 (aux_sym_2765 s0)]))
  linarith [aux_sym_2765 s0, aux_sym_2765 (aux_sym_2765 s0), aux_sym_2765 (aux_sym_2765 (aux_sym_2765 s0))]
theorem aux_sym_373 {h h' hM R s σ δ n C aux_sym_8136 aux_sym_6010 aux_sym_9065 aux_sym_10316 aux_sym_741 aux_sym_9989 lL W P Y Z : ℝ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h2 : 0 ≤ hM) (aux_sym_7579 : 0 ≤ R) (n0 : 0 ≤ n)
    (h_step_52365 : 1 ≤ δ) (aux_sym_7933 : 0 ≤ aux_sym_9989) (l1 : 0 ≤ lL) (a0 : 0 ≤ aux_sym_741) (aux_sym_3415 : 0 ≤ Y) (h_step_8415 : s ≤ δ) (aux_sym_8426 : δ ^ 2 ≤ Z) (ZY : δ * Y ≤ W * Z)
    (hP : P = 1 + |aux_sym_8136| + |aux_sym_6010| + |aux_sym_9065| + n ^ 3 * (1 + 4 * |C|) + n) (hσ : σ ≤ (1 + 4 * |C|) / (14 * P ^ 4))
    (e1 : R ≤ aux_sym_10316 * δ ^ 2 + (s * aux_sym_9989 + n ^ 3 * ((h + h' + R) * σ + s * (lL + Y))))
    (e2 : h' ≤ aux_sym_6010 * (R + ((h + h' + R) / (14 * P ^ 4) + Y) + δ ^ 2)) (aux_sym_755 : hM ≤ aux_sym_9065 * (h' + 1))
    (aux_sym_7858 : h ≤ aux_sym_8136 * (R + n * ((h + h' + R) / (14 * P ^ 4) + Y) + δ + (aux_sym_741 + hM))) :
    n * δ + h + 2 ≤ (n + 14 * P ^ 4 * (|aux_sym_10316| + aux_sym_9989 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + aux_sym_741 + |aux_sym_9065|) + 2) * Z := by
  have aux_sym_8407 := abs_nonneg aux_sym_8136
  have aux_sym_6691 := abs_nonneg aux_sym_6010
  have aux_sym_5404 := abs_nonneg aux_sym_9065
  have aux_sym_9087 : 0 ≤ n ^ 3 * (1 + 4 * |C|) := by positivity
  have aux_sym_918 : 1 ≤ P := by linarith
  have aux_sym_10725 : δ ≤ Z := by nlinarith
  have h_step_31829 : 0 ≤ (h + h' + R) / (14 * P ^ 4) := by positivity
  have a1 := mul_le_mul (le_abs_self aux_sym_10316) aux_sym_8426 (by positivity) (abs_nonneg _)
  have a2 := mul_le_mul_of_nonneg_right (h_step_8415.trans aux_sym_10725) aux_sym_7933
  have a3 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ n ^ 3 * (h + h' + R) by positivity)
  have aux_sym_6438 : n ^ 3 * (s * (lL + Y)) ≤ n ^ 3 * ((lL + W) * Z) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have aux_sym_6135 : Y ≤ W * Z := (le_mul_of_one_le_left aux_sym_3415 h_step_52365).trans ZY
  have aux_sym_1912 := mul_le_mul_of_nonneg_left aux_sym_6135 n0
  have a7 := aux_sym_755.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have u : ∀ x, 0 ≤ x → x ≤ x * Z := fun x u => le_mul_of_one_le_right u (by linarith)
  have aux_sym_10581 : 0 ≤ n ^ 3 * ((lL + W) * Z) := mul_nonneg (by positivity) (by nlinarith)
  rw [show n ^ 3 * (h + h' + R) * ((1 + 4 * |C|) / (14 * P ^ 4)) = n ^ 3 * (1 + 4 * |C|) * ((h + h' + R) / (14 * P ^ 4)) by ring] at a3
  have e := mul_div_cancel₀ (h + h' + R) (show 14 * P ^ 4 ≠ 0 by positivity)
  generalize (h + h' + R) / (14 * P ^ 4) = β at *
  have c1 := mul_le_mul_of_nonneg_right (show n ^ 3 * (1 + 4 * |C|) ≤ P by linarith) h_step_31829
  have c2 := mul_le_mul_of_nonneg_right (show n ≤ P by linarith) h_step_31829
  have aux_sym_10146 := mul_le_mul_of_nonneg_right (show |aux_sym_9065| ≤ P by linarith) h1
  have aux_sym_10046 := mul_nonneg n0 aux_sym_3415
  have aux_sym_4544 := u _ (abs_nonneg aux_sym_10316)
  have aux_sym_6327 := abs_nonneg aux_sym_10316
  have := aux_le_lem_2576 (U := (|aux_sym_10316| + aux_sym_9989 + n ^ 3 * (lL + W) + (n + 1) * W + 1 + aux_sym_741 + |aux_sym_9065|) * Z) h1 aux_sym_7579 h_step_31829
    (by linarith [u _ aux_sym_7933, u _ a0, u _ aux_sym_5404]) aux_sym_918 e (by linarith [u _ a0, u _ aux_sym_5404])
    (e2.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ aux_sym_7933, u _ a0, u _ aux_sym_5404]) (by positivity) (by linarith)))
    (aux_sym_7858.trans (mul_le_mul ((le_abs_self _).trans (by linarith)) (by linarith [u _ aux_sym_7933, u _ a0, u _ aux_sym_5404]) (by positivity) (by linarith)))
  linarith [mul_le_mul_of_nonneg_left aux_sym_10725 n0]
end AuxNs1671.aux_sym_6599
