import Proofs.NumberField.NumberFieldPolyMatrixEq14
import Proofs.Galois.GaloisIntermediateFieldNumberField59
import Proofs.Galois.GaloisNumberFieldMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma aux_sym_7418.mono {k : AuxStruct297} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : aux_sym_7418 k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : aux_sym_7418 k Q t' := fun S hS =>
  (h S fun v aux_sym_6589 => (hS v aux_sym_6589).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma aux_sym_8026 (h0 : auxDef_6) {κ : Type} [Fintype κ] {k k' : AuxStruct297} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : AuxStruct297) [NumberField k] (x : k), complexDef_631 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma aux_sym_6339 {κ : Type} [Fintype κ] {k : AuxStruct297} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma aux_lem_28877 {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (aux_sym_7288.aux_sym_9820 M) := by
  have := (aux_sym_9078.aux_sym_6397.aux_lem_30912 (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma log_of_intermediate_field_number_field_lem (A : aux_sym_9078.aux_sym_6397.AuxNs120) (wt : aux_sym_10314) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : AuxStruct297) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (aux_sym_3759 : 0 < N)
    (aux_sym_4763 : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → AuxNs3849 O σ → ∀ a ∈ K, σ a = a)
    (h_step_51675 : ∀ a, IsAlgebraic ℚ (η a)) (aux_sym_5835 : (aux_sym_8668 k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (aux_sym_2730 : k ≤ k')
    (h_step_38658 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : AuxStruct297) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → aux_sym_7418 k₃ (complexDef_221 η fun a => σ (η a)) t) :
    aux_sym_7418 k' (complexDef_221 ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have aux_sym_5781 : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ aux_lem_16176 K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ intermediate_field_eq_of_ring_hom_complex_lem a b
  have := intermediate_field_number_field_of_complex_lem k h_step_51675
  have h_step_9462 := (finrank_le_of_number_field_complex_lem k _ (aux_lem_16176 k η)).1
  refine ((wt k').1 _ (Finset.insertNone h_step_9462.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun h_step_565 =>
    complexDef_221 η (fun a => σ₀ (h_step_565 a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | h_step_565) h₀
    · exact (wt k').2.1 N aux_sym_3759
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (aux_sym_5781 ha), s0 a ha]
    have h_step_19363 : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => aux_sym_9078.aux_sym_6397.aux_lem_2838 (ρ.trans σ₀ : ℂ →+* ℂ) (h_step_51675 a)
    have := intermediate_field_number_field_of_complex_lem k' h_step_51675
    have sub : aux_sym_8668 k' η ⊆ aux_sym_8668 k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (aux_sym_2730 ha), e⟩
    have d2 := aux_lem_17749 A k' h_step_51675 ((Set.ncard_le_ncard sub h_step_9462).trans aux_sym_5835)
    have aux_sym_1112 := aux_lem_16176 k' η
    have aux_sym_1247 : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 aux_sym_1112 aux_sym_1247
    have := intermediate_field_number_field_of_complex_lem k₂ h_step_19363
    have d3 := aux_lem_17749 A k₂ h_step_19363 (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' aux_sym_8668 k η) ?_ (h_step_9462.image _)).trans
        ((Set.ncard_image_le h_step_9462).trans aux_sym_5835)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (aux_sym_1247 (aux_sym_2730 (aux_sym_5781 ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (aux_sym_1247 (h_step_38658 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (aux_sym_1247.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (aux_sym_2730.trans (aux_sym_1247.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (aux_sym_1112 a)) (aux_lem_16176 k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, aux_sym_4763 O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ h_step_9462]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_5835) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma aux_sym_373 {h L s σ δ n B C aux_sym_8136 aux_sym_10316 aux_sym_9989 W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (h_step_43083 : 0 ≤ L) (n0 : 0 ≤ n) (aux_sym_9577 : 0 < B) (h_step_52365 : 1 ≤ δ) (h_step_18623 : 0 ≤ aux_sym_9989)
    (aux_sym_5737 : 0 ≤ W) (h_step_8415 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |aux_sym_8136| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ aux_sym_10316 * δ ^ 2 + (s * aux_sym_9989 + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (aux_sym_7858 : h ≤ aux_sym_8136 * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |aux_sym_8136| * (|aux_sym_10316| + aux_sym_9989 + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have aux_sym_8426 : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ h_step_52365 (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_52365 (by omega)) aux_sym_5737
  have aux_sym_3415 : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have aux_sym_10725 : δ ≤ Z := by nlinarith
  have aux_sym_755 : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|aux_sym_10316| + aux_sym_9989 + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : aux_sym_10316 * δ ^ 2 ≤ |aux_sym_10316| * Z := mul_le_mul (le_abs_self _) aux_sym_8426 (by positivity) (abs_nonneg _)
    have a2 : s * aux_sym_9989 ≤ Z * aux_sym_9989 := mul_le_mul_of_nonneg_right (h_step_8415.trans aux_sym_10725) h_step_18623
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have aux_sym_6438 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h_step_8415 aux_sym_3415).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have aux_sym_6135 := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left aux_sym_3415 h_step_52365).trans ZY) n0
    have aux_sym_1912 : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := aux_sym_7858.trans (mul_le_mul (le_abs_self aux_sym_8136) aux_sym_755 (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 aux_sym_9577.le)
  rw [mul_div_cancel₀ _ aux_sym_9577.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left aux_sym_10725 n0
  linarith

lemma aux_lem_21913 : aux_sym_9860 (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma aux_lem_28396 (l : aux_sym_3875) {M N : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {p T : aux_sym_3628 (g + r)} (pm : p ∈ aux_sym_10858 g r)
    (aux_sym_6157 : T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p) (s : aux_sym_1601 (aux_decl_215 g 𝔲 ⊔ aux_sym_10014 ⊥ T) N) : D.AuxStruct232 (D.aux_sym_251 p) N := by
  obtain ⟨a1, a2⟩ := aux_le_lem_5655 l aux_lem_21913 aux_sym_6157.1
  have le : aux_decl_215 g ⊥ ≤ aux_decl_215 g 𝔲 := by
    unfold aux_decl_215
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, aux_sym_8753, -⟩ := finrank_lt_lem_10 l D.symm (a1.aux_sym_9307 l) ((aux_subset_lem_186 l aux_lem_21913 aux_sym_6157.1).trans (aux_subset_lem_45 (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [AuxNs462.aux_sym_251, ← aux_eq_lem_6997 l D.symm pm aux_sym_6157]
  exact congrArg _ (Set.Subset.antisymm (aux_subset_lem_45 (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) aux_sym_8753)
lemma aux_sym_4293 {M c : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {V : Set (aux_sym_3628 (g + r))} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {X C : ℝ}
    (aux_sym_5471 : 2 ≤ X) (aux_sym_7872 : ∀ s ∈ aux_sym_10858 g r, ∀ (k N : ℕ) (S : Finset (aux_sym_3628 (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_sym_251 p) = k ∧ ∃ 𝔥, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 s p) ∧ aux_sym_1601 𝔥 N ∧
        ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 s T) → T ∈ D.aux_sym_251 p) → (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.AuxNs156 V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.aux_sym_3558 (D.aux_sym_251 T') = D.aux_sym_3558 (D.aux_sym_251 T) ∧ ¬ D.AuxNs156 V T' ∧ aux_sym_638 (D.θ T') = a ∧ auxDef_11161 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f aux_sym_1305 f1 aux_sym_9157 f2 aux_sym_2616 using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (aux_sym_7872 T hT (D.aux_sym_3558 (D.aux_sym_251 T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := aux_sym_2616 a ha
    exact ⟨aux_sym_1305 a ha, f1 a ha, 𝔮, aux_sym_1492, aux_lem_21235 aux_sym_4257 (Nat.le_floor aux_sym_1323), fun T'' h1 h2 => aux_mem_lem_2483 _ (aux_sym_9620 T (aux_mem_lem_1481 _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', eq_of_complex_lem_200 e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact aux_sym_9157 a ha jp
lemma aux_sym_2988 (A : aux_sym_9078.aux_sym_6397.AuxNs120) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : AuxStruct297) [NumberField K] (aux_sym_4099 : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.AuxNs823 E d x) {ξ : κ × κ → ℂ} (hξ : ξ = aux_sym_638 x) : 1 ≤ d ∧
      ∃ (k : AuxStruct297) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, aux_sym_5214, hL⟩ := dl
  have h_step_52124 : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have h_step_26568 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h_step_52124 i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le aux_sym_5214, _, intermediate_field_number_field_of_complex_lem K h_step_26568, rfl, aux_lem_17749 A K h_step_26568 ?_⟩
  have s : aux_sym_8668 K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, h_step_52124 i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (aux_sym_4099 a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem aux_lem_358 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (h_step_50119 : finsetCardDef_18) (h_step_18550 : complexDistDef_19) (wt : aux_sym_10314) (h0 : auxDef_6) (hb : numberFieldFinrankDef_38) (aux_sym_6549 : auxDef_3423) (lc : auxDef_1879) :
    aux_sym_2832.finrankComplexDef_4 AuxNs366 := by
  classical
  intro g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (b.fld_134 g) (AuxNs1460.aux_decl_400 (b.fld_2453 g) (AuxNs1460.aux_decl_400 (h_step_18550 g) (AuxNs1460.aux_decl_400 (h_step_50119 g)
    (AuxNs1460.aux_decl_400 (hb g) (AuxNs1460.aux_decl_400 (aux_sym_6549 g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, h_step_52678, aux_sym_7872, hb, aux_sym_6549, lc⟩ r 𝔲 D E V aux_sym_9634 h_step_6189 hV -
  have A := aux_sym_9078.aux_sym_6397.aux_lem_11536 G.f.fld_1436
  have hu : aux_sym_9860 𝔲 := D.symm
  have aux_sym_7320 := (G.f.fld_2746 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : AuxStruct297 := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have aux_sym_7388 : NumberField E := ⟨⟩
  have : NumberField E₀ := aux_sym_7388
  have := intermediate_field_number_field_of_complex_lem E₀ (η := fun _ : Unit => aux_sym_7288.aux_sym_9820 M) fun _ => aux_lem_28877 M0
  obtain ⟨K, _, aux_sym_4099, h_step_53987⟩ : ∃ (K : AuxStruct297) (_ : NumberField K), E₀ ≤ K ∧ aux_sym_7288.aux_sym_9820 M ∈ K := ⟨_, this, le_sup_left, aux_lem_16176 E₀ _ ()⟩
  have hV' : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V := of_complex_lem_416 (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := aux_lem_5195 G l b hg D
  obtain ⟨c, aux_sym_6549⟩ := aux_sym_6549 r
  obtain ⟨aux_sym_9065, lc⟩ := lc r
  obtain ⟨C, aux_sym_7872⟩ := aux_sym_7872 r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨aux_sym_8136, hb⟩ := hb r 𝔲 D K V (of_complex_lem_416 aux_sym_4099 hV)
  obtain ⟨aux_sym_10316, aux_sym_6495⟩ := AuxNs444.aux_sym_8326 G.f.fld_1436 K
  obtain ⟨N, aux_sym_3759, aux_sym_4763⟩ := AuxNs444.aux_sym_4763 K
  obtain ⟨aux_sym_1945, aux_sym_7318⟩ := aux_mem_lem_661 (g := g) l 𝔲
  obtain ⟨B, aux_sym_7296, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |aux_sym_8136| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |aux_sym_8136| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨aux_sym_10649, h_step_34310⟩ := aux_sym_6549 _ (A2 0).2
  obtain ⟨H, h_step_40888, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |aux_sym_8136| * (|aux_sym_10316| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ aux_sym_9065⌉₊ + (aux_sym_10649 + aux_sym_1945), (2 * c + 2) * aux_sym_9065, fun d p hp dl aux_sym_9867 => ?_⟩
  refine or_iff_not_imp_right.2 fun h_step_14895 => ?_
  have pm : p ∈ aux_sym_10858 g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, aux_sym_6157, nm, hn⟩ := hn p pm
  have hT := aux_sym_6157.1
  have aux_sym_5665 : aux_sym_5591 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (aux_mem_lem_2483 _ aux_sym_6157)
  obtain ⟨-, aux_sym_10075⟩ := (aux_sym_7320 (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, aux_sym_5665⟩
  obtain ⟨aux_sym_6776, aux_sym_3524⟩ := (aux_sym_10075 E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = aux_sym_638 (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, aux_sym_6987⟩ := aux_sym_2988 A E K aux_sym_4099 dl (hξ.trans (eq_of_complex_lem_200 aux_sym_5665))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ aux_lem_16176 K ξ i
  subst hξ
  have aux_sym_5781 : K ≤ k := hk ▸ le_sup_left
  obtain ⟨h_step_51675, aux_sym_5835⟩ := hn k (aux_sym_5781 h_step_53987) mk
  let ξ := aux_sym_638 (D.θ T)
  let η := aux_sym_638 (aux_sym_2832.co M T)
  obtain ⟨k₁, _, h_step_55162, h_step_18492, h_step_5384⟩ : ∃ (k₁ : AuxStruct297) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, intermediate_field_number_field_of_complex_lem k h_step_51675, le_sup_left, aux_lem_16176 k η, aux_lem_17749 A k h_step_51675 aux_sym_5835⟩
  obtain ⟨y, aux_sym_8060⟩ : ∃ y, aux_sym_7939 M T k₁ y := ⟨fun i => ⟨η i, h_step_18492 i⟩, hT, h_step_55162 (aux_sym_5781 h_step_53987), fun _ => rfl⟩
  have h_step_386 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (aux_sym_4099 h_step_6189)
  have h_step_14608 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' → ¬ auxDef_12950 𝔲 aux_sym_10649 T' := by
    rintro σ T' hσ aux_sym_4629 ⟨𝔫, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩
    obtain ⟨s1, s2, aux_sym_7098⟩ := finrank_lt_lem_10 l hu n1 aux_sym_6544
    refine h_step_14895 ⟨σ, T', _, fun a ha => hσ a (aux_sym_4099 ha), ⟨pm, aux_sym_4629.2.1, of_complex_lem_926 (fun z => D.aux_sym_82 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, aux_sym_7098 aux_sym_1186, aux_lem_21235 (aux_sym_7318 𝔫 aux_sym_10649 n1.2.1 aux_sym_9071) (Nat.le_add_left _ _)⟩
    rw [eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629), eq_of_complex_lem_200 aux_sym_5665]; ext i; simp [aux_sym_638]
  obtain ⟨h_step_48474, h_step_24269⟩ := finrank_le_of_number_field_complex_lem K k mk
  let δ := Module.finrank ℚ k
  have h_step_52365 : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (h_step_48474.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_step_48474.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset h_step_48474).trans h_step_24269
  let I := Nat.log 2 δ + 1
  have aux_sym_8671 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have aux_sym_10340 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := aux_sym_5878 𝒮 (fun i aux_sym_444 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T') ∧
      aux_sym_638 (D.θ T') = aux_sym_444 ∧ auxDef_11161 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => aux_sym_4293 D hT (A2 i).1 aux_sym_7872 S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, aux_sym_4629⟩, e, nb⟩ := hS a ha
    obtain ⟨e', aux_sym_10075⟩ := (aux_sym_7320 σ (h_step_386 σ hσ)).2 T _ (of_ring_hom_complex_lem_41 D aux_sym_4629)
    obtain ⟨v, j⟩ := (aux_sym_10075 E fun a ha => hσ a (aux_sym_4099 ha)).2 V hV
    exact ⟨T', v.1 (aux_sym_6776.1 hp), e', fun x => aux_sym_9867 (aux_sym_3524 (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (aux_sym_8671.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_step_51736 := aux_sym_6339 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have aux_sym_3415 : 0 ≤ Y := by rw [hY]; positivity
  have aux_sym_6397 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := aux_sym_6495 _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun aux_sym_444 h' k' _ aux_sym_2730 h_step_38658 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hj fun a => σ₀ (ξ a)
      refine log_of_intermediate_field_number_field_lem A wt K k k' hk aux_sym_3759 aux_sym_4763 h_step_51675 aux_sym_5835 s0 aux_sym_2730 h_step_38658 (by positivity) fun σ s1 s2 k₃ _ aux_sym_2187 aux_sym_1112 aux_sym_9946 => ?_
      generalize j _ = i at aux_sym_7167 aux_sym_4350 ⊢
      obtain ⟨T', -, -, aux_sym_4629⟩ := b.aux_sym_1388 g r M M0 hg.aux_sym_7594 _ (h_step_386 _ s1) T hT
      have e' : aux_sym_638 (D.θ T') = fun a => σ₀ (ξ a) := (eq_of_ring_hom_complex_lem_67 (of_ring_hom_complex_lem_41 D aux_sym_4629)).trans (funext s2)
      have e'' : aux_sym_638 (aux_sym_2832.co M T') = fun a => σ (η a) := eq_of_ring_hom_complex_lem_67 aux_sym_4629
      have p1 : aux_sym_7939 M T k₃ fun a => ⟨η a, aux_sym_1112 a⟩ := ⟨hT, aux_sym_2187 (aux_sym_5781 h_step_53987), fun _ => rfl⟩
      have p2 : aux_sym_7939 M T' k₃ fun a => ⟨_, aux_sym_9946 a⟩ := ⟨aux_sym_4629.2.1, aux_sym_2187 (aux_sym_5781 h_step_53987), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, aux_sym_1112 a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (aux_sym_8026 h0 fun i => (aux_sym_8060.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, aux_sym_1112 a⟩) = ht y)]; exact add_le_add le_rfl (aux_sym_6397 i aux_sym_7167)
      rw [← e'']
      rcases aux_sym_4350 with rfl | aux_sym_8639
      · exact ((h_step_34310 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_step_14608 _ _ s1 aux_sym_4629)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (eq_of_complex_lem_200 ((D.sep T hT T' aux_sym_4629.2.1).2 o)))⟩) le
      · obtain ⟨_, aux_sym_4077⟩ := aux_sym_6549 _ (A2 i).2
        exact ((aux_sym_4077 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => aux_sym_8639 ⟨T', ⟨_, s1, aux_sym_4629⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have aux_sym_9577 : 0 < B := by linarith
  have e2 : aux_sym_7418 k (AuxNs104 M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n h_step_55162).2 h_step_5384
    (((h_step_34310 𝔲 T T k₁ y y hu aux_sym_8060 aux_sym_8060).2.resolve_right (h_step_14608 (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_step_51736 aux_sym_9577 (by rw [pow_zero, mul_one]; nlinarith)) (aux_sym_6397 0 (Nat.zero_le _))))
  have aux_sym_7858 := hb T (aux_sym_6776.1 hp) k k₁ y _ aux_sym_5781 (aux_sym_5781 h_step_53987) mk aux_sym_8060 nm (fun Φ a1 a2 a3 aux_sym_6438 => by
    by_contra! x
    have := h_step_52678 r 𝔲 D V Φ hV' a1 a3 aux_sym_6438 (by rwa [a2])
    exact aux_sym_9867 (aux_sym_3524 (by rwa [a2] at this))) e2
  have aux_sym_8942 : 0 ≤ finrankLogDef_3 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 aux_sym_7858
  have aux_sym_6595 := aux_sym_373 h_step_51736 aux_sym_8942 (Nat.cast_nonneg n) aux_sym_9577 (Nat.one_le_cast.2 h_step_52365) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 aux_sym_7858
  rw [← hH] at aux_sym_6595
  obtain ⟨N', s1, s2⟩ := lc T k₁ y aux_sym_8060
  refine aux_lem_28396 l D pm aux_sym_6157 (aux_lem_21235 (aux_sym_7318 _ _ (aux_le_lem_5655 l aux_lem_21913 hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ aux_sym_9065 * d ^ ((2 * c + 2) * aux_sym_9065) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have aux_sym_7014 : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast h_step_5384
      have aux_sym_619 : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ aux_sym_6987
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) aux_sym_6595).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) aux_sym_619 _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ aux_sym_9065⌉₊ * d ^ ((2 * c + 2) * aux_sym_9065) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end aux_sym_2832.aux_sym_7288
