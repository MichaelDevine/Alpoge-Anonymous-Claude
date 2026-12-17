import Proofs.NumberField.NumberFieldMatrixFinrank27
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff
import Proofs.Computability.PrimeComputableFinset

namespace AuxNs4304

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 AuxNs5712

variable {K M : AuxStruct297} [NumberField K] [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ}

private theorem matrix_linear_map_eq_zero_lem {A : AuxNs4256 K} {X : Ab M e ε (Fin g)} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : aux_sym_3305 A X π) (q : n ≃ AuxNs4571 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → aux_sym_9092 n →ₗ[ℚ] _) (l : ℕ) (ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] _), aux_sym_3254 X π W φ l ∧
      (∀ γ, aux_sym_4831 A ε γ → aux_sym_10258 ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ aux_sym_1701.AuxStruct291 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := aux_mem_lem_1485 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, aux_sym_4990 W ∧ matrixComplexDef_58 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_61 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem_2 (aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5355.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_152 a) :)⟩
  have rr : ∀ a, aux_sym_816 q.symm (aux_sym_816 q a) = a := aux_eq_lem_9121 q.symm
  let φ (i : Fin 8) := (aux_sym_3763 i ∘ₗ T.toLinearMap) ∘ₗ aux_sym_816 q.symm
  have pi : ∀ i a, φ i (aux_sym_816 q (T.symm a)) = aux_sym_3763 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ aux_sym_1701.AuxStruct291 _ := fun a o => by
    simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q (z.low (aux_sym_816 q.symm a) o)
  have up : ∀ a ∈ aux_sym_1701.AuxStruct291 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (aux_mem_lem_990 q.symm k) i
  have l1 : matrixComplexDef_58 (W.submatrix q q) W (aux_sym_816 q.symm) := by
    simpa using of_matrix_complex_lem_116 q.symm (W.submatrix q q)
  have iso : AuxNs199 (W.submatrix q q) X.Ω φ l := ⟨fun i => of_matrix_linear_map_lem_5 l1 (of_matrix_linear_map_lem_5 lin (aux_lem_31260 i)),
    fun a b => ((sum_eq_lem_182 _ _).symm.trans (z.sp _ _)).trans (aux_eq_lem_918 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, aux_lem_14191 q w, iso, fun x => ⟨_, fun i => pi i (aux_sym_229 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_36 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aux_sym_816 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, eq_of_linear_map_lem_47]
      rfl
    · have := aux_mem_lem_990 q (k N U d u (aux_sym_816 q.symm a) (by rw [← map_nsmul]; exact aux_mem_lem_990 q.symm o))
      rwa [map_sub, aux_eq_lem_9121] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, aux_eq_lem_11936, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using aux_mem_lem_990 q.symm o

private theorem aux_lem_8969 (Y : Ab K e ε (Fin g)) : ∃ X : AuxNs3983 g 1 (SchemeGaloisNs.aux_sym_34 (e '' K)),
    X.lattice = AuxStruct291 _ ∧ ∀ a : aux_sym_9092 (Fin g), (∀ γ, Y.Φ γ a = a) → (a : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 := by
  choose s hs using fun σ : SchemeGaloisNs.aux_sym_34 (e '' K) => eq_of_ring_hom_complex_lem_51 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : SchemeGaloisNs.aux_sym_34 (e '' K) →* AuxNs181 K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, aux_sym_2950.aux_decl_536 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ AuxStruct291 _ →
      AuxNs3684 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ AuxStruct291 _ ∧ ∃ l ∈ AuxStruct291 _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.aux_sym_7835.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : aux_sym_9092 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (aux_ne_zero_lem_413 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * aux_sym_4578 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (aux_sym_152 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.aux_sym_5355.aux_sym_5344, aux_eq_lem_3454]
    rfl
  have form : AuxNs3529 Y.Ω (AuxStruct291 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.aux_sym_5355.sg.aux_sym_5811
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complex_eq_lem_32, complex_eq_lem_304, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := AuxNs4764.aux_iff_lem_1106.1 hl
    have := congrFun (aux_eq_lem_2802 Y.aux_sym_5355.sg m) ((2 : ℝ) • a)
    simp only [F, aux_sym_79, hm, smul_add, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, AuxStruct291 _, Y.Φ.comp res, Y.aux_sym_5355.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := AuxNs4764.aux_lem_29426 a
    obtain ⟨n, n₀, hn⟩ := AuxNs4764.aux_lem_29426 b
    replace hm := aux_mem_lem_679 (dvd_mul_right m n) hm
    replace hn := aux_mem_lem_679 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨aux_sym_692, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := aux_eq_lem_3110 hl ub
    obtain ⟨y, hy⟩ := aux_eq_lem_3110 aux_sym_692 hl'
    obtain ⟨z, hz⟩ := aux_eq_lem_3110 hl hl'
    rw [← Y.aux_sym_5355.ex, hs, (act.2 a (aux_mem_lem_679 (dvd_mul_right _ _) hm)).2 b (aux_mem_lem_679 (dvd_mul_right _ _) hn), Y.aux_sym_5355.ex]
    generalize m * n = N at hx hy
    refine (aux_sym_6445.eq_of_complex_lem_13 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := aux_ne_zero_lem_413 Y.aux_sym_5355 0
    obtain ⟨a, ha⟩ := aux_eq_lem_9315 two_ne_zero (aux_sym_9366 b)
    exact hb (by rw [ha]; simp [auxDef_10708, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := AuxNs4764.aux_lem_29426 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨aux_sym_692, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := aux_eq_lem_3110 hl aux_sym_692
  rw [value, hs, (act.2 _ (aux_mem_lem_679 (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (aux_sym_152 (U a)), aux_sym_79, aux_eq_lem_12072, aux_sym_6445.eq_of_complex_lem_13 (t := 0) (4 * x), aux_sym_6445.aux_eq_lem_5043,
    one_mul]
  replace hx := (aux_eq_lem_2617 _ _).trans (congrArg _ hx)
  rw [aux_eq_lem_3454, aux_sym_6445.aux_eq_lem_9227] at hx
  rw [aux_eq_lem_3454, aux_sym_6445.aux_eq_lem_6377]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem finrank_ne_zero_lem_3 :
    (SchemeGaloisNs.aux_sym_34 (e '' K)).index ≠ 0 ∧ (SchemeGaloisNs.aux_sym_34 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ SchemeGaloisNs.aux_sym_34 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K aux_sym_4014)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem aux_lem_13418 : numberFieldFinrankComputableDef_8 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_linear_map_eq_zero_lem (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ := number_field_finrank_le_lem_18 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) h_step_21241
  obtain ⟨L, _, le₂, aux_sym_5474, fix⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))).comp (AuxNs1944.aux_sym_81 le₁)) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ h_step_21241).2.le.trans (Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.aux_decl_200 (le₁.trans le₂) fun γ => lift _ ⟨(fix (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, aux_sym_5846, aux_sym_5944⟩ := aux_lem_8969 Y
  choose! a ha using k.aux_sym_1139
  refine ⟨_, Z, finrank_ne_zero_lem_3.1, finrank_ne_zero_lem_3.2.trans (aux_sym_5474.trans (Nat.mul_le_mul_left _ (aux_sym_3360.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => aux_sym_5944 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, aux_sym_5846, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end AuxNs4304
