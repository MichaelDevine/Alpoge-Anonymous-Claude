import Proofs.NumberField.NumberFieldMatrixFinrankEq22
import Proofs.Matrix.MatrixSubmoduleSubgroup4
import Proofs.Matrix.MatrixDetSubmoduleEq12

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module

variable {K M : intermediateFieldDef_80} [NumberField K] [NumberField M] {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ}

theorem matrix_linear_map_eq_zero_lem {A : AuxNs4790 K} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
    {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : AuxNs4048.AuxNs872 A X π) (q : n ≃ AuxNs4048.auxDef_8038
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → auxDef_12653 n →ₗ[ℚ] _) (l : ℕ) (ψ : auxDef_12653 (Fin g) →ₗ[ℚ] _),
      AuxNs4048.AuxNs6550 X π W φ l ∧
      (∀ γ, AuxNs4048.auxDef_1408 A ε γ → AuxNs4048.linearMapDef_119 ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ auxDef_6338 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := AuxNs4048.aux_mem_lem_2536 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, AuxNs628 W ∧ matrixComplexDef_184 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_17 z.sp
    obtain ⟨-, s, w₂⟩ :=
      det_ne_zero_of_linear_map_lem (aux_lem_16229 fun _ : Fin 8 =>
      X.aux_sym_5355.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_10426 a) :)⟩
  have rr : ∀ a, linearMapDef_72 q.symm (linearMapDef_72 q a) = a := aux_eq_lem_4699 q.symm
  let φ (i : Fin 8) := (linearMapDef_21 i ∘ₗ T.toLinearMap) ∘ₗ linearMapDef_72 q.symm
  have pi : ∀ i a, φ i (linearMapDef_72 q (T.symm a)) = linearMapDef_21 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ auxDef_6338 _ := fun a o => by
    simpa only [aux_eq_lem_4699] using aux_mem_lem_509 q
      (z.low (linearMapDef_72 q.symm a) o)
  have up : ∀ a ∈ auxDef_6338 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (aux_mem_lem_509 q.symm k) i
  have l1 : matrixComplexDef_184 (W.submatrix q q) W (linearMapDef_72 q.symm) := by
    simpa using AuxNs4048.of_matrix_complex_lem_27 q.symm (W.submatrix q q)
  have iso : AuxNs2145 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => of_matrix_linear_map_lem_9 l1 (of_matrix_linear_map_lem_9 lin (aux_lem_20010 i)),
    fun a b => ((sum_eq_lem_471 _ _).symm.trans (z.sp _ _)).trans
      (aux_eq_lem_12145 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, linearMapDef_72 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_60
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, aux_lem_26622 q w, iso, fun x => ⟨_, fun i => pi i (auxDef_7158 x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.linear_map_ne_zero_lem_2 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨linearMapDef_72 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_40 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ linearMapDef_72 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, eq_of_linear_map_lem_35]
      rfl
    · have := aux_mem_lem_509 q (k N U d u (linearMapDef_72 q.symm a) (by
        rw [← map_nsmul]; exact aux_mem_lem_509 q.symm o))
      rwa [map_sub, aux_eq_lem_4699] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, aux_eq_lem_703, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using aux_mem_lem_509 q.symm o

theorem aux_eq_lem_3023 (Y : MatrixRingHomComplexStruct2 K e ε (Fin g)) :
    ∃ X : AuxNs3983 g 1 (ringHomSubgroupDef (e '' K)),
    X.lattice = auxDef_6338 _ ∧ ∀ a : auxDef_12653 (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : auxDef_12653 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 := by
  choose s hs using fun σ : ringHomSubgroupDef (e '' K) =>
    eq_of_ring_hom_complex_lem_22 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : ringHomSubgroupDef (e '' K) →* auxDef_8156 K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, linearMapDef_105 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ auxDef_6338 _ →
      AuxNs3684 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ auxDef_6338 _ ∧ ∃ l ∈ auxDef_6338 _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.aux_sym_7835.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : auxDef_12653 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (aux_ne_zero_lem_279 Y.aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  let F (a : auxDef_5114 (Fin g)) := Y.c⁻¹ * matrixComplexDef_110 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (aux_sym_10426 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.aux_sym_5355.aux_sym_5344, aux_eq_lem_5706]
    rfl
  have form : AuxNs3529 Y.Ω (auxDef_6338 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.aux_sym_5355.sg.aux_lem_17611
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complex_eq_lem_749, complex_eq_lem_556, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := aux_iff_lem_353.1 hl
    have := congrFun (aux_eq_lem_16592 Y.aux_sym_5355.sg m) ((2 : ℝ) • a)
    simp only [F, aux_decl_655, hm, smul_add, aux_eq_lem_8181,
      aux_eq_lem_14144] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, auxDef_6338 _, Y.Φ.comp res, Y.aux_sym_5355.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_182 a
    obtain ⟨n, n₀, hn⟩ := aux_ne_zero_lem_182 b
    replace hm := aux_mem_lem_365 (dvd_mul_right m n) hm
    replace hn := aux_mem_lem_365 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨aux_sym_692, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := aux_eq_lem_8726 hl ub
    obtain ⟨y, hy⟩ := aux_eq_lem_8726 aux_sym_692 hl'
    obtain ⟨z, hz⟩ := aux_eq_lem_8726 hl hl'
    rw [← Y.aux_sym_5355.ex, hs, (act.2 a (aux_mem_lem_365 (dvd_mul_right _ _) hm)).2 b
      (aux_mem_lem_365 (dvd_mul_right _ _) hn), Y.aux_sym_5355.ex]
    generalize m * n = N at hx hy
    refine (eq_of_complex_lem_233 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [auxDef_2073, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := aux_ne_zero_lem_279 Y.aux_sym_5355 0
    obtain ⟨a, ha⟩ := aux_eq_lem_14413 two_ne_zero (auxDef_8180 b)
    exact hb (by rw [ha]; simp [auxDef_11566,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := aux_ne_zero_lem_182 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨aux_sym_692, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := aux_eq_lem_8726 hl aux_sym_692
  rw [value, hs,
    (act.2 _ (aux_mem_lem_365 (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (aux_sym_10426 (U a)), aux_decl_655,
      aux_eq_lem_2824, eq_of_complex_lem_233 (t := 0) (4 * x), aux_eq_lem_15405,
    one_mul]
  replace hx := (aux_eq_lem_5770 _ _).trans (congrArg _ hx)
  rw [aux_eq_lem_5706, aux_eq_lem_14144] at hx
  rw [aux_eq_lem_5706, aux_eq_lem_8181]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem finrank_ne_zero_lem_3 :
    (ringHomSubgroupDef (e '' K)).index ≠ 0 ∧ (ringHomSubgroupDef (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ ringHomSubgroupDef (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K auxDef_6726)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem aux_lem_13418 : numberFieldFinrankComputableDef_8 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : auxDef_6726 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, π, k⟩ :=
    AuxNs4048.number_field_exists_lem_5 (g := auxDef_10826 A) (AuxNs4048.auxDef_3296 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := matrix_linear_map_eq_zero_lem (n := Fin (8 * auxDef_10826 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, -⟩ :=
    AuxNs5712.number_field_finrank_le_lem_18 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, complexExpDef_7, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := aux_lem_23560 aux_lem_20477
    (AuxNs4048.auxDef_3296 A) h_step_21241
  obtain ⟨L, _, le₂, aux_sym_5474, fix⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 (AuxNs4048.auxDef_3296 A))).comp
      (aux_decl_105 le₁)) fin
    ((aux_lem_20477 _ (AuxNs4048.auxDef_3296 A) _ h_step_21241).2.le.trans
      (Nat.pow_le_pow_right h_step_21241.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((finset_eq_lem_53 fin).imp fun S k γ => k (aux_decl_105 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.aux_decl_200 (le₁.trans le₂) fun γ => lift _ ⟨(fix (aux_decl_105 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, aux_sym_5846, aux_sym_5944⟩ := aux_eq_lem_3023 Y
  choose! a ha using k.aux_sym_1139
  refine ⟨_, Z, finrank_ne_zero_lem_3.1, finrank_ne_zero_lem_3.2.trans (aux_sym_5474.trans (Nat.mul_le_mul_left _ (aux_sym_3360.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => aux_sym_5944 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, aux_sym_5846, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem AuxNs3983.aux_decl_258 (X : AuxNs3983 g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : AuxNs628 W) {ι : Type} [Fintype ι]
    {φ : ι → auxDef_12653 (Fin h) →ₗ[ℚ] auxDef_12653 (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      matrixComplexDef_131 X.Ω (aux_sym_10426 (φ i a)) = N *ᵥ matrixComplexDef_131 W (aux_sym_10426 a))
        (isometry : ∀ a b, ∑ i, auxDef_2073 (φ i a) (φ i b) = auxDef_2073 a b)
    {L : AddSubgroup (auxDef_12653 (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (auxDef_12653 (Fin h) ⧸ L)} (h_step_52826 : ∀ a a' : auxDef_12653 (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : auxDef_12653 (Fin g)) = (l • φ i a' : auxDef_12653 (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', AuxNs3684 u n a a' → AuxNs3684 u n b b' →
      σ.1 (complexExpDef_7 (auxDef_2073 a b : ℚ)) = complexExpDef_7 (auxDef_2073 a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', AuxNs3529 W L (r ^ 2) F ∧ AuxNs3529 W L (r ^ 2) F' ∧
        AuxNs2310 σ.1 u F F' := by
  have power (f : ι → ℂ) : complexExpDef_7 (∑ i, f i) = ∏ i, complexExpDef_7 (f i) := by
    rw [complexExpDef_7, Finset.mul_sum, Complex.exp_sum]
    rfl
  have aux_sym_8187 (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : AuxNs3684 u ((∏ i, n i) * l) a a')
    (i) :
      AuxNs3684 (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine AuxNs3684.aux_sym_339 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [AuxNs3684, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, h_step_52826 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using aux_sym_8187 n n₀ 1 ha i) (by
      simpa using aux_sym_8187 n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (aux_eq_zero_lem_960 X.aux_sym_5808 hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (aux_ne_zero_lem_182 t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.aux_lem_10226 σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := AuxNs3684.aux_sym_339 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [AuxNs3684, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => eq_of_linear_map_lem_28 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * auxDef_850 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * auxDef_850 x
    y :=
    aux_lem_33020.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * auxDef_850 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * auxDef_850 x y)
      (isClosed_eq (by unfold auxDef_850; fun_prop) (by
        unfold auxDef_850; fun_prop)) (fun a b => by
        simp only [hT, aux_eq_lem_5770]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [aux_eq_lem_7429, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : AuxNs3529 X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      AuxNs3529 W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 x) G (T i a) := by
    have small := AuxNs3529.aux_decl_183 (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.aux_sym_5808
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := aux_eq_lem_10841 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, aux_eq_lem_7429,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨AuxNs4011.aux_decl_100 hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.aux_sym_5808) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => aux_lem_33020.induction_on (p := fun x =>
        matrixComplexDef_131 X.Ω (T i x) =
        ((m * l) • A i) *ᵥ matrixComplexDef_131 W x) x (isClosed_eq (by
          unfold matrixComplexDef_131 complexDef_592; fun_prop) (by
            unfold matrixComplexDef_131 complexDef_592; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' aux_sym_10426 aux_eq_lem_2824) _ _)
    rw [aux_decl_655, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (ne_zero_of_complex_lem_14 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => aux_lem_28954 hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (aux_sym_8187 n n₀ _ ha i)

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g : ℕ}

private def aux_sym_97 (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] auxDef_12653 (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem eq_of_matrix_complex_lem_117 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    matrixComplexDef_131 Ω (aux_sym_10426 (aux_sym_97 g x)) = matrixComplexDef_84 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem aux_eq_lem_15682 (x y) :
    auxDef_2073 (aux_sym_97 g x) (aux_sym_97 g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [aux_sym_97, auxDef_2073, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem aux_iff_lem_1774 {x} : aux_sym_97 g x ∈ auxDef_6338 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [auxDef_6338, aux_sym_97, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem matrix_linear_map_lt_lem {Ω N : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs628 Ω)
    {p : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)}
    (linear : ∀ a, matrixComplexDef_131 Ω (aux_sym_10426 (p a)) = N *ᵥ matrixComplexDef_131 Ω (aux_sym_10426 a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ auxDef_6338 _, d • p l ∈ auxDef_6338 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : auxDef_12653 (Fin h) →ₗ[ℚ] auxDef_12653 (Fin g))
      (ψ : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin h)), AuxNs628 W ∧
        (∀ a, matrixComplexDef_131 Ω (aux_sym_10426 (φ a)) = M *ᵥ matrixComplexDef_131 W (aux_sym_10426 a)) ∧
      (∀ a b, auxDef_2073 (φ a) (φ b) = auxDef_2073 a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ auxDef_6338 _ → a ∈ auxDef_6338 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, aux_sym_97 g (E *ᵥ x) = p (aux_sym_97 g x) :=
    ⟨LinearMap.toMatrix' ((aux_sym_97 g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (aux_iff_lem_1774 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (aux_iff_lem_1774.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have aux_sym_8258 : E * E = E := ext_iff_mulVec.2 fun x => (aux_sym_97 g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    matrix_complex_le_of_ring_hom_lem (Rat.castHom ℂ)
    (N := N) (e := e) h_step_54887 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, aux_sym_8258, Nat.cast_smul_eq_nsmul])) (by
      have : matrixComplexDef_84 Ω * E.map ((↑) : ℚ → ℂ) = N * matrixComplexDef_84 Ω := by
        ext a b
        have := linear (aux_sym_97 g (Pi.single b 1))
        rw [← hE, eq_of_matrix_complex_lem_117, eq_of_matrix_complex_lem_117, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, aux_sym_97 g ∘ₗ Φ.mulVecLin ∘ₗ (aux_sym_97 h).symm,
    aux_sym_97 h ∘ₗ Ψ.mulVecLin ∘ₗ (aux_sym_97 g).symm, hW, (aux_sym_97 h).surjective.forall.2 fun x => ?_,
    (aux_sym_97 h).surjective.forall₂.2 fun x y => ?_, (aux_sym_97 g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (aux_sym_97 h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((aux_sym_97 h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, eq_of_matrix_complex_lem_117,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, aux_eq_lem_15682]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (aux_iff_lem_1774 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact aux_iff_lem_1774.2 (int x n hn)

theorem aux_lem_17797 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (aux_sym_940 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using aux_sym_940
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem aux_lem_23054 : auxDef_6425 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ auxDef_6338 (Fin g)) : (c * k) • p l ∈ auxDef_6338 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    matrix_linear_map_lt_lem X.aux_sym_5808 hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : auxDef_12653 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := aux_lem_17797 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.aux_sym_940 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.aux_decl_258 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (aux_mem_lem_899 fun m hm =>
      (aux_eq_lem_5783 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, aux_eq_lem_9292, hp.adjoint, keep, aux_eq_lem_7463]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end AuxNs4304

end
