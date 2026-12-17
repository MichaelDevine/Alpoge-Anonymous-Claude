import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq11
import Proofs.Galois.GaloisIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5970
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem aux_le_lem_9830 {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem aux_sym_4571 (f : AuxNs15 k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := AuxNs6253.aux_exists_lem_105 f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem aux_lem_27920 (n : U ≠ ⊥) (g : auxDef_3098 k (U' : Set K)) : auxDef_3098 k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, aux_sym_9440, b, aux_sym_9404, e⟩ => ⟨_, Submodule.mul_mem_mul m aux_sym_9440, _, Submodule.mul_mem_mul m aux_sym_9404, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem aux_lem_25430 (n : U ≠ ⊥) (g : auxDef_3098 k (U : Set K)) {j : ℕ} (h : 0 < j) : auxDef_3098 k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact aux_lem_27920 (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem aux_mem_lem_1439 {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : aux_decl_349 τ u c ∈ aux_sym_4509 τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem aux_mem_lem_2103 {S : Set K} {u : K} (h : u ∈ S) : C u ∈ aux_sym_4509 τ S := by
  simpa [aux_decl_349] using aux_mem_lem_1439 (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem aux_lem_12812 {s s' : MvPowerSeries σ K} (h : s ∈ aux_sym_4509 τ (U : Set K)) (h' : s' ∈ aux_sym_4509 τ (U' : Set K)) : s * s' ∈ aux_sym_4509 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : aux_decl_349 τ u c * aux_decl_349 τ u' c' = aux_decl_349 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [aux_decl_349, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact aux_mem_lem_1439 (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem aux_lem_21709 {s : MvPowerSeries σ K} (h : s ∈ aux_sym_4509 τ (U : Set K)) (i : ℕ) : s ^ i ∈ aux_sym_4509 τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact aux_mem_lem_2103 (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact aux_lem_12812 ih h
theorem aux_le_lem_4686 [LinearOrder σ] {T j : ℕ} (h : AuxNs6869 τ U T) (aux_sym_3336 : 0 < j) : ∀ γ ∈ coeffDef_5 τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j aux_sym_3336 s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem aux_lem_3758 (j : ℕ) : aux_sym_332 F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [aux_sym_332, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def aux_sym_5702 (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (aux_sym_10741 : finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_10207) (aux_sym_3273 : auxDef_11856) (cn : eventuallyDef_6) [CharZero k] (f : AuxNs15 k K) (aux_sym_3431 : AuxNs360 k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : aux_decl_553 t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : auxDef_3098 k (U : Set K)) (a0 : 0 < a) (is : submoduleAlgHomSumDef τ U a) (cp : AuxNs6869 τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * aux_sym_5702 n₀) * N := by
  have := aux_sym_7755 k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := aux_sym_3273 k F K f aux_sym_3431 _ t D τ U ty fg a is
  have aux_sym_2855 : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have h_step_2854 : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((aux_sym_10741 F K _ n₀ h_step_2854 hd).2 aux_sym_2855).and_eventually ((cn k F K f aux_sym_3431 _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (aux_lem_25430 ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (aux_sym_5702 n₀)))).exists
  have aux_sym_3336 : 0 < j := (Nat.zero_le _).trans_lt h₃
  have aux_sym_2926 := aux_le_lem_4686 cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at aux_sym_2926
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset aux_sym_2926)).trans (Nat.mul_le_mul_left _ ((aux_lem_3758 _).le.trans h₁))
  have aux_sym_6612 : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (h_step_2854.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j aux_sym_2855 (Submodule.finrank_eq_zero.1 z)
  rw [aux_lem_3758, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ aux_sym_6612)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have aux_sym_2105 : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := aux_le_lem_9830 (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := aux_sym_5702 n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos aux_sym_2105 aux_sym_3336])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ aux_sym_2105)) (by unfold aux_sym_5702; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (aux_sym_10406 k F K f aux_sym_3431 _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N aux_sym_2926 h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * aux_sym_5702 n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem aux_lem_26709 : aux_sym_9017.auxDef_3231 := by
  intro aux_sym_7649 aux_sym_8814 aux_sym_10741 aux_sym_10406 ord aux_sym_10411 aux_sym_3273 cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * aux_sym_5702 n₀)), fun k K _ _ _ _ f aux_sym_3431 n hn aux_sym_7125 U B b i fU aux_sym_10569 aux_sym_6050 aux_sym_9892 aux_sym_3389 i0 hb => ?_⟩
  obtain ⟨n', t, ht, e⟩ := aux_sym_4571 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans aux_sym_7125)
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (aux_sym_8814.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_step_2333⟩ := (ord k K aux_sym_3431 _ t D τ U ty fU).1 b hb
  obtain ⟨β, aux_sym_1920, h_step_31829⟩ := B.exists_mem_ne_zero_of_ne_bot aux_sym_6050
  have aux_sym_6170 : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_step_50721 : U ^ i * B ≠ ⊥ := mul_ne_zero aux_sym_6170 aux_sym_6050
  have aux_sym_3082 := (fU.pow i).mul aux_sym_10569
  obtain ⟨j, aux_sym_3336, a, ha, cp, hs⟩ := (ord k K aux_sym_3431 _ t D τ _ ty aux_sym_3082).2.2 (b * i) (Nat.mul_pos aux_sym_3389 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, aux_lem_12812 (aux_lem_21709 ms i) (aux_mem_lem_2103 aux_sym_1920),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_step_31829 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_step_2333 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos aux_sym_3389 i0) aux_sym_3336).trans_le ha)
  obtain ⟨F, h_step_46425, aux_sym_10862, hF⟩ := aux_sym_10411 k K aux_sym_3431 _ t D τ _ ty (aux_sym_3082.pow j) a a0 hs
  have aux_sym_5389 : AuxNs15 k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.GaloisIntermediateFieldNs7.of_intermediate_field_lem_37 le_top f))
  obtain ⟨q, t', ht', e'⟩ := aux_sym_4571 aux_sym_5389
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_46425 (bot_unique fun x m => aux_sym_3431 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (aux_sym_7649 k F aux_sym_5389 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (aux_sym_8814.1 k F aux_sym_5389 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans aux_sym_7125).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, aux_sym_3409, l⟩ := low aux_sym_10741 aux_sym_10406 aux_sym_3273 cn f aux_sym_3431 ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (aux_sym_3082.pow j) (pow_ne_zero j h_step_50721)
    (aux_lem_25430 h_step_50721 (aux_lem_27920 aux_sym_6170 aux_sym_9892) aux_sym_3336) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_46425, aux_sym_10862, j * j', Nat.mul_pos aux_sym_3336 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * aux_sym_5702 n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end aux_sym_9017.AuxNs5970
