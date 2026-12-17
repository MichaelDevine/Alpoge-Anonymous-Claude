import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq24

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_sym_7831 {ι : Type} (P : (ι → ℤ) → Prop) (h : ∀ n, P n → ∃ m, P m ∧ ∀ i, n i = 2 * m i) (n : ι → ℤ)
    (hn : P n) (i : ι) : n i = 0 := by
  have k : ∀ k : ℕ, ∀ n, P n → (2 : ℤ) ^ k ∣ n i := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro n hn
      obtain ⟨m, hm, e⟩ := h n hn
      rw [e, pow_succ']; exact mul_dvd_mul_left 2 (ih m hm)
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (k (n i).natAbs n hn) ?_
  rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self

theorem aux_sym_10146 (aux_sym_5918 : matrixDef_101) : aux_sym_6164 := by
  intro g u aux_sym_6375 inv U U' k
  refine ⟨?_, fun h_step_3945 k' N hN A hA => ?_, fun N hN A hA => ?_⟩
  · let b := Module.finBasis ℚ U
    choose D hD A eA using fun i => aux_lem_509 (b i : AuxNs196 g ℚ)
    choose l hl using fun i => LinearMap.exists_extend (b.coord i)
    choose F hF r hr using fun i => sum_lt_lem_19 (l i)
    have aux_sym_1137 : 0 < 2 * ∏ i, F i * D i := Nat.mul_pos two_pos (Finset.prod_pos fun i _ => Nat.mul_pos (hF i) (hD i))
    choose B hB aux_sym_519 using fun i => k _ aux_sym_1137 (A i) (eA i ▸ U.smul_mem _ (b i).2)
    obtain ⟨v, aux_sym_6589⟩ := inv _ aux_sym_1137
    have z := aux_sym_7831 (fun n => ∑ i, n i • B i = 0) fun n hn => by
      have c : AuxNs1940 (2 * ∏ i, F i * D i) (∑ i, n i • A i) 0 := by
        have e := aux_sym_4059.1 (aux_lem_10874 aux_sym_6589)
        have e' := congrArg (fun z => aux_sym_3555 (2 * ∏ i, F i * D i) (v * (z * u (2 * ∏ i, F i * D i)))) hn
        have e'' := fun i => aux_sym_4059.1 (aux_sym_519 i)
        rw [aux_sym_4059]
        simp only [map_mul, map_one, map_sum, map_zsmul, map_zero, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
          mul_smul_comm, zero_mul, mul_zero] at e e' e'' ⊢
        simpa only [← e'', ← mul_assoc, e, one_mul] using e'
      obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_1022 c
      have ev : ∀ i, ∃ m, n i = 2 * m := fun i => by
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun i => F i * D i) (Finset.mem_univ i)
        have e := congrArg (fun z => l i (aux_sym_345 z)) aux_sym_5944
        have lb : ∀ j, l i (b j : AuxNs196 g ℚ) = if j = i then 1 else 0 := fun j => by
          have := LinearMap.congr_fun (hl i) (b j)
          simpa [Finsupp.single_apply] using this
        simp only [sum_eq_of_finset_lem_26, aux_eq_lem_8133, eA, map_sum, map_smul, lb, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ht] at e
        refine ⟨t * ∑ p, r i p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
        rw [Int.cast_mul, Int.cast_mul, ← hr i Z]
        refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (hD i).ne') ?_
        rw [e]; push_cast; ring
      choose m hm using ev
      refine ⟨m, ?_, hm⟩
      simp only [hm, mul_smul, ← Finset.smul_sum] at hn
      exact (smul_eq_zero.1 hn).resolve_left two_ne_zero
    have li : LinearIndependent ℚ fun i => (⟨aux_sym_345 (B i), hB i⟩ : U') := by
      refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
      obtain ⟨E, hE, n, hn⟩ := aux_lem_739 c
      have hc' : ∑ i, c i • aux_sym_345 (B i) = 0 := by simpa using congrArg Subtype.val hc
      have := z n (aux_sym_5009 (by
        simp only [sum_eq_of_finset_lem_26, aux_eq_lem_8133, ← hn, mul_smul, ← Finset.smul_sum, hc', smul_zero]
        ext i j; simp [aux_sym_345])) i
      have e := hn i
      rw [this, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 hE.ne')
    simpa using li.fintype_card_le_finrank
  · have : ∀ K, ∃ v, 0 < K → AuxNs1940 K (u K * v) 1 := fun K => by
      by_cases h : 0 < K
      · exact (inv K h).imp fun _ a _ => a
      · exact ⟨0, fun a => absurd a h⟩
    choose v aux_sym_6589 using this
    obtain ⟨D, hD, h⟩ := aux_sym_3679 aux_sym_5918 {(LinearMap.id, U'), (LinearMap.id, h_step_3945)} (fun K => u K * A * v K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k K hK A hA; aux_mem_lem_52 (aux_sym_6589 K hK) a b⟩
      · exact ⟨1, one_pos, fun K hK => let ⟨_, a, b⟩ := k' K hK A hA; aux_mem_lem_52 (aux_sym_6589 K hK) a b⟩)
    obtain ⟨C, hC, aux_sym_6769⟩ := h N hN
    exact ⟨C, ⟨hC _ (Or.inl rfl), hC _ (Or.inr rfl)⟩,
      aux_decl_16 aux_sym_6375 (Nat.mul_pos hD hN) (Dvd.intro_left D rfl) (aux_sym_6589 _ (Nat.mul_pos hD hN)) aux_sym_6769⟩
  · have key : ∀ Y ∈ Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A}, ∃ D : ℕ, 0 < D ∧ ∃ Y₀,
        aux_sym_345 Y₀ = (D : ℚ) • Y ∧ ∀ K, 0 < K → ∃ C, aux_sym_345 C ∈ Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} ∧
          AuxNs1940 K (u K * Y₀) (C * u K) := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y hY =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hY
        obtain ⟨D, hD, a₀, aux_sym_10896⟩ := aux_lem_509 a
        obtain ⟨E, hE, b₀, aux_sym_8738⟩ := aux_lem_509 b
        refine ⟨D * E, Nat.mul_pos hD hE, a₀ * b₀ - b₀ * a₀, ?_, fun K hK => ?_⟩
        · simp only [aux_eq_lem_11200, aux_sym_2869, aux_sym_10896, aux_sym_8738, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub, Nat.cast_mul,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', aux_sym_741⟩ := k K hK a₀ (aux_sym_10896 ▸ U.smul_mem _ ha)
          obtain ⟨b', hb', aux_sym_3044⟩ := k K hK b₀ (aux_sym_8738 ▸ U.smul_mem _ hb)
          refine ⟨a' * b' - b' * a', Submodule.subset_span ⟨_, ha', _, hb', by rw [aux_eq_lem_11200, aux_sym_2869, aux_sym_2869]⟩, ?_⟩
          rw [aux_sym_4059] at *
          simp only [map_mul, map_sub, mul_sub, sub_mul] at *
          rw [← mul_assoc, ← mul_assoc, aux_sym_741, aux_sym_3044, mul_assoc, mul_assoc, aux_sym_741, aux_sym_3044, mul_assoc, mul_assoc]
      | zero => exact ⟨1, one_pos, 0, by ext i j; simp [aux_sym_345], fun K _ =>
          ⟨0, by rw [show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 by ext i j; simp [aux_sym_345]]; exact Submodule.zero_mem _, by
            rw [mul_zero, zero_mul]; exact aux_sym_7878 _ _⟩⟩
      | add a b _ _ ha hb =>
        obtain ⟨D, hD, a₀, aux_sym_10896, ha⟩ := ha
        obtain ⟨E, hE, b₀, aux_sym_8738, hb⟩ := hb
        refine ⟨D * E, Nat.mul_pos hD hE, (E : ℤ) • a₀ + (D : ℤ) • b₀, ?_, fun K hK => ?_⟩
        · simp only [aux_eq_lem_7101, aux_eq_lem_8133, aux_sym_10896, aux_sym_8738, smul_smul, smul_add, Nat.cast_mul, Int.cast_natCast,
            mul_comm (E : ℚ) D]
        · obtain ⟨a', ha', aux_sym_741⟩ := ha K hK
          obtain ⟨b', hb', aux_sym_3044⟩ := hb K hK
          refine ⟨(E : ℤ) • a' + (D : ℤ) • b', ?_, ?_⟩
          · rw [aux_eq_lem_7101, aux_eq_lem_8133, aux_eq_lem_8133]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ hb')
          · rw [aux_sym_4059] at *
            simp only [map_mul, map_add, map_zsmul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at *
            rw [aux_sym_741, aux_sym_3044]
      | smul q a _ ha =>
        obtain ⟨D, hD, a₀, aux_sym_10896, ha⟩ := ha
        refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, q.num • a₀, ?_, fun K hK => ?_⟩
        · rw [aux_eq_lem_8133, aux_sym_10896, smul_smul, smul_smul, ← Rat.mul_den_eq_num]; congr 1; push_cast; ring
        · obtain ⟨a', ha', aux_sym_741⟩ := ha K hK
          refine ⟨q.num • a', by rw [aux_eq_lem_8133]; exact Submodule.smul_mem _ _ ha', ?_⟩
          rw [aux_sym_4059] at *
          simp only [map_mul, map_zsmul, mul_smul_comm, smul_mul_assoc] at *
          rw [aux_sym_741]
    obtain ⟨D, hD, Y₀, e, h⟩ := key _ hA
    obtain rfl : Y₀ = (D : ℤ) • A := aux_sym_5009 (by rw [e, aux_eq_lem_8133, Int.cast_natCast])
    have p := Nat.mul_pos hD hN
    obtain ⟨C, hC, aux_sym_6769⟩ := h _ p
    obtain ⟨v, aux_sym_6589⟩ := inv _ p
    obtain ⟨B, rfl, hB⟩ := aux_sym_3186 hD (aux_sym_7137 (Dvd.intro N rfl) aux_sym_6589) aux_sym_6769
    rw [aux_eq_lem_8133, Int.cast_natCast] at hC
    have c := aux_sym_6375 N _ p (Dvd.intro_left D rfl)
    exact ⟨B, aux_sym_10131 hD hC, aux_sym_10467 (aux_sym_10034 c (aux_sym_7878 _ _))
      (aux_sym_10467 hB (aux_sym_10034 (aux_sym_7878 _ _) (aux_lem_27892 c)))⟩

theorem aux_lem_32162 (a b : ℂ) : ex (a + b) = ex a * ex b := by unfold ex; rw [mul_add, Complex.exp_add]
theorem aux_lem_5761 (n : ℤ) : ex n = 1 := by unfold ex; rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n

theorem aux_lem_19766 : complexSumDef_75 := by
  intro g
  refine ⟨fun τ y m => ?_, fun M M' hM' ⟨k, hk⟩ => ?_⟩
  · unfold aux_sym_5344
    rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
    refine tsum_congr fun n => ?_
    have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℚ) : ℂ)) =
        fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
      funext j; simp
    simp only []
    rw [e, ← aux_lem_32162, ← mul_one (ex (_ + (_ - _))), ← aux_lem_5761 (∑ j, n j * m (.inl j)), ← aux_lem_32162]
    congr 1
    generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
    simp only [dotProduct, Finset.sum_div]
    push_cast
    rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · subst hk
    have aux_sym_5270 : 0 < k := Nat.pos_of_mul_pos_left hM'
    let e : aux_sym_6119 g M → aux_sym_6119 g (M * k) := fun c i => ⟨c i * k, Nat.mul_lt_mul_of_pos_right (c i).2 aux_sym_5270⟩
    have he : ∀ τ : aux_sym_3628 g, aux_sym_9136 (M * k) τ ∘ e = aux_sym_9136 M τ := fun τ => by
      funext c
      simp only [Function.comp, aux_sym_9136, e]
      congr 1; funext i; push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 aux_sym_5270.ne')
    constructor
    · rintro _ ⟨d, P, hP, -, rfl⟩
      exact ⟨d, rename e P, hP.rename_isHomogeneous, fun _ => trivial, by simp only [eval_rename, he]⟩
    · refine Subgroup.closure_mono fun γ h τ hτ => ?_
      obtain ⟨s, hs, h⟩ := h τ hτ
      exact ⟨s, hs, by rw [← he, ← he, h]; rfl⟩

theorem of_mvpoly_lem_378 {κ : Type} [Fintype κ] {k : ℕ} {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous k) (f : ℂ →+* ℂ)
    (s : ℂ) (z : κ → ℂ) : eval₂ f (fun i => s * z i) P = s ^ k * eval₂ f z P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    have := hP (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem aux_lem_17960 (t0 : complexSumDef_75) (τ : aux_sym_3628 g) {M : ℕ} (hM : 0 < M) {w w' : aux_sym_6975 g → ℤ}
    (h : ∀ i, ((2 * M ^ 2 : ℕ) : ℤ) ∣ w' i - w i) : (aux_sym_5344 τ fun i => (w' i : ℚ) / M) = aux_sym_5344 τ fun i => (w i : ℚ) / M := by
  choose k hk using h
  have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have m1 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e : (fun i => (w' i : ℚ) / M) = fun i => (w i : ℚ) / M + ((2 * M * k i : ℤ) : ℚ) := by
    funext i
    rw [eq_add_of_sub_eq' (hk i)]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (w i : ℚ) / M) fun i => 2 * M * k i]
  convert one_mul _
  rw [← aux_lem_5761 (∑ j, (w (.inl j) * k (.inr j) - w (.inr j) * k (.inl j) + 2 * M ^ 2 * k (.inl j) * k (.inr j)))]
  congr 1
  rw [Finset.sum_div]; push_cast
  exact Finset.sum_congr rfl fun j _ => by field_simp

theorem aux_sym_173 (t0 : complexSumDef_75) (aux_sym_1654 : auxDef_2370) (c0 : AuxNs195) : AuxNs335 := by
  have fwd : ∀ g σ (u : ℕ → AuxNs196 g ℤ) (M N : ℕ), 0 < N → 2 * M ^ 2 ∣ N → ∀ f ∈ complexDef_327 M, ∃ f' ∈ complexDef_327 M,
      ∀ x x', aux_sym_2561 σ u N x x' → (f x = 0 ↔ f' x' = 0) := by
    rintro g σ u M N hN d _ ⟨k, P, hP, -, rfl⟩
    have hM : 0 < M := Nat.pos_of_ne_zero fun h => by simp [h] at d; omega
    have red : ∀ w : aux_sym_6975 g → ℤ, ∃ (c : aux_sym_6119 g M) (ζ : ℂ), ∀ τ : aux_sym_3628 g, (aux_sym_5344 τ fun i => (w i : ℚ) / M) = ζ * aux_sym_9136 M τ c := by
      intro w
      have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
      have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
      refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
        Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
      congr 1; funext i
      have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
      have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
      rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      field_simp
    choose π ζ hπ using fun c : aux_sym_6119 g M => red (u N *ᵥ fun i => ((c i : ℕ) : ℤ))
    refine ⟨_, ⟨1 * k, eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P,
      hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _, fun _ => trivial, rfl⟩, ?_⟩
    rintro x x' ⟨v, mv, aux_sym_3836⟩
    obtain ⟨κ, hκ, val⟩ := mv.val
    have e : (σ : ℂ →+* ℂ) ∘ aux_sym_9136 M x = fun c => κ * (ζ c * aux_sym_9136 M x' (π c)) := by
      funext c
      have := val M N hN d fun i => ((c i : ℕ) : ℤ)
      simp only [Int.cast_natCast] at this
      rw [← hπ, ← aux_lem_17960 t0 x' hM (w' := v N *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
      · exact this
      · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (aux_sym_7137 d aux_sym_3836 i j).mul_right _
    have e1 : σ (eval (aux_sym_9136 M x) P) = κ ^ k * eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * aux_sym_9136 M x' (π c)) P := by
      rw [← of_mvpoly_lem_378 hP, ← e]
      exact eval₂_comp_left (σ : ℂ →+* ℂ) (RingHom.id ℂ) (aux_sym_9136 M x) P
    have e2 : eval (aux_sym_9136 M x') (eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun c => C (ζ c) * X (π c)) P) =
        eval₂ (σ : ℂ →+* ℂ) (fun c => ζ c * aux_sym_9136 M x' (π c)) P := by
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp
      · funext c; simp
    simp only []
    rw [e2, ← map_eq_zero_iff σ σ.injective, e1, mul_eq_zero, or_iff_right (pow_ne_zero k hκ)]
  intro g σ τ τ' u M N mk hN d
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  refine ⟨fun a b ⟨_, m, _⟩ => ⟨m.src, m.tgt⟩, aux_sym_1654 g σ τ τ' u mk N hN, fun b hb => ?_, fwd g σ u M N hN d,
    fun f' hf' => ?_⟩
  · obtain ⟨a, h⟩ := aux_sym_1654 g σ.symm τ' τ u' mk' N hN b hb
    exact ⟨a, ((hu' N hN).2.2 a b).2 h⟩
  · obtain ⟨f, hf, h⟩ := fwd g σ.symm u' M N hN d f' hf'
    exact ⟨f, hf, fun a b r => (h b a (((hu' N hN).2.2 a b).1 r)).symm⟩

end aux_sym_918
end aux_sym_9078
