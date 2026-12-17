import Proofs.NumberField.NumberFieldMatrixDet10
import Proofs.NumberField.NumberFieldMatrixFinrankExists2
import Proofs.NumberField.NumberFieldMatrixFinrankIff
import Proofs.NumberField.NumberFieldMatrixDetEq3
import Proofs.Matrix.MatrixDetComplex49
import Proofs.Matrix.MatrixTraceLinearMap3

namespace AuxNs4304

theorem AuxNs3430.mono {g H H' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs3430 H Ω) (le : H ≤ H') : AuxNs3430 H' Ω :=
  have ⟨L, _, i, y, κ, e, d, k⟩ := h
  ⟨L, ‹_›, i, y, κ, e, d.trans le, k.trans (Nat.cast_le.2 le)⟩

section
open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField

theorem exists_of_number_field_finrank_lem_2 {K L : AuxStruct297} [NumberField K] [NumberField L] {e ε g D n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : AuxNs181 L, aux_decl_496 Y.Φ (AuxNs1944.aux_sym_81 le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ D)
    (hD : finrank ℚ L ≤ D)
    (aux_sym_4978 : ∀ (w : AuxNs5604 L) (E : AuxNs79 w) (γ : AuxNs181 L), n < E.p → ringHomPrimeNormDef_7 E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      aux_decl_496 Y.Φ (AuxNs1944.aux_sym_81 le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : numberFieldFinrankRingHomDef D n P) :
    ∃ Λ, P Λ ∧ linearMapComplexDef_27 Λ (auxDef_170 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := aux_sym_2264.aux_lem_16956 (Φ := Y.Φ.comp (AuxNs1944.aux_sym_81 le)) Y.aux_sym_5355 fun γ a _ o => by
    obtain ⟨c, q⟩ := aux_sym_7528.aux_eq_lem_1995 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := aux_sym_2264.complex_lem_375 Y.aux_sym_5355 a
    refine ⟨c, fun c0 => (aux_sym_2264.tor Y.aux_sym_5355).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : AuxNs372.dim B = g := (b₁.dim (aux_sym_2264.tor Y.aux_sym_5355)).trans (by simp)
  obtain ⟨a⟩ := aux_lem_22947 L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L aux_sym_4014))
  obtain ⟨T, hT⟩ := b₁.exp (aux_sym_2264.tor Y.aux_sym_5355) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hD hg hL (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : AuxNs79 w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.aux_iff_lem_249 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.aux_iff_lem_249 _).1 ((AuxNs79.aux_iff_lem_249 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (aux_sym_4978 w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]; rfl) o⟩⟩

def auxDef_12525 (b n : ℕ) : ℕ := auxDef_5965 b + n + 3 ^ (auxDef_5311 (auxDef_5965 b) * (n * n.factorial + n + 1))

theorem number_field_matrix_ne_zero_lem_6 (b n : ℕ) : numberFieldFinrankRingHomDef b n fun {g} Λ => ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, AuxNs6634 Λ Ω ∧
    (∀ M c, M ≠ 0 → 8 ∣ M → b ≤ c → M ≤ c → ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 (8 * g) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ auxDef_743 c ∧
        Real.log |(discr L : ℝ)| ≤ (auxDef_5311 (auxDef_743 c) * (n * n.factorial + n + 1) : ℕ)) ∧
    ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop, numberFieldFinrankRingHomDef (auxDef_5965 b) (auxDef_12525 b n) P →
      ∃ Λ', P Λ' ∧ linearMapComplexDef_27 Λ' (auxDef_170 (matrixComplexDef_25 Ω)) := by
  intro K _ A σ U t u hb hA hK good x
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, k⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim A) (aux_sym_3836 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ := aux_lem_6728 (n := Fin (8 * SchemeGaloisNs.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := matrix_complex_iff_of_linear_map_lem k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (aux_lem_14224 K (aux_sym_3836 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have aux_sym_4293 : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have aux_sym_1337 : Q * N = 1 := eq_of_matrix_complex_lem_294 (Λ := u.ker) aux_sym_4293 fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, aux_sym_1337, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun M c M₀ h_step_21241 hc hM => ?_, fun P hP => ?_⟩
  · obtain ⟨S, out, size⟩ := aux_lem_15662 K n
    obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (hb.trans hc) (hA.trans hc) M₀ hM h_step_21241
      (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) z (by omega) one_ne_zero (by omega)
      fun γ a b => z₁ γ ⟨b, a⟩
    exact ⟨L, inferInstance, y, e, deg, aux_sym_8326.trans (aux_le_lem_3028 hK size).2⟩
  obtain ⟨φ', z', aux_sym_4565⟩ := exists_of_number_field_matrix_lem z
  have aux_sym_3753 : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, aux_sym_3360, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) (by norm_num) aux_sym_3753
  have h_step_21241 : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) h_step_21241
  obtain ⟨K₂, _, le₂, aux_sym_5474, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))).comp (AuxNs1944.aux_sym_81 le₁)) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ h_step_21241).2.le.trans (Nat.pow_le_pow_right h_step_21241.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  obtain ⟨Y, h_step_54887, hY⟩ := aux_lem_5303 z' (le₁.trans le₂) fun γ =>
    aux_sym_4565 _ (z₁ _ ⟨(h_step_37264 (AuxNs1944.aux_sym_81 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, h_step_29018, h_step_55231, h_step_14713⟩ := number_field_finrank_iff_of_finset_lem Y.Φ (aux_eq_zero_lem_1411 h32).1 ((aux_eq_zero_lem_1411 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * b) by omega))) (Y.aux_sym_7835.cont _ h32)
  have deg : finrank ℚ L ≤ auxDef_5965 b := (h_step_55231.trans (Nat.mul_le_mul_left _ (aux_sym_5474.trans
    (Nat.mul_le_mul_left _ (aux_sym_3360.trans (Nat.mul_le_mul_right _ hb)))))).trans le_self_add
  have aux_sym_7269 : 32 * b + 2 ≤ auxDef_5965 b := le_add_self
  have aux_sym_6437 {w : AuxNs5604 K} (E : AuxNs79 w) (lt : n < E.p) {γ : AuxNs181 K} (h : ringHomPrimeNormDef_7 E.e 1 γ.1) (a : ℕ) (R : AuxNs372.AuxStruct92 (aux_sym_3836 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := aux_lem_15662 K n
  have aux_sym_8326 := ideal_log_le_of_finrank_lem deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : AuxNs79 w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.aux_iff_lem_249 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := h_step_46062 γ (AuxNs119.aux_eq_lem_4481 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.aux_iff_lem_249 _).1 d))) h aux_sym_3753)
    have h₂ := (h_step_37264 ⟨γ.1, h₁⟩).2 fun R => aux_sym_6437 E (s₁ w hw F) h _ R (odd 3)
    exact (h_step_14713 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (aux_sym_6437 E (s₁ w hw F) h) _ (odd 5))
  exact h_step_54887 ▸ exists_of_number_field_finrank_lem_2 Y h_step_29018 (fun γ => (h_step_14713 (AuxNs1944.aux_sym_81 h_step_29018 γ)).1 γ.2) ⟨le_add_right (le_add_right deg),
    le_add_left (le_of_log_lem_11 hK s₂ aux_sym_8326)⟩ (le_trans (by omega) aux_sym_7269) deg (fun w E γ lt h =>
      hY (AuxNs1944.aux_sym_81 h_step_29018 γ) _ E.prime.out (aux_sym_6437 (w := AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right le_add_self) lt) h)) hP

end

open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem number_field_matrix_iff_lem {a n b M : ℕ} (hM : M ≠ 0) (h_step_21241 : 8 ∣ M) (hn : a ≤ b) (hb : M ≤ b) :
    numberFieldFinrankRingHomDef a n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      AuxNs2092.K.aux_sym_4990 W → (∀ z, z ∈ auxDef_170 W ↔ T z ∈ Λ) → ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 g M L), z.Ω = W ∧
        finrank ℚ L ≤ auxDef_743 b ∧
          Real.log |(discr L : ℝ)| ≤ (auxDef_5311 (auxDef_743 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u ha hA hK good x W T hW aux_sym_5846
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((aux_sym_5846 z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (aux_sym_5846 _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (ha.trans hn) (hA.trans hn) hM hb h_step_21241
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.aux_decl_215 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.aux_sym_4565 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, aux_sym_8326.trans (aux_le_lem_3028 hK size).2⟩

theorem AuxNs1855.aux_lem_1237 {g M c D Y : ℕ} {C : ℕ → ℕ} (h : AuxNs1855 g M C) {L : AuxStruct297} [NumberField L]
    (z : AuxNs4635 g M L) (hc : C (finrank ℚ L) ≤ c) (aux_sym_8326 : Real.log |(discr L : ℝ)| ≤ Y) :
    Height.logHeight z.y ≤ (c * (1 + Y) + D : ℕ) := by
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  refine (h L z).trans (le_add_of_le_of_nonneg ?_ D.cast_nonneg)
  gcongr

theorem matrix_complex_exists_lem_2 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : auxDef_7746 M C) (level : ∀ g, auxDef_8533 g ∣ M g) (b : ℕ) :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankRingHomDef b n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
      AuxNs6634 Λ Ω ∧ AuxNs3430 (H n) Ω ∧ AuxNs5872 (matrixComplexDef_84 Ω) j ∧ AuxNs4926 j (-J _ ℤ) (H n) := by
  obtain ⟨S, hS, s⟩ := aux_decl_143
  obtain ⟨m, hm⟩ := ((Set.finite_Iic (32 * b)).image M).bddAbove
  generalize hD : auxDef_743 (auxDef_5965 b + m) = D
  obtain ⟨c, hc⟩ := (((Set.finite_Iic (32 * b)).prod (Set.finite_Iic D)).image fun x => C x.1 x.2).bddAbove
  obtain ⟨e, he⟩ := ((Set.finite_Iic (32 * b)).image fun g => M g ^ g * M g ^ g * (M g ^ g * M g ^ g)).bddAbove
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AuxNs1944.aux_sym_7783.computable_sum_of_list_lem_4 (AuxNs1944.aux_sym_7783.map computable_lem_819 (AuxNs1944.aux_sym_7783.aux_decl_250 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      auxDef_5311 D * (auxDef_12525 b n * (auxDef_12525 b n).factorial + auxDef_12525 b n + 1) := by
    have : Computable (auxDef_12525 b) := by
      unfold auxDef_12525
      generalize auxDef_5311 _ = τ
      generalize auxDef_5965 b = d
      fun_prop
    generalize auxDef_5311 D = τ, auxDef_12525 b = P at this ⊢
    exact ⟨fun n => τ * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c * (1 + Y n) + D)) + 1) ^ e + 16 * b) + 3 ^ (c * (1 + Y n) + D), by fun_prop,
    fun n K _ A σ U t u hb hA hK good x => ?_⟩
  have g₁ : 8 * SchemeGaloisNs.dim A ≤ 32 * b := by omega
  have g₄ : 8 * SchemeGaloisNs.dim A * 4 ≤ 32 * b := by omega
  obtain ⟨Ω, factor, own, k⟩ := number_field_matrix_ne_zero_lem_6 b n K A σ U t u hb hA hK good x
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 factor.1
  refine ⟨Ω, j, factor, ?_, aux_sym_5201, ?_⟩
  · obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A)
    obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := own _ (auxDef_5965 b + m) M₀ h_step_21241
      (le_add_right (le_add_left (by omega))) (le_add_left (hm ⟨_, g₁, rfl⟩))
    rw [hD] at deg aux_sym_8326
    have le : n ≤ auxDef_12525 b n := le_add_right le_add_self
    exact (z.of_number_field_finrank_lem_5 M₀ h_step_21241 (le_add_left deg) (θ.aux_lem_1237 z (hc ⟨(_, _), ⟨g₁, deg⟩, rfl⟩)
      (aux_sym_8326.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_matrix_iff_lem (b := auxDef_5965 b + m) M₀ h_step_21241 le_self_add
    (le_add_left (hm ⟨_, g₄, rfl⟩)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (aux_sym_5201.aux_decl_196.of_number_field_finrank_lem_2
    (H := 3 ^ (c * (1 + Y n) + D)) M₀ h_step_21241 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, aux_sym_5846⟩ => ?_)).mono le_self_add
  · rw [listSumDef_2, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he ⟨_, g₄, rfl⟩))
  obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [aux_sym_5846, ← complex_iff_of_matrix_lem_3, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg aux_sym_8326
  rw [← y] at aux_sym_8326
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    aux_le_lem_8027 (θ.aux_lem_1237 z (hc ⟨(_, _), ⟨g₄, deg⟩, rfl⟩) aux_sym_8326)⟩

theorem aux_lem_12936 (f : matrixDetComplexDef_67) (q : numberFieldMatrixFinrankDef_11) {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : auxDef_7746 M C)
    (level : ∀ g, auxDef_8533 g ∣ M g) : computableListDef_6 := fun b => by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := matrix_complex_exists_lem_2 h level b
  have := computable_lem_25
  obtain ⟨k, hk, e⟩ : ∃ k : ℕ → ℕ, Computable k ∧ ∀ n, F (S n + 16 * b) = k n := ⟨_, by fun_prop, fun _ => rfl⟩
  have hH : Computable fun n => Q (auxDef_6245 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) + k n := by
    fun_prop
  refine ⟨_, _, hH, computable_lem_819.comp hH, fun n K _ A σ U t u hb hA hK good x => ?_⟩
  obtain ⟨W, j, factor, low, aux_sym_5201, span⟩ := s n K A σ U t u hb hA hK good x
  obtain ⟨Ω, N, h_step_54887, hN, ker, exp, inside⟩ := f _ _ (S n + 16 * b) _ W j (by omega) factor aux_sym_5201 (span.mono le_self_add)
  rw [e] at exp inside
  have k₀ := (k n).factorial_ne_zero
  obtain ⟨T, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := b + 8 + (k n).factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  have low := (eq ▸ q _ _ _ (auxDef_6245 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial)) L z W
    (le_add_left (by omega)) k₀ (le_add_right (le_add_right (le_add_right deg))) factor.1
    (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside) : AuxNs3430 _ X.Ω).mono (le_self_add (b := k n))
  refine ⟨_, N, h_step_54887, hN, ker, fun v aux_sym_6589 => ?_, low, low.aux_sym_5172⟩
  obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (k n)
    (Q (auxDef_6245 (b + 8 + (k n).factorial) + S n + (9 * b + (k n).factorial))))
  rw [ha, mul_nsmul]
  exact nsmul_mem (exp v aux_sym_6589) a

end AuxNs4304
