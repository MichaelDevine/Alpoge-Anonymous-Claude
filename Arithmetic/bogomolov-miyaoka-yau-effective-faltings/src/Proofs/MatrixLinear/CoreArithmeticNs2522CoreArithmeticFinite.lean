import Proofs.ComplexAnalytic.CoreArithmeticNs2522ComplexAnalyticNs156

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

theorem core_arithmetic_finite_of_compact_closed_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, core_arithmetic_eq_lem_15176, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have h_tendsto_hyp_142 : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have artinGaloisDef_268 :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using h_tendsto_hyp_142.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (artinGaloisDef_268.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at core_arithmetic_eq_lem_15176

theorem core_arithmetic_ne_zero_of_closed_lem {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (MatrixStruct42 (Fin g))}
    (closed : IsClosed (H : Set (MatrixStruct42 (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • wittSubspaceDef_170 l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have core_arithmetic_lt_lem_222 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (core_arithmetic_finite_of_compact_closed_lem closed line (isCompact_closedBall
    (0 : MatrixStruct42 (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le core_arithmetic_lt_lem_222.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) core_arithmetic_lt_lem_222.le
    rw [sub_mul, div_mul_cancel₀ _ core_arithmetic_lt_lem_222.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ core_arithmetic_lt_lem_222.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (MatrixStruct42 (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • wittSubspaceDef_170 l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg core_arithmetic_lt_lem_222.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg core_arithmetic_lt_lem_222.le).mpr fun i => ?_⟩
      · simpa [wittSubspaceDef_170, l] using bound (x.1.1 i)
      · simpa [wittSubspaceDef_170, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} {T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42
    (Fin g)} {Λ : AddSubgroup (MatrixStruct42 (Fin g))}

private theorem lin_indep_eq_lem_66 {ι : Type} (y : ι → MatrixStruct42 (Fin g))
    (hy : ∀ i j, y i - y j ∈ coreArithmeticDef_1518 Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => wittSubspaceDef_304 (2 * wittSubspaceDef_82 (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => wittSubspaceDef_304 (2 * wittSubspaceDef_82 (y i) l.toAdd.1)
      map_one' := by simp [wittSubspaceDef_82, wittSubspaceDef_304]
      map_mul' := fun l l' => by simp [core_arithmetic_eq_lem_17964, mul_add, matrix_linear_eq_lem_13108] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    complex_analytic_eq_lem_766 (r := wittSubspaceDef_82 (y i - y j) l) ?_
  have e' : wittSubspaceDef_304 (2 * wittSubspaceDef_82 (y i) l) = wittSubspaceDef_304 (2 * wittSubspaceDef_82 (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * wittSubspaceDef_82 (y i - y j) l : ℝ) : ℂ) + 2 * wittSubspaceDef_82
    (y j) l = 2 * wittSubspaceDef_82 (y i) l := by
    rw [sub_eq_add_neg, core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17940]
    push_cast
    ring
  exact mul_right_cancel₀ (matrix_linear_ne_zero_lem_250 _) ((matrix_linear_eq_lem_13108 _ _).symm.trans
    ((congrArg wittSubspaceDef_304 sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def polynomialRingsDef (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ MatrixStruct42 (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • wittSubspaceDef_170 l) fun l l' => by rw [core_arithmetic_lt_lem_298, smul_add]

private theorem matrix_linear_prop_lem_2306 (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem matrix_linear_le_lem_2220 (le : Λ ≤ coreArithmeticDef_724 g) :
    coreArithmeticDef_724 g ≤ coreArithmeticDef_1518 Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, core_arithmetic_eq_lem_18276 l l'⟩

private theorem matrix_linear_eq_lem_9820 (δ₀ : δ ≠ 0) (le : Λ ≤ coreArithmeticDef_724 g)
    (exponent : ∀ l, δ • wittSubspaceDef_170 l ∈ Λ) :
    (coreArithmeticDef_724 g).relIndex (coreArithmeticDef_1518 Λ) * ((coreArithmeticDef_1518 Λ).comap (polynomialRingsDef g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : coreArithmeticDef_1518 Λ ≤ (polynomialRingsDef g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      torus_fourier_exists_lem (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [core_arithmetic_eq_lem_21946, ← core_arithmetic_eq_lem_12668, core_arithmetic_eq_zero_lem_1002,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (coreArithmeticDef_724 g).comap (polynomialRingsDef g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, wittSubspaceDef_170, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← matrix_linear_prop_lem_2306, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (matrix_linear_le_lem_2220 le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem card_le_of_lin_indep_lem (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ coreArithmeticDef_724 g)
    (exponent : ∀ l, δ • wittSubspaceDef_170 l ∈ Λ) {α : Type} [Fintype α] {F : α → MatrixStruct42 (Fin g) →
      ℂ} (artin_galois_prop_lem_1672 : ∀ i, ComplexAnalyticNs112 Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, complex_analytic_prop_lem_48 q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (coreArithmeticDef_724 g).relIndex (coreArithmeticDef_1518 Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := matrix_linear_eq_lem_9820 δ₀ le exponent
  set D := (coreArithmeticDef_1518 Λ).comap (polynomialRingsDef g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → MatrixStruct42 (Fin g) := fun x => polynomialRingsDef g δ x.out
  let G : (_ ⧸ D) × α → MatrixStruct42 (Fin g) → ℂ :=
    fun p => complex_analytic_prop_lem_48 q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have artin_galois_eq_lem_10512 : ∀ p, ∀ l ∈ Λ, complex_analytic_prop_lem_48 q ((N : ℝ) • l) (G p) = wittSubspaceDef_304
    (2 * wittSubspaceDef_82 (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [complex_analytic_eq_lem_106, complex_analytic_eq_lem_106, smul_smul, ← matrix_linear_eq_lem_13108,
      add_comm ((N : ℝ) • l), core_arithmetic_eq_zero_lem_1002 ((N : ℝ) • l), core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_21946]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, AbelianHeightsNs520 (N * δ) Ω q (G p) := fun p => ⟨(artin_galois_prop_lem_1672 p.2).complex_analytic_prop_lem_48 h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, artin_galois_eq_lem_10512 p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • wittSubspaceDef_170 p.1.out from rfl, core_arithmetic_eq_lem_12668,
        core_arithmetic_eq_lem_21946, inv_mul_cancel_left₀ δ₁,
      core_arithmetic_eq_lem_18276, Complex.ofReal_intCast, sum_prod_mem_lem_124,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := lin_indep_eq_lem_66 (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (wittSubspaceDef_304 (q * wittSubspaceDef_82 ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, wittSubspaceDef_304 (q * wittSubspaceDef_82 ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = wittSubspaceDef_304 (2 * wittSubspaceDef_82 (y p.1) l) * G p a :=
        fun p => congrFun (artin_galois_eq_lem_10512 p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (wittSubspaceDef_304 _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, complex_analytic_prop_lem_48, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (matrix_linear_ne_zero_lem_250 _)
  have count := AbelianHeightsNs520.card_le_of_matrix_lem_2 h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem matrix_linear_ne_zero_lem_354 (δ₀ : δ ≠ 0) (le : Λ ≤ coreArithmeticDef_724 g) (exponent : ∀ l,
    δ • wittSubspaceDef_170 l ∈ Λ) :
    (coreArithmeticDef_724 g).relIndex (coreArithmeticDef_1518 Λ) ≠ 0 ∧
      (coreArithmeticDef_724 g).relIndex (coreArithmeticDef_1518 Λ) ^ 2 ≤ Λ.relIndex (coreArithmeticDef_1518 Λ) := by
  have h₁ := left_ne_zero_of_mul ((matrix_linear_eq_lem_9820 δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (coreArithmeticDef_724 g) ≠ 0 := by
    rw [coreArithmeticDef_724, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((matrix_linear_prop_lem_2306 g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (matrix_linear_le_lem_2220 le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := coreArithmeticDef_724 g
  have χ := lin_indep_eq_lem_66 (Λ := L) (fun x : coreArithmeticDef_1518 Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := torus_fourier_exists_lem fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [core_arithmetic_eq_zero_lem_1002, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : coreArithmeticDef_1518 Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      wittSubspaceDef_304 (2 * wittSubspaceDef_82 x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine core_arithmetic_eq_lem_5658 n ?_
    rw [hm, AddSubgroup.coe_add, core_arithmetic_eq_lem_17964,
      show wittSubspaceDef_82 x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end CoreArithmeticNs2522

end
