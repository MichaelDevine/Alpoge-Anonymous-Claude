import Proofs.CoreArithmetic.MatrixLinearNs1124LinIndepEq
import Proofs.LinearRecurrence.MatrixLinearNs1124MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix PureShimura.L PureShimura.CoreArithmeticNs1734 MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} (σ : Std H)
include σ
theorem abs_ne_zero_lem_140 {w : CoreArithmeticNs1920 n ℂ} (hm : MatrixLinearNs2814 H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ submoduleDef_222 H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ CoreArithmeticNs2718 H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.sum_exists_lem_214 c
  have := congrFun (hm.matrix_linear_le_of_matrix_lem_2 y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, matrix_linear_le_lem_12, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem linear_recurrence_exists_lem_90 (c : ℕ) (k : Type) [Field k] [CharZero k] : ConvexMeasureSitesNs2 c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem linear_recurrence_exists_lem_6 (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : IsPolynomialRingsEqPred490 n k} (s : WittSubspaceNs628 (matrixSumDef_6 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ submoduleDef_222 H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = matrix_linear_le_lem_12 H t ∧
      l ≤ (matrixSumDef_6 H.L.c k x).charpoly.natTrailingDegree ∧ ((matrixSumDef_6 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := matrixLinearDef_1370 n l H σ
  have γ := (submoduleZmodDef_2 σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (linear_recurrence_exists_lem_90 σ c k)).2.1 x s
  rw [matrix_linear_eq_lem_10742 γ.two] at r1
  obtain ⟨r', matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := γ.matrix_linear_exists_lem_162 r1
  obtain ⟨t, ht⟩ := σ.sum_exists_lem_214 r2
  have q := card_eq_zero_lem_18 (A := matrixSumDef_6 H.L.c k x) val_fld_864 (show ad H.L k x * r' = r' * matrix_linear_le_lem_12 H t by
    rw [← ht, MatrixLinearNs2814.matrix_linear_eq_lem_11628 (γ.matrix_linear_prop_lem_1686 r1).2 matrix_linear_le_lem_1950, ← mul_assoc, ← mul_assoc, val_fld_864, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', matrix_linear_le_lem_238, matrix_linear_le_lem_1950, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem matrix_linear_prop_of_matrix_lem (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) (F : Subfield ℂ) (g : CoreArithmeticNs1920 n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := matrixLinearDef_1370 n l H σ
  obtain ⟨γ, -, μ⟩ := submoduleZmodDef_2 σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, core_arithmetic_eq_lem_19620⟩ := (hc ⊤ ℂ (linear_recurrence_exists_lem_90 σ c ℂ)).1 _ hg
  obtain ⟨s', witt_subspace_eq_lem_2272, -, witt_subspace_eq_lem_3180⟩ := γ.matrix_linear_exists_lem_162 s1
  obtain ⟨y₁, d₁, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := γ.matrixDef_8
  obtain ⟨w, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 t1
  have v1 := linear_recurrence_eq_of_matrix_lem_4 e f witt_subspace_eq_lem_3180 s2 core_arithmetic_eq_lem_19620 (matrix_linear_mem_lem_1460 (ρ := 1) (mono_le_lem_8 ((MatrixLinearNs2.core_arithmetic_iff_lem_422 γ.toArtinGaloisNs636).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, MatrixLinearNs2.matrix_linear_eq_lem_5506]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := convexMeasureDef_24 (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [matrix_exists_lem_150, matrix_linear_iff_of_matrix_lem_26])
  rw [card_eq_zero_lem_18 (A := matrixSumDef_6 H.L.c ℂ _) (d := d₁) witt_subspace_eq_lem_3180 (core_arithmetic_le_lem_1694 ▸ ((γ.matrix_linear_prop_lem_1686 witt_subspace_eq_lem_2272).2 y₁).symm :)] at h_eventually_hyp_96
  replace h_eventually_hyp_96 := h_eventually_hyp_96.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (h_val_hyp_172 i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← matrix_supp_exists_lem (algebraMap F k), matrix_sum_eq_lem_132] at h_eventually_hyp_96
  obtain ⟨r, r1, r', r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, t, val_fld_864, -, prop_fld_2136⟩ := linear_recurrence_exists_lem_6 σ matrixLinearDef_1370 ((lin_indep_eq_of_matrix_lem σ.matrix_linear_mem_lem_2370).matrixDef_8 fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := linear_recurrence_exists_lem_6 σ matrixLinearDef_1370 p; h_eventually_hyp_96.trans q)
  let ψ := algebraMap k ℂ
  have two := (submoduleZmodDef_2 σ k).1.two
  replace r1 : r.map ψ ∈ _ := matrix_surj_le_lem ψ two r1
  replace r2 : r'.map ψ ∈ _ := matrix_surj_le_lem ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace matrix_linear_le_lem_238 : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, matrix_linear_le_lem_238]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := matrix_ne_zero_lem_2 ψ _ _
  replace matrix_linear_le_lem_1950 : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ submoduleDef_222 H ℂ {0} := z ▸ fun i p => (congrArg ψ (matrix_linear_le_lem_1950 i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace val_fld_864 : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (matrix_sum_eq_lem_132 (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) val_fld_864).trans (diagonal_map ψ.map_zero))
  replace prop_fld_2136 : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (prop_fld_2136 h_eventually_hyp_96 i p)
  replace IsWittSubspaceLtPred50 := (deriv_norm_integral_le_lem_2 (algebraMap F ℂ)).2 IsWittSubspaceLtPred50
  rw [matrix_exists_lem_150, matrix_linear_iff_of_matrix_lem_26] at IsWittSubspaceLtPred50
  have artinGaloisDef_1050 : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z h_eventually_hyp_96
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have prop_fld_1418 : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 matrix_linear_le_lem_238, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv matrix_linear_le_lem_238]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (matrix_surj_le_lem τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (matrix_surj_le_lem τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.prod_eq_lem_2 μ (γ.matrix_linear_prop_lem_1686 m).2 (g' := R.map τ.toRingHom * ϱ)
      (MatrixLinearNs2.matrix_linear_exists_lem_1462 matrix_linear_le_lem_238 (by rw [← Matrix.map_mul, mul_eq_one_comm.1 matrix_linear_le_lem_238]; simp))
      (abs_ne_zero_lem_140 σ (γ.matrix_linear_prop_lem_1686 m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← matrix_ne_zero_lem_2, prop_fld_1418, artinGaloisDef_1050 τ p])
        (fun i q => (congrArg τ (matrix_linear_le_lem_1950 i q)).trans τ.map_zero) val_fld_864 prop_fld_2136)
      (abs_ne_zero_lem_140 σ (γ.matrix_linear_prop_lem_1686 m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, prop_fld_1418, matrix_ne_zero_lem_2, artinGaloisDef_1050 τ p]) matrix_linear_le_lem_1950
        ((matrix_sum_eq_lem_132 (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) val_fld_864).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (prop_fld_2136 i q))
    exact ⟨m, fun j q => (hω.ex γ.toArtinGaloisNs636 m j).imp fun i s => hω.suppSumDef q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine core_arithmetic_mem_lem_136 σ χ (fun i s m m0 => smul_ne_zero m0.ne' (prop_fld_2136 i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.matrix_linear_prop_lem_1686 m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, prop_fld_1418, q Y IsWittSubspaceLtPred50, val_fld_864, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem linear_recurrence_exists_of_matrix_lem (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → CoreArithmeticNs1920 n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, WittSubspaceNs628 (j a))
    {p : ℕ} (v : PolynomialRingsNs1684.ArtinGaloisNs2550 p) (hp : n + 1 < p) (norm_sum_eq_lem_28 : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := matrix_exists_lem_268 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, coreArithmeticDef_2204⟩ := coreArithmeticDef_1216 _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => linear_recurrence_eq_of_prime_lem_4 v.sum_le_lem_288 v.hp.1 v.hp.2 hp (linear_recurrence_le_lem_74 v.sum_le_lem_288 u (matrix_linear_eq_lem_9932 (matrix_linear_eq_lem_8622 (f _)) n) (norm_sum_eq_lem_28 a) i)⟩
  obtain ⟨ϱ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := matrix_linear_prop_of_matrix_lem σ matrixLinearDef_1370 F g g1 u g2
  refine ⟨ϱ, r1, r2, matrix_linear_le_lem_238, fun a => matrix_linear_le_lem_1950 _ (m a).1 fun v t => matrix_linear_iff_of_matrix_lem_26.1 (matrix_linear_eq_zero_lem_1070 u (matrix_linear_eq_lem_8622 g2) (matrix_linear_eq_lem_8622 (f a))
    (fun i s => sub_eq_zero.2 ?_) (matrix_linear_iff_of_matrix_lem_26.2 t))⟩
  cases a
  exacts [(coreArithmeticDef_2204 i (sub_eq_zero.1 s)).1, (coreArithmeticDef_2204 i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem matrix_linear_eq_lem_10600 {p : ℕ} (e : Loc p) (w : IsIdealExistsPred e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.matrixDetDef_36 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (abelianHeightsDef_260.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (matrixLinearDef_1370 : MatrixLinearNs1452.CoreArithmeticNs3092) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsFinrankNcardAbsLePred8 := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb artin_galois_le_lem_2234 fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨abelianHeightsDef_260, -, -, -, -, -, -, complexAnalyticDef_38⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  have convexMeasureDef_860 : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (polynomial_rings_le_lem_1844 fun ν u _ _ => matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ν trivial trivial)) (core_arithmetic_le_lem_1444 fun i a b _ _ => matrix_linear_le_lem_2054 a b trivial)
  let j : Option S → CoreArithmeticNs1920 e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ CoreArithmeticNs1734.CoreArithmeticNs3092 (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, artin_galois_le_lem_2234, fb⟩, ⟨convexMeasureDef_860 (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := linear_recurrence_exists_of_matrix_lem σ matrixLinearDef_1370 (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨matrix_surj_le_lem e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => linear_recurrence_eq_of_matrix_separable_lem _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← matrix_exists_lem_150, ← Matrix.map_pow]; exact matrix_linear_eq_lem_10600 e abelianHeightsDef_260 _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => matrix_linear_le_lem_238 τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, matrix_linear_le_lem_1950 none⟩, fun a m => ⟨(hS a m).2.2.1, matrix_linear_le_lem_1950 (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (complexAnalyticDef_38 ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (core_arithmetic_mem_lem_4 e.v.sum_le_lem_288 ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end PureShimura.MatrixLinearNs1124
