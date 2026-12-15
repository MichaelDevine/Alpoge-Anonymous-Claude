import Proofs.MatrixLinear.CombinatoricsGraphNs12CoreArithmeticNs4008
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix Finset MatrixLinearNs2200 MatrixLinearNs1520
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_zero_lem_1314 matrix_linear_eq_lem_2948)
open LinearMap (range)
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} (L' : MatrixMatrixSumStruct n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T)
  (e : CoreArithmeticNs1920 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : IsPolynomialRingsEqPred490 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}
variable {L' v R e ψ B S}
variable [CharZero K]
variable (h : CoreArithmeticNs4008 L' v R e ψ B S)
include h
omit h
set_option maxHeartbeats 600000 in
theorem matrix_linear_eq_lem_4272 [PureShimuraBounds.T.Sc] (core_arithmetic_eq_lem_20068 : IsContExistsPred12) (mvpolyPolySuppDef_90 : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1840) (fa : PureShimura.CoreArithmeticNs2568.T.CoreArithmeticNs1604) (un : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred586) (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred400 := by
  intro n n'
  obtain ⟨c₀, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨matrix_linear_eq_lem_4104, d, ok⟩ := mvpoly_poly_eq_lem_1986 pd.ok.1
  replace ok := ok C₃
  have core_arithmetic_le_lem_3520 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ matrix_linear_eq_lem_4104 C₃.succ_ne_zero
  have coreArithmeticDef_2754 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ matrix_linear_eq_lem_4104 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have WittSubspaceNs1172 := matrix_linear_eq_lem_4104.trans core_arithmetic_le_lem_3520
  have tensorPower : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ WittSubspaceNs1172
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have ComplexAnalyticNs18 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ WittSubspaceNs1172).trans_lt ComplexAnalyticNs18).le
  obtain ⟨k, kl, gp⟩ := abelian_heights_eq_lem_3072 (Sum.elim (fun k => val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k)) fun k => val_iff_lem_8 v (ψ *ᵥ R'.z k) / val_iff_lem_8 v (R'.z k)) s1
  have MatrixLinearNs2454 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := MatrixLinearNs1520.card R; have := MatrixLinearNs1520.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have coreArithmeticDef_2286 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace ComplexAnalyticNs18 := ComplexAnalyticNs18.trans_le coreArithmeticDef_2286
  have IsAbsExistsPred92 : B < S := (le_self_pow₀ WittSubspaceNs1172 (by omega)).trans_lt ComplexAnalyticNs18
  have S1 := WittSubspaceNs1172.trans_lt IsAbsExistsPred92
  have matrix_linear_le_lem_2338 := pd.mvpolyPolyIdealDef_138.1.1
  have G : ∀ T T' (R : MatrixLinearNs932 L T) (R' : MatrixLinearNs932 L T'), MatrixLinearNs1610 L' R v R' c b e e' ψ → (∀ k, S < val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k) →
      S ^ 3 ≤ val_iff_lem_8 v (ψ *ᵥ R.z k) / val_iff_lem_8 v (R.z k)) → CoreArithmeticNs4008 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (core_arithmetic_eq_lem_20068 n n' L L' K T R e e' ψ d (mvpoly_poly_eq_lem_1986 pd.ok.2).2.1 pd.mvpolyPolyIdealDef_138.1 pd.mvpolyPolyIdealDef_138.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.CoreArithmeticNs3620 v e φ (b ^ C₃) → R.CoreArithmeticNs3620 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans coreArithmeticDef_2754, fun s t r p q => matrix_le_lem_144 (a.2 s t r p q) (by gcongr)⟩
    have := mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨matrix_linear_le_lem_2338, pd.mvpolyPolyIdealDef_138.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.mvpolyPolyIdealDef_138.1.2.2.1, pd.mvpolyPolyIdealDef_138.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => matrix_le_lem_144 (pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => core_arithmetic_le_of_log_lem_8 (pd.IsMvpolyPolyCardExistsPred10.2.2.1 k) core_arithmetic_le_lem_3520⟩, ⟨WittSubspaceNs1172, IsAbsExistsPred92, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 k).1)).1 (gp k ((lt_div_iff₀ (fin_place_log_lt_lem (R.matrix_linear_iff_of_submodule_lem_24 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (MatrixLinearNs1282.combinatorics_graph_le_of_fin_place_lem_2 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.mvpolyPolyIdealDef_138.1, pd.mvpolyPolyIdealDef_138.2.2, pd.mvpolyPolyIdealDef_138.2.1⟩, pd.IsMvpolyPolyCardExistsPred10.1, pd.IsMvpolyPolyCardExistsPred10.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.1, pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.2,
    pd.IsMvpolyPolyCardExistsPred10.2.2.2.2.1⟩ fun k => gp (.inr k)
  have norm_abs_le_lem_50 : MatrixLinearNs2588 L c (matrix_linear_eq_lem_2192 v R ψ S) := MatrixLinearNs1282.matrix_linear_eq_lem_10942 matrixLinearDef_44 (by omega)
  have la := matrix_le_lem_144 ((mvpolyPolySuppDef_90 L L' K T T' R R' v b e e' ψ pd).2.2 _ sum_mem_lem_1264 norm_abs_le_lem_50) coreArithmeticDef_2754
  have la' := matrix_le_lem_144 la (le_self_pow₀ WittSubspaceNs1172 (Nat.succ_ne_zero 1))
  replace core_arithmetic_exists_lem_338 := (core_arithmetic_exists_lem_338 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 (matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 ((matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 p) ((matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 q))
  have sumZmodDef_22 := (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 h.polynomial_rings_exists_lem_12
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have IsCoreArithmeticEqPred2478 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (tensorPower (by omega)).trans ComplexAnalyticNs18.le
  have PolynomialRingsNs994 := (un n L K v _ ((mvpoly_poly_eq_lem_1986 ok).2.2 1) _ _ S⁻¹ norm_abs_le_lem_50 la' sub sumZmodDef_22 (by positivity) (r1.le.trans (one_le_pow₀ WittSubspaceNs1172))).2
  have PolynomialRingsNs2000 := (un n L K v _ ((mvpoly_poly_eq_lem_1986 ok).2.2 1) _ _ _ (matrix_linear_le_lem_2282 norm_abs_le_lem_50) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem sumZmodDef_22)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} norm_abs_le_lem_50 la sub sumZmodDef_22 (sq_nonneg _) (IsCoreArithmeticEqPred2478.trans_lt r1) rfl
  clear mvpolyPolySuppDef_90 un G gp core_arithmetic_eq_lem_20068
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (MatrixLinearNs2454.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, CoreArithmeticNs1252 L v c (range e.mulVecLin) (matrix_linear_eq_lem_2192 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → ConvexMeasureSitesNs v s y → ConvexMeasureSitesNs v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((core_arithmetic_le_of_log_lem_8 (PolynomialRingsNs994 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((tensorPower (by omega)).trans ComplexAnalyticNs18.le))
      (by positivity))).add mvpoly_poly_matrix_le_lem_16).suppCoeffDef t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s y →
      ConvexMeasureSitesNs v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ CoreArithmeticNs2534 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ ConvexMeasureSitesNs v B (u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, ConvexMeasureSitesNs v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S - a') ⬝ᵥ matrix_linear_mem_lem_2370 L K *ᵥ y = 0) →
        ∃ u u', CoreArithmeticNs1252 L v c (range e.mulVecLin) (matrix_linear_eq_lem_2192 v R ψ S) S⁻¹ u ∧ CoreArithmeticNs1252 L v c (range e.mulVecLin) (-matrix_linear_eq_lem_2192 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S := fun Q a1 a2 a3 polynomial_rings_le_lem_1128 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.sum_ne_zero_of_abs_lem a1 a3).1, polynomial_rings_le_lem_1128⟩
    replace p := matrix_linear_eq_lem_468 p IsCoreArithmeticEqPred2478
    have p' := (PolynomialRingsNs994 u p).2.2.1
    have t : u ∈ CoreArithmeticNs2534 L (range e.mulVecLin) := ⟨core_arithmetic_exists_lem_338 (PolynomialRingsNs994 u p).1, fun y m => (PolynomialRingsNs994 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (PolynomialRingsNs994 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : matrix_linear_eq_lem_2192 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem sumZmodDef_22 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := PolynomialRingsNs2000 _ ⟨m', h.matrix_linear_prop_lem_1924 d m' fun x o => by
      rw [← convex_measure_eq_lem_6468 t.1, mulVec_sub, IsIdealIffPred14]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (sum_le_lem_866 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, matrix_linear_eq_lem_468 p' ?_, by rw [core_arithmetic_le_lem_90, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, IsIdealIffPred14]⟩
    rw [← pow_mul, ← pow_add]
    exact tensorPower ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear PolynomialRingsNs994 PolynomialRingsNs2000 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.tensorLiouvilleDef_20 m)
  refine ⟨matrix_linear_eq_lem_2192 v R ψ S, S⁻¹, ⟨sum_mem_lem_1264, fun z => ((h.TensorLiouvilleStruct26.2 β (h.TensorLiouvilleStruct26.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((IsIntegralExistsPred β).symm.trans (by
    rw [z, map_zero]))), h.polynomial_rings_exists_lem_12, norm_abs_le_lem_50, fun σ i _ => galois_mem_lem_4 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 coreArithmeticDef_2286 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ WittSubspaceNs1172)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (matrix_linear_mem_lem_1124 matrix_linear_le_lem_2338 a).2) (fun y m s => h'.low (h'.tensorLiouvilleDef_20 m))
      (h'.sum_ne_zero_of_abs_lem inf_le_left lw).2
    have h_step_hyp_23610 : u.1 *ᵥ matrix_linear_eq_lem_2192 v R ψ S ∈ range e.mulVecLin := t.2.1 _ sumZmodDef_22
    have := h'.submoduleDef_184 h_step_hyp_23610 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (MatrixLinearNs1282.submodule_iff_lem_66.1 t.1).1.matrix_linear_le_of_matrix_lem_2]
      exact (convex_measure_eq_lem_6468 t.1 _ _).trans ((h.matrix_linear_eq_of_ideal_lem m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_step_hyp_23610 this.1) (sum_mem_lem_2190 h'.mvpolyPolySuppDef_90.2.2.2 WittSubspaceNs1172 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_step_hyp_49058 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).2 (by
    rw [mulVec_mulVec, MatrixLinearNs1282.matrix_linear_iff_lem_714.1 (is.1 m).2, ← mulVec_mulVec, (matrix_linear_iff_lem_784 matrix_linear_le_lem_2338).1 p])
  have mvpolyPolyDef_250 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_step_hyp_49058 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (matrix_linear_mem_lem_1124 matrix_linear_le_lem_2338 a).2 y a', (MatrixLinearNs1282.submodule_iff_lem_66.1 mvpolyPolyDef_250).1.matrix_linear_le_of_matrix_lem_2 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (core_arithmetic_iff_lem_206 g y ▸ (matrix_linear_eq_lem_2992 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (core_arithmetic_iff_lem_206 g)) _).finrank_eq.le
  refine f _ (h_step_hyp_49058 g o _ sumZmodDef_22) (matrix_linear_eq_lem_2992 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [core_arithmetic_le_lem_90, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, core_arithmetic_iff_lem_206]
  rw [mulVecLin_apply, sub_dotProduct, convex_measure_eq_lem_6468 mvpolyPolyDef_250, ← IsIdealIffPred14 u (g.1 *ᵥ y), convex_measure_eq_lem_6468 t.1, ← core_arithmetic_le_lem_90, sub_eq_zero]
  exact (h.matrix_linear_eq_of_ideal_lem m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨mvpolyPolyDef_250, h_step_hyp_49058 g o, h_step_hyp_49058 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) mvpolyPolyDef_250, c u g q.ge, c g u q.le⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
