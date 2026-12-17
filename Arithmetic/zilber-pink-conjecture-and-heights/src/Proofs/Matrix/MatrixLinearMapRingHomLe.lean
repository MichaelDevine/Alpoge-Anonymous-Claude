import Proofs.Matrix.MatrixComplexFilter19
import Proofs.Matrix.MatrixLinearMapComplexLe5

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs3230
open aux_sym_6671 Matrix Complex Filter Topology Metric aux_sym_6671.L aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_10665 (aux_sym_4497 aux_decl_156)
variable {D : AuxStruct54} (cn : aux_sym_10665.auxDef_10560) (a : D.AuxNs3719)

theorem aux_sym_2728 {T : aux_sym_5046 D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (aux_sym_5336 : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.aux_sym_2926
  obtain ⟨U, hU⟩ : ∃ U : aux_sym_3583 D.n ℝ →L[ℝ] aux_sym_3583 D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have aux_sym_5555 : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, aux_sym_5336, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b aux_sym_5555
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, aux_sym_5555, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have aux_sym_6595 := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at aux_sym_6595
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → aux_sym_5046 D.n ℚ} (p1 : ∀ j, π 4 *ᵥ aux_sym_7755 (a.N j) = aux_sym_7755 (a.N j)) (aux_sym_838 : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    aux_sym_4062 (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, aux_sym_838, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, aux_sym_838, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = aux_sym_8218 (aux_sym_7755 (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, eq_of_matrix_lem_481, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [aux_sym_8218]

theorem aux_sym_76 (ν : Fin a.m → ℚ) {α : aux_sym_5046 D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.AuxNs199 D α ∧ ∀ z x y, D.aux_sym_1065 (a.aux_sym_4347 z) x y → D.aux_sym_1065 (a.aux_sym_4347 fun j => z j + ν j) x (aux_sym_4062 α *ᵥ y) := by
  have aux_sym_6480 : ∀ x : aux_sym_3583 D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.aux_sym_4347 fun j => ν j) := by
    rw [e, map_add, map_add, map_one, AuxStruct54.e2, show (a.aux_sym_4347 fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [AuxStruct54.AuxNs3719.aux_sym_4347, Finset.sum_apply], ← aux_sym_6480, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (aux_sym_4062 α).map ofReal = D.e2 (a.aux_sym_4347 fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have aux_sym_1524 := aux_sym_10665.Y.of_complex_lem_42 aux_lem_11768 a fun j => ν j
  have aux_sym_1718 : ∀ y ∈ D.X, aux_sym_4062 α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact aux_sym_10665.Y.aux_eq_lem_5899 (g := aux_sym_4062 α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => aux_sym_1524.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, aux_sym_1718⟩, fun z x y h => ⟨aux_sym_1718 y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, aux_sym_6480, aux_sym_6480, e1, aux_sym_1524.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.aux_sym_4347 fun j => ν j) * D.aux_sym_905 y = D.aux_sym_905 (aux_sym_4062 α *ᵥ y) * D.e2 (a.aux_sym_4347 fun j => ν j) := by
    rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, ← aux_sym_10665.Y.aux_eq_lem_11619, e2]; exact aux_sym_1524.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (aux_lem_11768 D).2.1, ← aux_sym_10665.Y.aux_eq_lem_11619, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.aux_sym_68 (aux_sym_4062 α *ᵥ y) * D.e2 (a.aux_sym_4347 fun j => ν j) = D.e2 (a.aux_sym_4347 fun j => ν j) * D.aux_sym_68 y by
      rw [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_68, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem aux_sym_2646 : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 fun j => I * t j) x y →
    ∀ h, aux_sym_4497 D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, aux_sym_5432, hE⟩ := norm_eq_zero_lem_3 (D := D)
  have aux_sym_3044 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (aux_sym_3044 _ aux_sym_10665.P.aux_sym_4150)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h aux_sym_2058 hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', aux_sym_5026, ra', e, hg⟩ := aux_eq_lem_9659 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [aux_sym_10576.aux_eq_lem_13733 ra'.1.2 e']
    exact aux_lem_12954 e (by rw [aux_sym_10665.Y.aux_eq_lem_15097, ← map_pow, pow_three', (a.aux_sym_1126 j j j).2, map_zero])
  have h_step_16821 : ad D.L ℂ (aux_sym_135 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [complex_eq_lem_106]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (aux_decl_466 aux_sym_3044 h_step_16821 z (aux_sym_8326 a t0 hx aux_sym_5026 ra' e' (by rw [hg]; exact ht) j)) aux_sym_5432.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (aux_sym_6450 aux_sym_2058 aux_sym_5026) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := aux_le_lem_10202 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have aux_sym_5555 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at aux_sym_5555
  linarith [norm_nonneg (h *ᵥ y)]

theorem aux_sym_79 {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.aux_sym_1065 (a.aux_sym_4347 z) x y →
      ‖y‖ ≤ u ∧ ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ aux_sym_10665.P.aux_sym_4150).2.2.2.2
  have aux_sym_7755 : Continuous fun z => D.e2 (a.aux_sym_4347 z) := aux_sym_10665.P.aux_lem_23687.comp (by unfold AuxStruct54.AuxNs3719.aux_sym_4347; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.aux_sym_1588.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.aux_sym_1065 (a.aux_sym_4347 p.2) p.1 y :=
    fun p m => ⟨a.aux_sym_1588.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have aux_sym_4629 : ∀ G : aux_sym_3583 D.n ℂ × (Fin a.m → ℂ) → aux_sym_5046 D.n ℂ, Continuous G →
      ContinuousOn (fun p : aux_sym_3583 D.n ℝ × _ => ‖D.aux_sym_9256 (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (aux_sym_10665.P.aux_lem_23687.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((aux_lem_6194 D).1 _ aux_sym_10665.P.aux_sym_4150).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := aux_sym_4629 (fun p => D.e2 (a.aux_sym_4347 p.2)) (aux_sym_7755.comp continuous_snd)
  have c2 := aux_sym_4629 (fun p => D.e2 (-star p.1) * (D.e2 (a.aux_sym_4347 (-p.2))).map star * D.e2 (a.aux_sym_4347 p.2))
    (((aux_sym_10665.P.aux_lem_23687.comp continuous_fst.star.neg).matrix_mul ((aux_sym_7755.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (aux_sym_7755.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.aux_sym_1065 (a.aux_sym_4347 z) x y → 0 < ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ∧ aux_decl_156 D y * ‖D.aux_sym_9256 (D.e2 (a.aux_sym_4347 z)) x‖ ^ 2 =
      ‖D.aux_sym_9256 (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.aux_sym_4347 (-z))).map star * D.e2 (a.aux_sym_4347 z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (aux_sym_10665.Y.of_complex_lem_42 aux_lem_11768 a z) x hx y q
    have i : (D.e2 (a.aux_sym_4347 (-z))).map star * (D.e2 (a.aux_sym_4347 z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (aux_lem_11768 D).2.1 a (-z) z, neg_add_cancel, show a.aux_sym_4347 0 = 0 by simp [AuxStruct54.AuxNs3719.aux_sym_4347], aux_sym_10665.Y.aux_eq_lem_1009]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z aux_sym_7014 aux_sym_619 y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 aux_sym_619, Set.mem_iInter.2 aux_sym_7014⟩, rfl⟩).trans l
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k x (a.aux_sym_1588.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← aux_sym_5555, mul_div_mul_right _ _ (pow_pos aux_sym_5336 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 aux_sym_5336
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ aux_sym_5336).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end aux_sym_4729.aux_sym_3388.AuxNs3230
