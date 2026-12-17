import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Topology.ComplexTendstoEventually4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.Y
open Matrix Complex Filter Topology Metric
open aux_sym_6671.N (AuxNs120 complexDef_122 auxDef_11238)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_2164)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150 aux_eq_lem_10405)
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_10532 aux_eq_lem_4990 aux_eq_lem_8366)
variable {D : AuxStruct54} {γ : aux_sym_5527 D.n}

theorem aux_sym_2966 (γ δ : aux_sym_5527 D.n) (x : aux_sym_3583 D.n ℝ) : aux_sym_47 γ (aux_sym_47 δ x) = aux_sym_47 (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (aux_eq_lem_4990 γ δ).symm)
theorem aux_eq_lem_1810 (x : aux_sym_3583 D.n ℝ) : aux_sym_47 1 x = x := (congrArg (· *ᵥ x) L.aux_eq_lem_9070).trans (one_mulVec x)
theorem aux_mem_lem_833 (h : auxDef_4889 D.L D.y₀ γ) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : aux_sym_47 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem eq_of_complex_lem_309 (h : auxDef_4889 D.L D.y₀ γ) (Z : aux_sym_3583 D.n ℂ) : D.e2 (aux_sym_364 D γ *ᵥ Z) * aux_sym_364 D γ = aux_sym_364 D γ * D.e2 Z := by
  have e : ad D.L ℂ (aux_sym_364 D γ *ᵥ Z) * aux_sym_364 D γ = aux_sym_364 D γ * ad D.L ℂ Z := ((aux_eq_lem_10405 h).1.2 Z).symm
  rw [AuxStruct54.e2, AuxStruct54.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem sum_eq_lem_439 (R : Type) [CommRing R] (γ : aux_sym_5527 D.n) {m : ℕ} (N : Fin m → aux_sym_3583 D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = aux_sym_7426 R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem of_complex_lem_970 (aux_sym_1524 : auxDef_11238) (h : auxDef_4889 D.L D.y₀ γ) (a : D.AuxNs3719) (z : Fin a.m → ℂ) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X)
    (t : D.aux_sym_1065 (a.aux_sym_4347 z) x y) : AuxNs120 D (D.e2 (aux_sym_364 D γ *ᵥ a.aux_sym_4347 z)) ∧ D.aux_sym_1065 (aux_sym_364 D γ *ᵥ a.aux_sym_4347 z) (aux_sym_47 γ x) (aux_sym_47 γ y) := by
  have a1 : AuxNs120 D (D.e2 (aux_sym_364 D γ *ᵥ a.aux_sym_4347 z)) := by
    rw [← mul_nonsing_inv_cancel_right (aux_sym_364 D γ) (D.e2 _) (aux_eq_lem_10405 h).1.1, eq_of_complex_lem_309 h]
    exact aux_sym_2164 (aux_sym_2164 (aux_eq_lem_10405 h).1 (of_complex_lem_42 aux_sym_1524 a z)) (N.MatrixDetNs5.aux_lem_273 (aux_eq_lem_10405 h).1 (mul_nonsing_inv _ (aux_eq_lem_10405 h).1.1))
  exact ⟨a1, (aux_lem_12298 aux_sym_1524 hx (aux_eq_lem_10405 h).1 ((aux_eq_lem_10405 h).2.2 x hx) a1).2
    (eq_of_complex_lem_309 h _ ▸ (aux_lem_12298 aux_sym_1524 hx (of_complex_lem_42 aux_sym_1524 a z) t (aux_eq_lem_10405 h).1).1 ((aux_eq_lem_10405 h).2.2 y t.1))⟩
theorem aux_eq_lem_5598 (aux_sym_1524 : auxDef_11238) (h : auxDef_4889 D.L D.y₀ γ) (a : D.AuxNs3719) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (t : D.aux_sym_1065 (aux_sym_364 D γ *ᵥ a.aux_sym_4347 z) (aux_sym_47 γ x) y) : ∃ y', D.aux_sym_1065 (a.aux_sym_4347 z) x y' ∧ y = aux_sym_47 γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (aux_lem_30529 aux_sym_1524 (aux_mem_lem_833 h hx) (of_complex_lem_970 aux_sym_1524 h a z hx t').1 t).symm.trans
    (aux_lem_30529 aux_sym_1524 (aux_mem_lem_833 h hx) (of_complex_lem_970 aux_sym_1524 h a z hx t').1 (of_complex_lem_970 aux_sym_1524 h a z hx t').2)⟩
def linearMapNormDef (aux_sym_1524 : auxDef_11238) (h : auxDef_4889 D.L D.y₀ γ) (a : D.AuxNs3719) : D.AuxNs3719 where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := aux_sym_47 γ '' a.K
  aux_sym_1588 := ⟨a.aux_sym_1588.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => aux_mem_lem_833 h (a.aux_sym_1588.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  aux_sym_1126 i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.aux_sym_1126 i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.aux_sym_1126 i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [sum_eq_lem_439]; exact (of_complex_lem_970 aux_sym_1524 h a z m t).2⟩
  aux_sym_2926 := by
    obtain ⟨B, hB⟩ := a.aux_sym_2926
    refine ⟨‖LinearMap.toContinuousLinearMap (aux_sym_7426 ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [sum_eq_lem_439] at tr ⊢
    obtain ⟨y, t', rfl⟩ := aux_eq_lem_5598 aux_sym_1524 h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.aux_sym_1588.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (aux_sym_7426 ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem eq_of_complex_lem_101 (aux_sym_1524 : auxDef_11238) (h : auxDef_4889 D.L D.y₀ γ) (a : D.AuxNs3719) (z : Fin a.m → ℂ) :
    (linearMapNormDef aux_sym_1524 h a).aux_sym_4347 z = aux_sym_364 D γ *ᵥ a.aux_sym_4347 z := sum_eq_lem_439 ℂ γ a.N z
theorem aux_lem_24706 (aux_sym_1524 : auxDef_11238) (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (h : auxDef_4889 D.L D.y₀ γ) (h' : auxDef_4889 D.L D.y₀ γ⁻¹) {a : D.AuxNs3719} {k f}
    (l : AuxNs1402 a k f) : AuxNs1402 (linearMapNormDef aux_sym_1524 h a) k (aux_sym_120 D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (h_step_5116 D).2.1 (aux_sym_364 D γ⁻¹)
  obtain ⟨R, hR⟩ := (linearMapNormDef aux_sym_1524 h a).aux_sym_1588.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.aux_sym_9256 (aux_sym_364 D γ⁻¹) (aux_sym_47 γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (aux_mem_lem_833 h (a.aux_sym_1588.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (of_complex_lem_42 aux_sym_1524 _ z) _ (aux_mem_lem_833 h (a.aux_sym_1588.2 hx)) y t).2.1 (aux_sym_364 D γ⁻¹)
  have c2 := ((cn D).1 _ (aux_eq_lem_10405 h').1 _ (aux_mem_lem_833 h (a.aux_sym_1588.2 hx)) _ ((aux_eq_lem_10405 h').2.2 _ (aux_mem_lem_833 h (a.aux_sym_1588.2 hx)))).2.1
    (D.e2 (a.aux_sym_4347 z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (aux_eq_lem_10405 h').1 _ t.1 _ ((aux_eq_lem_10405 h').2.2 _ t.1)).1
  rw [eq_of_complex_lem_101 aux_sym_1524 h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := aux_eq_lem_5598 aux_sym_1524 h a hz (a.aux_sym_1588.2 hx) t
  rw [← eq_of_complex_lem_309 h', mulVec_mulVec, show aux_sym_364 D γ⁻¹ * aux_sym_364 D γ = 1 from (aux_eq_lem_10532 γ).2, one_mulVec, c2, aux_sym_2966, inv_mul_cancel,
    aux_eq_lem_1810] at c1
  rw [aux_sym_120, aux_sym_2966, inv_mul_cancel, aux_eq_lem_1810, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.aux_sym_9256 _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def auxDef_4987 : Prop := ∀ (D : AuxStruct54) (M : ℕ) U y, 0 < M → D.aux_sym_5787 U y → ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧
  (∀ x ∈ D.aux_sym_179 U y, ∃ γ ∈ D.aux_sym_5807 M, ∃ a ∈ 𝒞, aux_sym_47 γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.aux_sym_179 U y ∧ (∀ j, aux_sym_7755 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.AuxStruct153 M k f ∧ AuxNs1402 a k f
theorem aux_lem_10173 (red : auxDef_12687) (aux_sym_1524 : auxDef_11238) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_7538 : F.auxDef_3095) (cn : auxDef_10560) (h_step_5116 : subalgebraComplexDef_3) (bp : auxDef_6114) : auxDef_4987 := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.aux_sym_5807 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.aux_sym_5807 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : aux_sym_5527 D.n, (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ := fun γ => by
    rw [show aux_sym_4062 (aux_sym_5088 γ) = aux_sym_7426 ℝ γ by ext; simp [aux_sym_4062, aux_sym_5088]]; rfl
  have aux_sym_8248 := fun γ : D.aux_sym_5807 3 => aux_sym_6849 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 aux_sym_2616 using fun p : aux_sym_5527 D.n × D.aux_sym_5807 3 => bp D M p.1 c _ _ M0 c0 (aux_sym_8248 p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, aux_sym_1183, aux_sym_6445⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : aux_sym_5527 D.n × D.aux_sym_5807 3 | p.1 ∈ PP ∧ (aux_sym_47 p.2.1 '' D.aux_sym_179 U y ∩ {x | D.aux_sym_22 p.1 c x}).Nonempty})
    (f := fun p => (p.1, aux_sym_47 p.2.1 '' D.aux_sym_179 U y, aux_sym_7426 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => aux_sym_7538 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, linearMapNormDef aux_sym_1524 (ib _ p.2.2) '' 𝒞 p, aux_sym_1183.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := aux_sym_6445.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ aux_sym_47 p.2.1 '' D.aux_sym_179 U y = aux_sym_47 γ '' D.aux_sym_179 U y ∧ aux_sym_7426 (ZMod M) p.2.1 = aux_sym_7426 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (aux_sym_47 γ x) (by rw [← (aux_sym_8248 p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := aux_eq_lem_4990 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (aux_eq_lem_10532 _).2, ← L.aux_eq_lem_9070] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← aux_sym_2966]
      exact (congrArg (D.aux_sym_1065 · _ _) (eq_of_complex_lem_101 aux_sym_1524 (ib _ p.2.2) a _)).mpr (of_complex_lem_970 aux_sym_1524 (ib _ p.2.2) a _ (a.aux_sym_1588.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨aux_sym_8407, aux_sym_6691, k, f, aux_sym_5270, hf, l⟩ := aux_sym_2616 p a ha
    refine ⟨?_, fun j => ?_, k, _, aux_sym_5270, ((h_step_5116 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      aux_lem_24706 aux_sym_1524 cn h_step_5116 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (aux_sym_8248 p.2).2.1.ge (aux_sym_8407 hx)
      rwa [q, aux_sym_2966, inv_mul_cancel, aux_eq_lem_1810]
    · obtain ⟨x, hx, e⟩ := aux_sym_6691 j
      have : aux_sym_7755 ((linearMapNormDef aux_sym_1524 (ib _ p.2.2) a).N j) = aux_sym_7426 ℚ p.2.1⁻¹ *ᵥ aux_sym_7755 (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (aux_sym_5088 p.2.1).mulVecLin x = aux_sym_7426 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (aux_eq_lem_10532 _).2, one_mulVec]
theorem aux_lem_19650 (h : auxDef_4987) : AuxNs317.auxDef_7998 := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.aux_lem_29828⟩, fun x hx => (c x hx).2.2⟩

end aux_sym_6671.aux_sym_10665.Y
