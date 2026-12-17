import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero7
import Proofs.Polynomial.PolyComplexTendstoNeZero
import Proofs.Matrix.MatrixDetSubmodule10
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixComplexNorm39
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G
open Matrix Filter Topology aux_sym_6671.L NormedSpace
variable {n : ℕ} {L : MatrixSumStruct n} {x h v X : Fin n → ℝ} {a : ℝ}
def aux_sym_115 (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem aux_lem_25076 : Function.Injective aux_sym_115 := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold aux_sym_115 at e
  linarith))
theorem AuxNs2322.aux_sym_118 (t : AuxNs2322 L x h) (aux_sym_6589 : v ∈ aux_sym_7418 L h a) (h0 : v ≠ 0) : ∃ i, a = aux_sym_115 i := by
  unfold aux_sym_115
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (aux_sym_2411 t.mem t.p aux_sym_6589) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← aux_eq_lem_7499 t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up aux_sym_6589 ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem AuxNs2322.aux_sym_4629 (t : AuxNs2322 L x h) (hX : X ∈ aux_sym_5578 L h) (e : ∀ u ∈ aux_sym_7418 L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', aux_sym_10576 L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 t.mem.2 (aux_eq_lem_5542 t.mem t.p)
  have h0 : h ∈ aux_sym_5578 L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.aux_sym_74
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : aux_sym_5578 L h ≤ (aux_sym_7418 L h 0 ⊓ (aux_sym_5578 L h).comap (aux_sym_2332 L x).mulVecLin) ⊔ (aux_sym_7418 L h 1 ⊔ aux_sym_7418 L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.sum_eq_lem_80 z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := aux_iff_lem_1556.2 (c.aux_eq_lem_5794 s z)
    have h3 := aux_sym_2411 t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← aux_eq_lem_7499 t.mem (c.E s *ᵥ z), t.aux_sym_7269 h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ aux_mem_lem_1383 hu h2, ?_⟩
      show aux_sym_2332 L x *ᵥ _ ∈ aux_sym_5578 L h
      rw [neg_neg] at h3
      rw [(aux_lem_19859 t.mem.1).aux_sym_1028, aux_eq_lem_10312]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.aux_sym_7870 (aux_mem_lem_1383 hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ aux_sym_5578 L h, w ⬝ᵥ aux_sym_9261 L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [aux_eq_lem_8861, aux_eq_lem_10312 u, aux_sym_6328, sub_mulVec, aux_iff_lem_1556.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := aux_lem_12857 t.mem (by
    have h4 := h2 (aux_sym_2332 L x *ᵥ d) d1
    have h5 := aux_sym_2411 t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, aux_eq_zero_lem_949 h5 hb (by norm_num),
      aux_eq_zero_lem_949 h5 ha (by norm_num), add_zero, add_zero, aux_eq_lem_3627] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [aux_eq_lem_10312, mulVec_smul, aux_iff_lem_1556.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.aux_sym_7269 (aux_mem_lem_1383 hb ha) (by norm_num), aux_eq_lem_10312, aux_iff_lem_1556.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (exp_lem_16 b).mul (exp_lem_16 ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_eq_lem_88, one_mul, exp_eq_lem_88], ?_⟩
  rw [← mulVec_mulVec, aux_lem_14521 (v := h) (by rw [e1, mulVec_neg, aux_sym_8511, smul_mulVec, aux_sym_6513]; simp), e1,
    aux_lem_14521 (by rw [e2, mulVec_neg, aux_sym_6513, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem aux_sym_5325 {D : AuxStruct54} {b : D.AuxNs3719} {x h : aux_sym_3583 D.n ℝ} (hP : SubmoduleStruct6 b x h) (a : D.AuxNs3719)
    (ha : ∀ j, ad D.L ℝ h *ᵥ aux_sym_8218 (aux_sym_7755 (a.N j)) = aux_sym_8218 (aux_sym_7755 (a.N j))) : H.AuxNs427 a := by
  have hx : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : AuxNs2322 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_10332 hx.1, neg_mulVec], hP.aux_sym_9805, hP.aux_sym_7837⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (aux_sym_8218 (φ ∘ h)) *ᵥ u = u ∧ ∀ z, aux_sym_8218 (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ aux_sym_5578 D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, aux_iff_lem_1556.2 (hu.trans (one_smul _ _).symm), aux_sym_8218 (φ ∘ z), by
          rw [aux_eq_lem_7051, aux_eq_lem_11692, eq_of_matrix_linear_map_lem_13]⟩⟩
        rw [aux_eq_lem_7051, ← aux_eq_lem_3564, hu]
        exact congrArg aux_sym_8218 (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show aux_sym_8218 (φ ∘ _) = 0 from funext fun i => by simp [aux_sym_8218, aux_eq_zero_lem_1359]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, aux_sym_8407, aux_sym_6691⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, aux_sym_8407], fun z => ?_⟩
        convert add_mem (a2 z) (aux_sym_6691 z) using 1
        funext i
        simp [aux_sym_8218, aux_sym_5935, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [aux_sym_8511, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, aux_sym_4936⟩ := t.aux_sym_4629 (X := aux_sym_8218 (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.aux_sym_74
    have := (h1 p ((aux_iff_lem_1556.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((aux_iff_lem_1556.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at aux_sym_4936 ha
  have h_step_1272 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := aux_nonempty_lem_25 (hg.aux_sym_8060 eg hx).2 (aux_eq_lem_5542 (h := aux_sym_8218 X) (hg.aux_sym_8060 eg hx) (by
    rw [aux_sym_4936, hg.aux_sym_2332 eg, mulVec_mulVec, mul_assoc, h_step_1272, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = aux_sym_115 i := fun s m => by
    obtain ⟨v, v0, aux_sym_6589⟩ := c.aux_sym_7358 s m
    have h2 := (hg.aux_decl_130 eg).aux_sym_1028 (aux_sym_8218 X) v
    rw [aux_sym_6589, mulVec_smul, aux_sym_4936, mulVec_mulVec h, h_step_1272, one_mulVec] at h2
    exact t.aux_sym_118 (aux_iff_lem_1556.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (aux_sym_115 i) • c.E (aux_sym_115 i) := fun f =>
    (c.ext f (∑ i, f (aux_sym_115 i) • fun x : ℝ => if x = aux_sym_115 i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [aux_lem_25076.eq_iff]).trans (by simp only [map_sum, map_smul, aux_sym_6941.E])
  let ι : aux_sym_5046 D.n ℚ →+* aux_sym_5046 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have aux_sym_10448 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (aux_sym_115 i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((aux_sym_115 i - aux_sym_115 j)⁻¹ : ℚ) : ℝ) • (id - (aux_sym_115 j : ℝ) • 1)) fun j _ =>
        ⟨(aux_sym_115 i - aux_sym_115 j)⁻¹ • (ad D.L ℚ X - aux_sym_115 j • 1), by
          show _ = c.F _
          rw [aux_sym_10448, map_sub, aux_sym_10448, map_one, map_smul, map_sub, map_smul, map_one, c.id, aux_eq_lem_11692]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (aux_sym_115 i : ℝ) - aux_sym_115 j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (aux_lem_25076.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (aux_lem_25076.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.aux_eq_lem_14386 (a := aux_sym_115 4) ((ha j).trans (by rw [show aux_sym_115 4 = 1 by norm_num [aux_sym_115], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from eq_of_matrix_lem_481 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, aux_sym_6941.E, aux_sym_6941.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, aux_lem_25076.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_mem_lem_10 D ((-2 * Real.log s) • aux_sym_8218 X)
  rw [aux_sym_8511, show (-2 * Real.log s) • ad D.L ℝ (aux_sym_8218 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aux_sym_10448, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [aux_sym_115, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (aux_sym_8218 z)
    rw [show ι α *ᵥ _ = _ from eq_of_matrix_lem_481 _ _, aux_eq_lem_11692, aux_eq_lem_11692] at this
    rw [map_mul, map_mul]
    exact this

theorem aux_sym_546 (red : auxDef_12687) (sq : eventuallyNhdsFilterDef) : H.auxDef_8329 := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.aux_sym_3670 {y | ∃ P ∈ (PP : Set (aux_sym_5527 D.n)), D.aux_sym_22 P c y} {a | H.AuxNs427 a} AuxStruct54.AuxNs3719.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩ (hP.mono fun y h => ⟨⟨h.1, aux_lem_29828⟩, h⟩)
    exact ⟨a, aux_sym_5325 p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end aux_sym_6671.aux_sym_10665.G
