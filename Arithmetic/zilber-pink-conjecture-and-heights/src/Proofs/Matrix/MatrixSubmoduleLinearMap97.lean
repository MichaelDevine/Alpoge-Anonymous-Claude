import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388.AuxNs525
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix Complex Metric Filter Topology K
open aux_sym_298 (AuxStruct68)
open aux_sym_298.MvpolyMatrixNs34 (aux_sym_378)
variable {D : AuxStruct54} (c : AuxStruct68 D) {R b : ℕ}

def aux_sym_8472 (g g' : Matrix (Fin c.N) (Fin c.N) ℂ) (h : g * g' = 1) : AuxStruct68 D :=
  have e : ∀ v, g *ᵥ g' *ᵥ v = v := fun v => by rw [mulVec_mulVec, h, one_mulVec]
  have e' : ∀ v, g' *ᵥ g *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_eq_one_comm.1 h, one_mulVec]
  have o : IsOpen (g.mulVec ⁻¹' c.Ω) := c.op.1.preimage (continuous_const.matrix_mulVec continuous_id)
  have a : AnalyticOnNhd ℝ (fun v => c.pt (g *ᵥ v)) (g.mulVec ⁻¹' c.Ω) := fun v m =>
    AnalyticAt.comp (g := c.pt) (f := g.mulVec) (c.aux_sym_5420.1 _ m) (aux_sym_378 (g.mulVecLin.restrictScalars ℝ) v)
  { N := c.N
    B := c.B * g
    Ω := g.mulVec ⁻¹' c.Ω
    pt := fun v => c.pt (g *ᵥ v)
    cd := fun y => g' *ᵥ c.cd y
    op := ⟨o, c.op.2.1.linear_preimage (g.mulVecLin.restrictScalars ℝ),
      ((LinearMap.toContinuousLinearMap g'.mulVecLin).lipschitz.isBounded_image c.op.2.2.1).subset fun v m => ⟨_, m, e' v⟩,
      fun v w k => by
        rw [← mulVec_mulVec, ← mulVec_mulVec] at k
        rw [← e' v, c.op.2.2.2.1 k, e'], by rw [← Matrix.mul_assoc, c.op.2.2.2.2]⟩
    bij := ⟨fun v m => ⟨(c.bij.1 _ m).1, by rw [(c.bij.1 _ m).2, e']⟩, fun y m =>
      ⟨Set.mem_preimage.2 (Set.mem_of_eq_of_mem (e _) (c.bij.2 y m).1), by rw [e, (c.bij.2 y m).2.1], by rw [← mulVec_mulVec, e, (c.bij.2 y m).2.2]⟩⟩
    aux_sym_5420 := ⟨a, (continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.aux_sym_5420.2⟩
    cr := fun v m => aux_sym_298.MvpolyMatrixNs34.aux_decl_24 L.aux_lem_25823 L.aux_lem_31058 (c.B * g) (a v m).differentiableAt (mem_of_superset (o.mem_nhds m) fun x k =>
      ⟨(c.bij.1 _ k).1, by rw [← (c.bij.2 _ (c.bij.1 _ k).1).2.2, (c.bij.1 _ k).2, mulVec_mulVec]⟩)
    aux_sym_5811 := fun γ k v m => AnalyticAt.comp (g := g'.mulVec) (aux_sym_378 g'.mulVecLin _)
      (AnalyticAt.comp (g := fun v => c.cd (aux_sym_47 γ (c.pt v))) (f := g.mulVec) (c.aux_sym_5811 γ k _ m) (aux_sym_378 g.mulVecLin v)) }

theorem dim : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1

theorem aux_sym_7737 (B : Matrix (Fin D.n) (Fin c.N) ℂ) (h : ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) :
    ∃ g g' : Matrix (Fin c.N) (Fin c.N) ℂ, g * g' = 1 ∧ c.B * g = B := by
  have t : (LinearMap.range B.mulVecLin).comap c.B.mulVecLin = ⊤ := Submodule.eq_top_of_nonempty_interior' _ ⟨_, mem_interior.2
    ⟨c.Ω, fun v m => (h _ (c.bij.1 v m).1).imp fun w e => e.trans ((c.bij.2 _ (c.bij.1 v m).1).2.2.symm.trans
      (congrArg _ (c.bij.1 v m).2)), c.op.1, (c.bij.2 _ aux_sym_298.aux_sym_9507.aux_mem_lem_1004).1⟩⟩
  choose u hu using fun j => (t.ge (Submodule.mem_top (x := Pi.single j 1)) : ∃ w, B *ᵥ w = c.B *ᵥ Pi.single j 1)
  have e : B * (of u)ᵀ = c.B := Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)
  have i : IsUnit (of u)ᵀ := mulVec_injective_iff_isUnit.1 fun v w k => c.op.2.2.2.1 (by rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, k])
  rw [isUnit_iff_isUnit_det] at i
  exact ⟨_, _, nonsing_inv_mul _ i, by rw [← e, mul_nonsing_inv_cancel_right _ _ i]⟩

theorem small (h : aux_sym_2788 D R) : ∃ c : AuxStruct68 D, auxDef_6426 ℂ (A 106 R) c.B := by
  obtain ⟨c⟩ := aux_sym_4730.aux_sym_5800.aux_sym_6753 D
  have := AuxNs366.aux_lem_6265.aux_sym_10768 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_10768 h.1) c.N 0 := ⟨(dim c).trans h.2.1.1⟩
  obtain ⟨B, m, a⟩ := (aux_le_lem_6270 (AuxNs4961.aux_sym_7269 h.1 (j := 100)) (aux_sym_5 (aux_sym_10768 h.1) _ 100)
    (S := fun B : Matrix (Fin D.n) (Fin c.N) ℂ => ∀ y ∈ D.X, ∃ v, B *ᵥ v = D.co D.y₀ y) (aux_sym_10488 (aux_sym_10768 h.1) 100)
    fun y m => ⟨_, (c.bij.2 y m).2.2⟩).1
  obtain ⟨g, g', e, rfl⟩ := aux_sym_7737 c B m
  rw [AuxNs4961.aux_eq_lem_6854] at a
  exact ⟨aux_sym_8472 c g g' e, fun j => AuxNs4961.aux_eq_lem_6854 (j := 1) (k := 105) ▸ (AuxNs366.aux_sym_8548.2.2 _ _ (AuxNs4961.aux_sym_7269 h.1)).2 fun i => a (j.1, j.2.1, i)⟩

def G (v : Fin c.N → ℂ) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ c.B *ᵥ v = D.co D.y₀ y
variable {c} {v : Fin c.N → ℂ} {y : aux_sym_3583 D.n ℝ}
theorem G.aux_decl_368 (h : G c v y) : c.cd y = v := c.op.2.2.2.1 ((c.bij.2 y h.1).2.2.trans h.2.symm)
theorem G.aux_sym_208 (h : G c v y) : v ∈ c.Ω := h.aux_decl_368 ▸ (c.bij.2 y h.1).1
theorem G.aux_sym_283 (h : G c v y) : c.pt v = y := h.aux_decl_368 ▸ (c.bij.2 y h.1).2.1
theorem aux_lem_13609 (h : y ∈ D.X) : G c (c.cd y) y := ⟨h, (c.bij.2 y h).2.2⟩
theorem aux_lem_9315 (h : v ∈ c.Ω) : G c v (c.pt v) := by
  have := aux_lem_13609 (c := c) (c.bij.1 v h).1
  rwa [(c.bij.1 v h).2] at this
theorem of_complex_lem_460 {s : Sc} {j : ℕ} (h : auxDef_6426 ℂ (s.aux_sym_326 j) c.B) : K.aux_sym_8737 ℝ s c.B (j + 1) :=
  ⟨fun y => (K.aux_sym_8737.aux_decl_157 (K := ℝ) (z := c.B y.1 y.2.1) (h (y.1, y.2.1, ()))).al y.2.2⟩
section
variable {s : Sc} {j k : ℕ} [aux_sym_5171 auxDef_4665 s] [u : aux_sym_4596 s D j] [K.aux_sym_8737 ℝ s c.B k]
instance h_step_49005 : aux_sym_2733 s c.N j := ⟨(dim c).trans u.h.2.1.1⟩
theorem complex_lem_269 : aux_sym_7622 auxDef_4665 s (fun _ (p : (Fin c.N → ℂ) × aux_sym_3583 D.n ℝ) => G c p.1 p.2) (max j k + 70) :=
  (inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : (Fin c.N → ℂ) × aux_sym_3583 D.n ℝ) => p.2 ∈ D.X ∧ c.B *ᵥ p.1 = D.co D.y₀ p.2) _).up'
instance aux_sym_3888 {α : Type} [AuxNs165 ℝ α] {f : α → Fin c.N → ℂ} {g : α → aux_sym_3583 D.n ℝ} {i l : ℕ} [aux_sym_3623 ℝ s f i] [aux_sym_3623 ℝ s g l] :
    aux_sym_7622 auxDef_4665 s (fun _ a => G c (f a) (g a)) (max (max j k + 70) (max i l) + 1) := complex_lem_269.comp₂ (S := fun _ => G c) α f g i l
end

theorem aux_sym_10973 {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {f : E → E'} {K : Set E} (k : IsCompact K) (a : AnalyticOnNhd ℝ f K) : ∀ᶠ u : ℝ in atTop, ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ u * ‖x - y‖ := by
  obtain ⟨C, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact k (f := f) fun x m =>
    let ⟨C, t, ht, h⟩ := ((a x m).contDiffAt (n := 1)).exists_lipschitzOnWith
    ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact (eventually_ge_atTop (C : ℝ)).mono fun u l x m y m' =>
    (h.norm_sub_le m m').trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))
theorem aux_sym_1588 (D : AuxStruct54) (t : ℝ) : IsCompact (D.X ∩ closedBall 0 t) :=
  (isCompact_closedBall 0 t).inter_left (L.aux_lem_25823 _ D.L _ D.mem).2.2.2.1

variable (c)
theorem aux_sym_390 : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖v‖ ≤ u :=
  let ⟨C, h⟩ := c.op.2.2.1.exists_norm_le
  (eventually_ge_atTop C).mono fun _ l v _ m => (h v m.aux_sym_208).trans l
theorem aux_decl_150 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → (∀ w, (1 + t) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ u := by
  have s : (⋂ w ∈ c.Ωᶜ, {v | 1 ≤ (1 + t) * ‖w - v‖}) ⊆ c.Ω := fun v m => by_contra fun n => by
    have : 1 ≤ (1 + t) * ‖v - v‖ := Set.mem_iInter₂.1 m v n
    rw [sub_self, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos
  obtain ⟨C, h⟩ := (isCompact_of_isClosed_isBounded (isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop))
    (c.op.2.2.1.subset s)).exists_bound_of_continuousOn (c.aux_sym_5420.1.continuousOn.mono s)
  exact (eventually_ge_atTop C).mono fun u l v y m k => m.aux_sym_283 ▸ (h v (Set.mem_iInter₂.2 fun w n => not_lt.1 fun q =>
    (k w q).elim fun _ p => n p.aux_sym_208)).trans l
theorem e2 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w, u * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ u * ‖w - v‖ := by
  have k := (aux_sym_1588 D t).image_of_continuousOn (c.aux_sym_5420.2.mono Set.inter_subset_left)
  obtain ⟨δ, δ0, s⟩ := k.exists_cthickening_subset_open c.op.1 (Set.image_subset_iff.2 fun y m => (c.bij.2 y m.1).1)
  filter_upwards [aux_sym_10973 k.cthickening (c.aux_sym_5420.1.mono s), eventually_ge_atTop δ⁻¹] with u h l v y m n w q
  have p : v ∈ c.cd '' (D.X ∩ closedBall 0 t) := ⟨y, ⟨m.1, mem_closedBall_zero_iff.2 n⟩, m.aux_decl_368⟩
  have p' := mem_cthickening_of_dist_le w v δ _ p (by
    rw [dist_eq_norm, ← inv_mul_le_one₀ δ0]; exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans q)
  exact ⟨_, aux_lem_9315 (s p'), m.aux_sym_283 ▸ h w p' v (self_subset_cthickening _ p)⟩
theorem aux_sym_7858 (t : ℝ) : ∀ᶠ u : ℝ in atTop, ∀ v y, G c v y → ‖y‖ ≤ t → ∀ w x, G c w x → ‖w - v‖ ≤ u * ‖x - y‖ := by
  obtain ⟨F, -, hF⟩ := aux_sym_298.aux_sym_3719.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [aux_sym_10973 (aux_sym_1588 D (t + 1)) (f := fun y => F (D.co D.y₀ y)) fun y m => AnalyticAt.comp (g := F)
    (aux_sym_378 (F.restrictScalars ℝ) _) (aux_sym_298.MvpolyMatrixNs34.analytic_lem L.aux_lem_25823 L.aux_lem_31058 aux_sym_298.aux_sym_9507.aux_mem_lem_1004 m.1), eventually_ge_atTop (C + C)] with u h l v y m n w x m'
  have k := (norm_sub_le w v).trans ((add_le_add (hC w m'.aux_sym_208) (hC v m.aux_sym_208)).trans l)
  rcases le_total ‖x‖ (t + 1) with q | q
  · have := h x ⟨m'.1, mem_closedBall_zero_iff.2 q⟩ y ⟨m.1, mem_closedBall_zero_iff.2 (by linarith)⟩
    rwa [hF _ m.1, hF _ m'.1, m.aux_decl_368, m'.aux_decl_368] at this
  · exact k.trans (le_mul_of_one_le_right ((norm_nonneg _).trans k) (by linarith [norm_sub_norm_le x y]))

section
variable {s : Sc} [aux_sym_5171 auxDef_4665 s] [aux_sym_4596 s D 0] [K.aux_sym_8737 ℝ s c.B 1]
theorem aux_decl_271 : aux_sym_6662 (s.aux_sym_326 99) fun u : ℝ => ∀ v y, G c v y → ‖v‖ ≤ u := aux_lem_13881 s 99
theorem aux_decl_247 : aux_sym_6662 (s.aux_sym_326 99) fun p : ℝ × ℝ => ∀ v y, G c v y → (∀ w, (1 + p.1) * ‖w - v‖ < 1 → ∃ x, G c w x) → ‖y‖ ≤ p.2 := aux_sym_10488 s 99
theorem aux_decl_328 : aux_sym_6662 (s.aux_sym_326 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w, p.2 * ‖w - v‖ ≤ 1 → ∃ x, G c w x ∧ ‖x - y‖ ≤ p.2 * ‖w - v‖ :=
  aux_sym_10488 s 99
theorem aux_lem_570 : aux_sym_6662 (s.aux_sym_326 99) fun p : ℝ × ℝ => ∀ v y, G c v y → ‖y‖ ≤ p.1 → ∀ w x, G c w x → ‖w - v‖ ≤ p.2 * ‖x - y‖ := aux_sym_10488 s 99
end

theorem aux_sym_78 (h : aux_sym_2788 D R) (a : auxDef_6426 ℂ R c.B) (l : A 100 R ≤ b) : AuxStruct76 D b c := by
  have := AuxNs366.aux_lem_6265.aux_sym_10768 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  have := of_complex_lem_460 (s := aux_sym_10768 h.1) (j := 0) a
  have B := AuxNs4961.aux_sym_7269 h.1 (j := 99)
  have l' : A 1 (A 99 R) ≤ b := AuxNs4961.aux_eq_lem_6854.trans_le l
  refine ⟨aux_lem_25768 a ((AuxNs4961.aux_sym_151 le_rfl).trans l), fun v ρ r s => ?_, fun y m => ⟨aux_lem_25851 B (aux_decl_271 c (s := aux_sym_10768 h.1)) (aux_sym_390 c) l' le_rfl _ y (aux_lem_13609 m),
    fun w q => ?_, fun x m' => ?_⟩⟩
  · have aux_sym_6612 := one_pos.trans_le r
    refine of_eventually_filter_lem_11 B (aux_decl_247 c (s := aux_sym_10768 h.1)) (aux_decl_150 c) (fun t t' u t0 l k v y m n => k v y m fun w q => n w
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt q)) l' (sub_nonneg.2 r) (by rw [add_sub_cancel]) v _
      (aux_lem_9315 (s (mem_ball_self (inv_pos.2 aux_sym_6612)))) fun w q => ⟨_, aux_lem_9315 (s ?_)⟩
    rw [add_sub_cancel] at q
    rwa [mem_ball_iff_norm, ← one_div, lt_div_iff₀' aux_sym_6612]
  · obtain ⟨x, m', k⟩ := of_eventually_filter_lem_11 B (aux_decl_328 c (s := aux_sym_10768 h.1)) (e2 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := aux_sym_68 b y) le_rfl _ y (aux_lem_13609 m) le_rfl w (by rwa [mem_closedBall_iff_norm, ← one_div, le_div_iff₀' aux_lt_lem_489] at q)
    exact ⟨m'.aux_sym_208, m'.aux_sym_283 ▸ k⟩
  · exact of_eventually_filter_lem_11 B (aux_lem_570 c (s := aux_sym_10768 h.1)) (aux_sym_7858 c) (fun t t' u t0 l k v y m n => k v y m (n.trans l)) l' (norm_nonneg y)
      (u := aux_sym_68 b y) le_rfl _ y (aux_lem_13609 m) le_rfl _ x (aux_lem_13609 m')

theorem aux_lem_3248 (h : aux_sym_2788 D R) (l : A 206 R ≤ b) : complexDef_282 D R b :=
  ⟨(small h).imp fun c a => aux_sym_78 c (aux_lem_30134 h (AuxNs4961.aux_sym_151 le_rfl)) a (AuxNs4961.aux_eq_lem_6854.trans_le l), fun c a => aux_sym_78 c h a ((AuxNs4961.up le_rfl).trans l)⟩
theorem aux_sym_6753 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_11976 (aux_sym_8270 F) := fun _ R _ h l => aux_lem_3248 h ((aux_sym_4136 g (n := 99) (by omega) R).trans l)

end aux_sym_4729.aux_sym_3388.AuxNs525
