import Proofs.MvPolynomial.MvpolyMatrixComplexMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
namespace N
theorem of_matrix_complex_lem_127 {T U : ℂ → aux_sym_3628 (g + r)} (hT : complexDistDef_15 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, AnalyticAt ℂ S fun i j => T t i j) (aux_sym_1384 : ∀ t, U t = T t + aux_sym_161 g (Matrix.of (S (T t)))) :
    aux_sym_8435 (aux_sym_6188 U) := fun p => by
  simp only [aux_sym_6188, aux_sym_1384, Matrix.add_apply, aux_sym_161, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm p.1 = i, finSumFinEquiv.symm p.2 = j
  refine (hT.1 p).fun_add ?_
  rcases i with i | i <;> rcases j with j | j
  iterate 3 exact differentiableOn_const (0 : ℂ)
  exact fun t h => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((h1 t h).comp_of_eq (complex_dist_lem_7 hT t h) rfl) i)
    j).differentiableAt.differentiableWithinAt
theorem complex_le_lem_8 (l : aux_sym_3875) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {p : aux_sym_3628 (g + r)} (hp : p ∈ aux_sym_10858 g r) :
    (aux_sym_9204 ℂ 𝔲).map (aux_sym_3150 ℂ g r) ≤ aux_sym_5617 (aux_decl_215 g 𝔲) p := by
  rintro _ ⟨S, d1, rfl⟩
  obtain ⟨-, m1, -, aux_sym_1112⟩ := ((l.fld_1691 g r).2.2 p hp).2.2.2.2.2 𝔲 hu
  obtain ⟨𝒬, aux_sym_1323, aux_sym_1492⟩ := l.fld_820 g r _ _ m1
  refine aux_sym_1492 _ fun P hP => ?_
  rw [funext fun t : ℂ => aux_sym_1323 P hP (p + t • aux_sym_3150 ℂ g r S) (aux_sym_1112.ge ⟨_, Submodule.smul_mem _ t d1, by rw [← map_smul]; rfl⟩),
    deriv_const]
theorem complex_analytic_lem_16 {T : ℂ → aux_sym_3628 (g + r)} (hT : complexDistDef_15 T) {S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ}
    (h : AnalyticAt ℂ S (T 0)) {P : aux_sym_3628 (g + r) → Prop} (h' : ∀ᶠ p in 𝓝[aux_sym_10858 g r] (T 0), P p) :
    ∀ᶠ t in 𝓝 0, (AnalyticAt ℂ S fun i j => T t i j) ∧ P (T t) :=
  have c := (complex_dist_lem_7 hT 0 (mem_ball_self one_pos)).continuousAt
  (c.eventually h.eventually_analyticAt).and (((tendsto_nhdsWithin_iff (f := T)).2
    ⟨c, eventually_of_mem (ball_mem_nhds _ one_pos) hT.2⟩).eventually h')
end N
open N

theorem aux_lem_33146 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (ju : complexDistDef_21) (aux_sym_7230 : aux_sym_8091) : complexDistDef_19 := fun g =>
    AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (b.fld_134 g) (ju g)) (aux_sym_7230 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, aux_sym_7230⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.fld_1274 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, aux_sym_5944⟩ := s1 _ hp
  obtain ⟨aux_sym_7098, -, -, S, aux_sym_9858, aux_sym_4813⟩ := s2 Z _ aux_sym_5944
  obtain ⟨T, hT, e0, r1, -, r2, aux_sym_1252⟩ := complex_dist_of_eventually_lem l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ aux_sym_9204 ℂ 𝔲 ∧ p + aux_sym_161 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (complex_analytic_lem_16 hT₁ aux_sym_9858 aux_sym_4813)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact aux_mem_lem_1481 _ hp)⟩
  rw [e0] at hp aux_sym_7098 t2 ⊢
  have m := fun T h => ((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, aux_sym_1384⟩ : ∃ U : ℂ → aux_sym_3628 (g + r), ∀ t, U t = T t + aux_sym_161 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ aux_sym_179 (aux_decl_215 g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, aux_sym_1384 t⟩
  have a3 := of_matrix_complex_lem_127 hT (fun t h => (r1 t h).2.1) aux_sym_1384
  have aux_sym_6438 := a1 0 z0
  have w := fun T T' h h' => ((l.fld_256 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.aux_sym_10487 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((aux_sym_7230 r 𝔲 D V hV _ hp).1 _ aux_sym_6438.1 ((D.sep _ hp _ aux_sym_6438.1).2 (aux_mem_lem_2483 _ aux_sym_6438))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (aux_sym_7098 aux_sym_6438) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [aux_sym_1384]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 aux_sym_8407 aux_sym_6691 => finrank_complex_of_submodule_lem_2 G hT.1 a3 (r2 _ h2) (U := aux_sym_5617 (𝔩 ⊓ aux_sym_2974 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (aux_sym_1252 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp aux_sym_6438, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact aux_mem_lem_1481 _ (hT.2 t ht)
  rw [((l.fld_256 g r _ _ aux_sym_8407).2.2.2.1 _ ((m _ aux_sym_6438.1).1.aux_sym_9307 l)).2.2.1]
  exact ⟨mem_of_complex_dist_lem_3 l h aux_sym_8407 aux_sym_6691, aux_le_lem_7238 le_sup_right _ (complex_le_lem_8 l D.symm aux_sym_6438.1 (mem_of_submodule_complex_lem_12 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [aux_sym_1384, add_sub_cancel_left]; rfl⟩))⟩
end aux_sym_2832
