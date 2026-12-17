import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldPlaceMatrixLe20

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs2630

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 aux_sym_3661 AuxNs1968 aux_sym_7037
open scoped Classical

theorem finrank_ring_hom_le_lem_3 (G : aux_sym_3661.AuxStruct184) (fn : ringHomComplexDef_55) (gb : matrixDetLinIndepDef) (pi : ringHomComplexNormDef_8) :
    ∃ c₀ : ℕ × ℕ × ℕ → ℝ, AuxNs5212 c₀ ∧ ∀ N₀ N m r : ℕ, m * N₀ ^ 2 + N₀ ≤ N → 0 < m → ∃ A : ℝ, A = c₀ (N₀, m, r) ∧
    numberFieldDef_40 fun F K _ _ _ _ _ _ P => ∀ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ),
      AuxStruct207 P X b N₀ → finrank aux_sym_7787 (X.R m 0) = r → aux_sym_6503 X b N m V → numberFieldDef_25 fun E _ _ _ =>
        ∀ (C : AuxNs2369 E) (j : C.field →+* K), aux_sym_5838 C j → (∀ y, P.AuxNs243 F y → y ∈ Set.range j) →
          placeMatrixDef E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.aux_sym_5632, G.place, G.fld_2074, G.fld_1256⟩
  obtain ⟨c₁, t₁, pi⟩ := pi
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * (c₁ (p.1, p.2.1 * 2) +
    (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial), AuxNs5212.aux_lem_30031 (AuxNs5212.log_lem_52 (by fun_prop))
      (AuxNs5212.aux_lem_9962 (by fun_prop) (AuxNs5212.aux_lem_30031 (by fun_prop) (AuxNs5212.aux_lem_9962 (by fun_prop) (AuxNs5212.log_lem_52 (by fun_prop))))),
    fun N₀ N m r hN hm => ?_⟩
  obtain ⟨A, e₁, hA, hinf⟩ := pi N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), by rw [e₁], ?_⟩
  clear e₁
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj aux_sym_8683 r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → aux_sym_7787, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with h_step_41706
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue aux_sym_7787 ℝ) (Q : Fin r → aux_sym_9762 aux_sym_7787 K), (∀ j, (Q j).aux_decl_218 0 X.x) →
      det_aux v X b m f Q = v D * det_aux v X b m f₀ Q := fun v Q hQ => by
    rw [← det_sum_eq_of_matrix_lem_23 c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (det_aux v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, aux_sym_5944⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => aux_sym_5944 a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue aux_sym_7787 ℝ), (∀ a, v' (up a) = v a) →
      0 < iSupDef_4 v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have aux_sym_7635 : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (iSupDef_4 (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := aux_sym_3732 hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (aux_le_lem_901 (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [matrix_det_eq_lem_90, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m aux_sym_8683 hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.aux_decl_218 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.aux_lem_585 c.aux_sym_7194 c.aux_sym_3120 c.fld_124 c.aux_sym_7926 h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have aux_sym_10106 : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have aux_sym_4725 : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (iSupDef_4 (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have aux_sym_6589 : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.aux_sym_5051, up, map_natCast (algebraMap E' aux_sym_7787)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.aux_sym_5051 v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := aux_sym_3732 (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.aux_sym_5051 v))
        (aux_le_lem_901 (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [matrix_det_eq_lem_90, B.aux_sym_5051, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, aux_sym_6589, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := aux_sym_5944 D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * aux_decl_136 fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (iSupDef_4 (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have aux_sym_7098 := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have aux_sym_8753 : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v aux_sym_6589 =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul aux_sym_6589) rfl
  obtain ⟨S, hS⟩ := (((aux_sym_8753.union s1.1).union aux_sym_7098.1).union s2).exists_finset_coe
  have e1 := B.place_fld fun l => Real.log (l (γ l).det)
  have e2 := B.aux_sym_5018 _ u1
  have aux_sym_7858 := s1.2
  have aux_sym_755 := aux_sym_7098.2
  have aux_sym_6595 := hV E' T fun a ha => aux_sym_5944 a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.aux_sym_134, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at aux_sym_7858
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at aux_sym_755
  rw [Ext.aux_sym_134, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at aux_sym_6595
  have aux_sym_7167 := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (aux_sym_7635 v) (Nat.cast_nonneg v.mult)
  have aux_sym_4350 := Finset.sum_le_sum (s := S) fun v _ => aux_sym_4725 v
  have aux_sym_5151 : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, aux_sym_5151] at aux_sym_7167
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, aux_sym_755] at aux_sym_4350
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [AuxNs9.aux_sym_10069, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem aux_lem_1918 (G : aux_sym_3661.AuxStruct184) (sp : AuxNs96.AuxNs263) (pi : ringHomComplexNormDef_8) (lo : placeMatrixFinrankDef) : finrankDef_68 := by
  have gb := AuxNs1376 G.aux_sym_5632 G.fld_2074.eq (AuxNs4277 G.aux_sym_5632 G.val) aux_lem_9684
  have aux_sym_5495 := AuxNs2118 G.aux_sym_6791
  have aux_sym_4070 := AuxNs2431 G.aux_sym_5632 G.place G.aux_sym_6791 G.aux_sym_9971 G.aux_sym_2496 G.fld_2239 G.aux_sym_7349 G.aux_sym_8957 G.fld_2952 aux_sym_5495
  have ex := AuxNs5182 G.aux_sym_6791 G.place
  obtain ⟨c₁, t₁, lo⟩ := lo
  obtain ⟨c₂, t₂, fl⟩ := finrank_ring_hom_le_lem_3 G (aux_lem_2983 G.aux_sym_5632 G.aux_sym_6791 G.aux_sym_9971 G.fld_1750 aux_sym_5495) gb pi
  obtain ⟨r₀, t₀, e₀⟩ : ∃ r₀ : ℕ × ℕ → ℕ, AuxNs5212 r₀ ∧ ∀ w g, r₀ (w, g) = if w = 1 then g else dim g w :=
    ⟨fun p => if p.1 = 1 then p.2 else dim p.2 p.1, AuxNs5212.aux_sym_224 (g := fun p => p.2 + dim p.2 p.1)
      (by unfold dim; fun_prop) fun p => by split_ifs <;> omega, fun _ _ => rfl⟩
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1), p.2.2.2.2))
    (c₂ (p.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1))), by fun_prop, fun N₀ N w g ε hε hN hw hg => ?_⟩
  obtain ⟨A, e₁, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', e₂, hA'⟩ := fl N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', by rw [e₁, e₂, ← e₀], fun F K _ _ _ _ _ _ C j hj n P X s b V hgen aux_sym_8683 hP hV => ?_⟩
  clear e₁ e₂
  have hr : finrank aux_sym_7787 (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim aux_sym_7787 K X w hg).2.1 h, (sp.dim aux_sym_7787 K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] aux_sym_7787 := IsAlgClosed.lift
    let _ : Algebra E aux_sym_7787 := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', h_step_32952⟩ := ex F K C j hj n P aux_sym_8683 E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.AuxNs243 F y → y ∈ Set.range j' := fun y hy => (h_step_32952 y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (aux_sym_4070 E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, h_step_26873, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← h_step_26873, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf h_step_26873
  obtain ⟨E, _, _, _, hFE, h_step_25909⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', h_step_46984, aux_sym_8976⟩ := hZ' E hFE (fun a ha => h_step_25909 a (by simp [ha])) T
  let _ : Algebra F E := (AuxNs2114.aux_sym_240 hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', h_step_32952⟩ := ex F K C j hj n P aux_sym_8683 E C' p (AuxNs2114.aux_eq_lem_2410 hFE) hp
  rw [show {y | P.AuxNs243 E y} = Set.range j' from Set.ext h_step_32952] at h_step_46984
  have hle := (aux_sym_4070 E K C' j' hj' X w _ ((h_step_32952 _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' h_step_46984
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => h_step_25909 a (by simp [ha])] at aux_sym_8976
  rw [mul E] at aux_sym_8976 hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs2630

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.aux_sym_3661

theorem aux_sym_4675 : auxDef_943 := AuxNs1402.AuxNs2630.aux_lem_1918

end aux_sym_5167.aux_sym_7037
