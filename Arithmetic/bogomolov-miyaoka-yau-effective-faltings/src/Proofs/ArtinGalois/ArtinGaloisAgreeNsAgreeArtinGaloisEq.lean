import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisAgreeNs

open Module IntermediateField Arithmetic2.CoreArithmeticNs3662
open scoped NNReal Classical

section IsMatrixLinearEqPred1042

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem artin_galois_eq_zero_lem_714 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def artinGaloisDef_1216 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ArtinGaloisDefsNs6 L t) : ArtinGaloisDefsNs6 L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [artin_galois_eq_zero_lem_714 σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := artin_galois_eq_zero_lem_714 σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, artin_galois_eq_zero_lem_714 σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem artin_galois_le_lem_1686 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : ArtinGaloisDefsNs6 L t) (h : b.ConvexMeasureNs1152 σ b') : artinGaloisDef_1216 σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem artin_galois_le_lem_416 (N : CoreArithmeticNs172 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ArtinGaloisDefsNs6 L t) : 0 ≤ IsMatrixLinearMemPred78 N σ b := by
  unfold IsMatrixLinearMemPred78 ArtinGaloisDefsNs6.tensor_liouville_prop_lem_2
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem artin_galois_mem_lem_1068 (hB : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) (x : Ω)
    (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ x = x) : x ∈ N.1 := by
  have := hB.char
  have := hB.closed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have : Algebra.IsAlgebraic N.1 Ω := ⟨fun x => (hB.alg.isAlgebraic x).tower_top N.1⟩
  have : Normal N.1 Ω := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hx := (InfiniteGalois.mem_bot_iff_fixed x).mpr h
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end IsMatrixLinearEqPred1042


section ConvexMeasureNs1988

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : AbelianHeightsStateNs L F t)

theorem matrix_zmod_iff_lem (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416]

theorem sum_eq_lem_570 {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [matrix_zmod_iff_lem]

theorem submodule_mem_lem_260 {r : ℕ} (N : CoreArithmeticNs172 L t) (e : Fin r → F) {q : F} (hq : q ∈ linear_recurrence_le_lem N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem artin_galois_eq_lem_6902 {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ linear_recurrence_le_lem C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [sum_eq_lem_570]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem submodule_iff_of_lin_indep_lem (hB : CoreArithmeticValuesNs L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ linear_recurrence_le_lem C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨submodule_mem_lem_260 C.N e hq, artin_galois_eq_lem_6902 C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => artin_galois_mem_lem_1068 hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [sum_eq_lem_570] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem artin_galois_mem_lem_16 [MatrixLinearNs232 Ω F] (hL : LinearRecurrenceNs64) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.val_fld_2362] at *
  intro P
  have h := P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem artin_galois_eq_lem_3872 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem submodule_mem_lem_166 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp core_arithmetic_eq_lem_15176
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [artin_galois_eq_lem_3872 σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submodule_mem_lem_402 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [artin_galois_eq_lem_3872 σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def IsArtinGaloisLePred180 (n : ℤ) (b : ArtinGaloisDefsNs6 L t) (q : F') : ℝ≥0 := C.hat n (artinGaloisDef_1216 σ b) (j.symm q)

theorem artin_galois_eq_lem_1510 [MatrixLinearNs232 Ω F] (matrixLinearDef_1052 : IsLinIndepSubmoduleExistsPred6) (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : ArtinGaloisDefsNs6 L t) (h : b.ConvexMeasureNs1152 γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, log_height_finrank_le_lem_62⟩ := (matrixLinearDef_1052 L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [log_height_finrank_le_lem_62 γ b b' h a, sum_eq_lem_570]
  simp only [hinv]

theorem core_arithmetic_eq_lem_8462 [MatrixLinearNs232 Ω F] (hA : DegStruct10) (matrixLinearDef_1052 : IsLinIndepSubmoduleExistsPred6) (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F)
    (h_exists_hyp_124 : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    PolynomialRingsNs2126 C.N σ j.toAddEquiv (C.hat n) (IsArtinGaloisLePred180 C σ j n) e where
  core_arithmetic_exists_lem_1016 := h_exists_hyp_124
  mvpoly_poly_eq_lem_416 c v := artin_galois_eq_lem_3872 σ j hj c v
  conj b b' h v := by
    show C.hat n (artinGaloisDef_1216 σ b) (j.symm (j v)) = _
    rw [artin_galois_le_lem_1686 σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  val_fld_1726 := (hA.degree L Ω t hB F F F).sub _ _ _ (matrixLinearDef_1052 L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  nat_deg_ne_zero_of_coeff_lem γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [artin_galois_eq_lem_1510 C matrixLinearDef_1052 hB hg hn hq γ b b' h, sum_eq_lem_570]
    simp only [hinv]
  value b v core_arithmetic_eq_lem_15176 := ((matrixLinearDef_1052 L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (submodule_mem_lem_260 C.N e core_arithmetic_eq_lem_15176))).2
    (artin_galois_eq_lem_6902 C e hinv core_arithmetic_eq_lem_15176)

end ConvexMeasureNs1988

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : AbelianHeightsStateNs L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem artin_galois_le_lem_1786 (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (core_arithmetic_eq_lem_15176 : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast core_arithmetic_eq_lem_15176
  have hu0 := u.2
  have abs_sum_le_lem_246 := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem exp_le_lem_42 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : ArtinGaloisDefsNs6 L t) {p : F × F'}
    (hp : p ∈ core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat m) (IsArtinGaloisLePred180 C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ IsArtinGaloisLePred180 C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ linear_recurrence_le_lem C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-IsMatrixLinearMemPred78 C.N σ b) ∧
          (IsArtinGaloisLePred180 C σ j m b p.2 : ℝ) ≤ Real.exp (-IsMatrixLinearMemPred78 C.N σ b))) := by
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-IsMatrixLinearMemPred78 C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (artin_galois_le_lem_416 C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨mvpoly_poly_submodule_exists_lem_6 (submodule_mem_lem_260 C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact mvpoly_poly_submodule_exists_lem_6 (submodule_mem_lem_260 C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-IsMatrixLinearMemPred78 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (IsArtinGaloisLePred180 C σ j m b p.2 : ℝ) ≤ Real.exp (-IsMatrixLinearMemPred78 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨mvpoly_poly_submodule_exists_lem_6 h1, mvpoly_poly_submodule_exists_lem_6 (submodule_mem_lem_402 σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem artin_galois_prop_of_lin_indep_submodule_lem [MatrixLinearNs232 Ω F] (hL : LinearRecurrenceNs64) (matrixLinearDef_1052 : IsLinIndepSubmoduleExistsPred6) (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (h_lin_indep_hyp_112 : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (h_step_hyp_9116 : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : ArtinGaloisDefsNs6 L t) {p p' : F × F'}
    (hp : p ∈ core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat m) (IsArtinGaloisLePred180 C σ j m) e b)
    (hp' : p' ∈ core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat m') (IsArtinGaloisLePred180 C σ j m') e' b) :
    p * p' ∈ core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat (m + m')) (IsArtinGaloisLePred180 C σ j (m + m')) e'' b := by
  obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := exp_le_lem_42 C σ j hj e hR b hp
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := exp_le_lem_42 C σ j hj e' hR' b hp'
  have hmul := (matrixLinearDef_1052 L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 core_arithmetic_le_lem_1694).2
  have hy := (hmul (artinGaloisDef_1216 σ b) (j.symm p.2) core_arithmetic_le_lem_5742 (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : IsArtinGaloisLePred180 C σ j (m + m') b (p * p').2 ≤ IsArtinGaloisLePred180 C σ j m b p.2 * IsArtinGaloisLePred180 C σ j m' b p'.2 := by
    show C.hat (m + m') (artinGaloisDef_1216 σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := artin_galois_mem_lem_16 hL C.X x1 core_arithmetic_le_lem_1694
  have h_le_hyp_668 : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact artin_galois_mem_lem_16 hL C.X core_arithmetic_le_lem_5742 y2
  rcases core_arithmetic_le_lem_2382 with ⟨core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870⟩ | ⟨core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870⟩
  · rcases h_eventually_hyp_96 with ⟨h_eq_hyp_5448, h_step_hyp_39538⟩ | ⟨h_eq_hyp_5448, h_step_hyp_39538⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (submodule_iff_of_lin_indep_lem C hB e'' h_lin_indep_hyp_112 h_step_hyp_9116 _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, artin_galois_eq_lem_6902 C e hinv core_arithmetic_le_lem_2118, artin_galois_eq_lem_6902 C e' hinv' h_eq_hyp_5448]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, core_arithmetic_le_lem_1870, h_step_hyp_39538]
      · exact hx'.trans (mul_le_one' core_arithmetic_le_lem_5916 h_val_hyp_172)
      · exact hy'.trans (mul_le_one' core_arithmetic_le_lem_306 IsWittSubspaceLtPred50)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := submodule_mem_lem_166 σ j hj e'' (hs'' ▸ h_le_hyp_668)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨artin_galois_le_lem_1786 _ _ _ _ hx' core_arithmetic_le_lem_5916 h_val_hyp_172 (Or.inr h_eq_hyp_5448), artin_galois_le_lem_1786 _ _ _ _ hy' core_arithmetic_le_lem_306 IsWittSubspaceLtPred50 (Or.inr h_step_hyp_39538)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := submodule_mem_lem_166 σ j hj e'' (hs'' ▸ h_le_hyp_668)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨artin_galois_le_lem_1786 _ _ _ _ hx' core_arithmetic_le_lem_5916 h_val_hyp_172 (Or.inl core_arithmetic_le_lem_2118), artin_galois_le_lem_1786 _ _ _ _ hy' core_arithmetic_le_lem_306 IsWittSubspaceLtPred50 (Or.inl core_arithmetic_le_lem_1870)⟩

theorem artin_galois_subset_of_lin_indep_submodule_lem (hB : CoreArithmeticValuesNs L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (h_step_hyp_48188 : ∀ γ i, C.ρ γ (f i) = f i) (b : ArtinGaloisDefsNs6 L t) :
    core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat m) (IsArtinGaloisLePred180 C σ j m) e b ⊆
      core_arithmetic_eq_of_disjoint_lem C.N σ j.toAddEquiv (C.hat m) (IsArtinGaloisLePred180 C σ j m) f b := by
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(submodule_iff_of_lin_indep_lem C hB f hli h_step_hyp_48188 _).mpr ⟨mvpoly_poly_submodule_exists_lem_6 (submodule_mem_lem_260 C.N e h1), artin_galois_eq_lem_6902 C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨mvpoly_poly_submodule_exists_lem_6 h1, ?_, h3⟩
    have h := submodule_mem_lem_166 σ j hj f (mvpoly_poly_submodule_exists_lem_6 (submodule_mem_lem_402 σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem core_arithmetic_iff_lem_1056 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨submodule_mem_lem_402 σ j hj f, fun h => ?_⟩
  have h' := submodule_mem_lem_166 σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisAgreeNs
