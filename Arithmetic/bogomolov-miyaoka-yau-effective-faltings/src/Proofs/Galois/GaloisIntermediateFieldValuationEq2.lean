import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair.GaloisIntermediateFieldNs18

open Module IntermediateField aux_sym_5167.AuxNs6291
open scoped NNReal Classical

section valuationAlgHomNnrealDef_13

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem eq_of_alg_hom_lem_217 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (x : Ω) (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes (⟨x, hx⟩ : L⟮t⟯)

def intermediateFieldRingHomAlgHomDef_8 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : aux_sym_3292 L t) : aux_sym_3292 L t :=
  ⟨b.1.comap (σ : Ω →+* Ω), fun a ha => by
      have h := b.2.1 a ha
      simpa [eq_of_alg_hom_lem_217 σ _ (IntermediateField.algebraMap_mem _ a)] using h, by
      have ht : σ t = t := eq_of_alg_hom_lem_217 σ t (mem_adjoin_simple_self L t)
      have h := b.2.2
      simpa [ht, eq_of_alg_hom_lem_217 σ _ (IntermediateField.algebraMap_mem _ _)] using h⟩

theorem eq_of_alg_hom_lem_147 (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b b' : aux_sym_3292 L t) (h : b.AuxNs3684 σ b') : intermediateFieldRingHomAlgHomDef_8 σ b = b' :=
  Subtype.ext (Valuation.ext fun a => (h a).symm)

theorem le_of_alg_hom_lem_16 (N : AuxNs345 L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : aux_sym_3292 L t) : 0 ≤ auxDef_11864 N σ b := by
  unfold auxDef_11864 aux_sym_3292.aux_sym_303
  split_ifs
  · exact Real.sInf_nonneg fun x hx => hx.1.le
  · exact le_rfl

theorem mem_of_alg_hom_lem_44 (hB : AuxNs311 L t) (N : AuxNs345 L t) (x : Ω)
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

end valuationAlgHomNnrealDef_13


section AuxStruct302

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : AuxNs409 L F t)

theorem aux_eq_lem_2107 (γ : Ω ≃ₐ[C.N.1] Ω) (c : Ω) (v : F) : C.ρ γ (c • v) = γ c • C.ρ γ v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.aux_sym_1933]

theorem sum_eq_lem_186 {r : ℕ} (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω) (e : Fin r → F) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • C.ρ γ (e i) := by
  rw [map_sum]
  simp only [aux_eq_lem_2107]

theorem submodule_mem_lem_33 {r : ℕ} (N : AuxNs345 L t) (e : Fin r → F) {q : F} (hq : q ∈ aux_sym_138 N e) :
    q ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨g, -, rfl⟩ := hq
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem eq_of_alg_hom_lem_197 {r : ℕ} (e : Fin r → F) (he : ∀ γ i, C.ρ γ (e i) = e i) {q : F} (hq : q ∈ aux_sym_138 C.N e)
    (γ : Ω ≃ₐ[C.N.1] Ω) : C.ρ γ q = q := by
  obtain ⟨g, hg, rfl⟩ := hq
  rw [sum_eq_lem_186]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgi : γ (g i) = g i := γ.commutes ⟨g i, hg i⟩
  rw [he, hgi]

theorem aux_iff_lem_91 (hB : AuxNs311 L t) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e)
    (he : ∀ γ i, C.ρ γ (e i) = e i) (q : F) :
    q ∈ aux_sym_138 C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q := by
  refine ⟨fun hq => ⟨submodule_mem_lem_33 C.N e hq, eq_of_alg_hom_lem_197 C e he hq⟩, fun ⟨hq, hfix⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  refine ⟨a, fun i => mem_of_alg_hom_lem_44 hB C.N (a i) fun γ => ?_, rfl⟩
  have h := hfix γ
  rw [sum_eq_lem_186] at h
  simp only [he] at h
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => γ (a i) - a i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (h0 i)

theorem aux_lem_500 [AuxNs699 Ω F] (hL : AuxNs2638) (X : Frame Ω F) {m m' : ℤ} {x y : F} (hx : x ∈ X.R m 0)
    (hy : y ∈ X.R m' 0) : x * y ∈ X.R (m + m') 0 := by
  unfold Frame.R at *
  rw [hL.aux_sym_3971] at *
  intro P
  have h := P.aux_sym_1014 hL.aux_sym_7194 (hx P) (hy P)
  convert h using 1
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, add_mul]
  ring

variable {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem eq_of_alg_hom_lem_108 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) (c : Ω) (v : F) :
    j (c • v) = σ c • j v := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj]

theorem submodule_mem_of_alg_hom_lem_3 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {v : F} (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range e)) : j v ∈ Submodule.span Ω (Set.range (j ∘ e)) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp aux_sym_6589
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [eq_of_alg_hom_lem_108 σ j hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem submodule_mem_of_alg_hom_lem_5 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {r : ℕ} (e : Fin r → F)
    {w : F'} (hw : w ∈ Submodule.span Ω (Set.range (j ∘ e))) : j.symm w ∈ Submodule.span Ω (Set.range e) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : a i • (j ∘ e) i = j (σ.symm (a i) • e i) := by
    rw [eq_of_alg_hom_lem_108 σ j hj, AlgEquiv.apply_symm_apply, Function.comp_apply]
  rw [h, RingEquiv.symm_apply_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def nnrealDef_216 (n : ℤ) (b : aux_sym_3292 L t) (q : F') : ℝ≥0 := C.hat n (intermediateFieldRingHomAlgHomDef_8 σ b) (j.symm q)

theorem eq_of_alg_hom_lem_38 [AuxNs699 Ω F] (aux_sym_7152 : submoduleLinIndepDef_2) (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) {n : ℤ} (hn : 2 ≤ n) {q : F}
    (hq : q ∈ C.X.R n 0) (γ : Ω ≃ₐ[C.N.1] Ω) (b b' : aux_sym_3292 L t) (h : b.AuxNs3684 γ b') :
    C.hat n b' q = C.hat n b (C.ρ γ q) := by
  obtain ⟨r, e, hs, hli, hinv, -, aux_sym_8683⟩ := (aux_sym_7152 L Ω F t hB hg C n hn).2.2.1
  rw [← hs] at hq
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hq
  rw [aux_sym_8683 γ b b' h a, sum_eq_lem_186]
  simp only [hinv]

theorem aux_sym_3749 [AuxNs699 Ω F] (hA : ValuationNormNnrealStruct) (aux_sym_7152 : submoduleLinIndepDef_2) (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F)
    (h_step_13865 : ∃ c ∈ C.N.1, σ c ≠ c) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {n : ℤ}
    (hn : 2 ≤ n) {r : ℕ} (e : Fin r → F) (hli : LinearIndependent Ω e) (hR : ∀ i, e i ∈ C.X.R n 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) :
    AuxNs6310 C.N σ j.toAddEquiv (C.hat n) (nnrealDef_216 C σ j n) e where
  aux_sym_8187 := h_step_13865
  aux_sym_1933 c v := eq_of_alg_hom_lem_108 σ j hj c v
  conj b b' h v := by
    show C.hat n (intermediateFieldRingHomAlgHomDef_8 σ b) (j.symm (j v)) = _
    rw [eq_of_alg_hom_lem_147 σ b b' h, RingEquiv.symm_apply_apply]
  ind := hli
  fld_761 := (hA.degree L Ω t hB F F F).sub _ _ _ (aux_sym_7152 L Ω F t hB hg C n hn).2.1
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR))
  aux_sym_1762 γ b b' h a := by
    have hq : ∑ i, a i • e i ∈ C.X.R n 0 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hR i)
    rw [eq_of_alg_hom_lem_38 C aux_sym_7152 hB hg hn hq γ b b' h, sum_eq_lem_186]
    simp only [hinv]
  value b v aux_sym_6589 := ((aux_sym_7152 L Ω F t hB hg C n hn).2.2.2.1 b v
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hR) (submodule_mem_lem_33 C.N e aux_sym_6589))).2
    (eq_of_alg_hom_lem_197 C e hinv aux_sym_6589)

end AuxStruct302

section Agree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}
  (C : AuxNs409 L F t) {F' : Type} [Field F'] [Algebra Ω F'] (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F')

theorem le_of_nnreal_lem_87 (w u v : ℝ≥0) (ε : ℝ) (h : w ≤ u * v) (hu : u ≤ 1) (aux_sym_6589 : v ≤ 1)
    (hε : (u : ℝ) ≤ ε ∨ (v : ℝ) ≤ ε) : (w : ℝ) ≤ ε := by
  have hw : (w : ℝ) ≤ u * v := by exact_mod_cast h
  have hu' : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast aux_sym_6589
  have hu0 := u.2
  have aux_sym_10642 := v.2
  rcases hε with h1 | h1
  · nlinarith
  · nlinarith

theorem exp_le_of_alg_hom_lem (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {r : ℕ}
    (e : Fin r → F) (hR : ∀ i, e i ∈ C.X.R m 0) (b : aux_sym_3292 L t) {p : F × F'}
    (hp : p ∈ aux_decl_353 C.N σ j.toAddEquiv (C.hat m) (nnrealDef_216 C σ j m) e b) :
    p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 ∧ C.hat m b p.1 ≤ 1 ∧ nnrealDef_216 C σ j m b p.2 ≤ 1 ∧
      ((p.1 ∈ aux_sym_138 C.N e ∧ p.2 = j p.1) ∨
        ((C.hat m b p.1 : ℝ) ≤ Real.exp (-auxDef_11864 C.N σ b) ∧
          (nnrealDef_216 C σ j m b p.2 : ℝ) ≤ Real.exp (-auxDef_11864 C.N σ b))) := by
  have aux_sym_2720 : Submodule.span Ω (Set.range e) ≤ C.X.R m 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hε : Real.exp (-auxDef_11864 C.N σ b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_alg_hom_lem_16 C.N σ b))
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have h2' : p.2 = j p.1 := h2
    refine ⟨aux_sym_2720 (submodule_mem_lem_33 C.N e h1), ?_, h3, h4, Or.inl ⟨h1, h2'⟩⟩
    rw [h2', RingEquiv.symm_apply_apply]
    exact aux_sym_2720 (submodule_mem_lem_33 C.N e h1)
  · have ha : (C.hat m b p.1 : ℝ) ≤ Real.exp (-auxDef_11864 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_left) h3
    have hb : (nnrealDef_216 C σ j m b p.2 : ℝ) ≤ Real.exp (-auxDef_11864 C.N σ b) :=
      le_trans (by exact_mod_cast le_sup_right) h3
    refine ⟨aux_sym_2720 h1, aux_sym_2720 (submodule_mem_of_alg_hom_lem_5 σ j hj e h2), ?_, ?_, Or.inr ⟨ha, hb⟩⟩
    · exact_mod_cast ha.trans hε
    · exact_mod_cast hb.trans hε

theorem mem_of_submodule_lin_indep_lem [AuxNs699 Ω F] (hL : AuxNs2638) (aux_sym_7152 : submoduleLinIndepDef_2) (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m m' : ℤ} (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {r r' r'' : ℕ} (e : Fin r → F) (e' : Fin r' → F) (e'' : Fin r'' → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hR' : ∀ i, e' i ∈ C.X.R m' 0) (hinv : ∀ γ i, C.ρ γ (e i) = e i)
    (hinv' : ∀ γ i, C.ρ γ (e' i) = e' i) (h_step_41283 : LinearIndependent Ω e'')
    (hs'' : Submodule.span Ω (Set.range e'') = C.X.R (m + m') 0) (h_step_8011 : ∀ γ i, C.ρ γ (e'' i) = e'' i)
    (b : aux_sym_3292 L t) {p p' : F × F'}
    (hp : p ∈ aux_decl_353 C.N σ j.toAddEquiv (C.hat m) (nnrealDef_216 C σ j m) e b)
    (hp' : p' ∈ aux_decl_353 C.N σ j.toAddEquiv (C.hat m') (nnrealDef_216 C σ j m') e' b) :
    p * p' ∈ aux_decl_353 C.N σ j.toAddEquiv (C.hat (m + m')) (nnrealDef_216 C σ j (m + m')) e'' b := by
  obtain ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := exp_le_of_alg_hom_lem C σ j hj e hR b hp
  obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := exp_le_of_alg_hom_lem C σ j hj e' hR' b hp'
  have hmul := (aux_sym_7152 L Ω F t hB hg C m hm).2.2.2.2 m' hm'
  have hx := (hmul b p.1 x1 p'.1 aux_sym_2778).2
  have hy := (hmul (intermediateFieldRingHomAlgHomDef_8 σ b) (j.symm p.2) aux_sym_9368 (j.symm p'.2) y2).2
  have hx' : C.hat (m + m') b (p * p').1 ≤ C.hat m b p.1 * C.hat m' b p'.1 := hx
  have hy' : nnrealDef_216 C σ j (m + m') b (p * p').2 ≤ nnrealDef_216 C σ j m b p.2 * nnrealDef_216 C σ j m' b p'.2 := by
    show C.hat (m + m') (intermediateFieldRingHomAlgHomDef_8 σ b) (j.symm (p.2 * p'.2)) ≤ _
    rw [map_mul]
    exact hy
  have hR1 : (p * p').1 ∈ C.X.R (m + m') 0 := aux_lem_500 hL C.X x1 aux_sym_2778
  have h_step_2433 : j.symm (p * p').2 ∈ C.X.R (m + m') 0 := by
    show j.symm (p.2 * p'.2) ∈ _
    rw [map_mul]
    exact aux_lem_500 hL C.X aux_sym_9368 y2
  rcases aux_sym_3929 with ⟨aux_sym_3541, aux_sym_3114⟩ | ⟨aux_sym_3541, aux_sym_3114⟩
  · rcases h_step_20990 with ⟨h_step_31393, h_step_34923⟩ | ⟨h_step_31393, h_step_34923⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · refine (aux_iff_lem_91 C hB e'' h_step_41283 h_step_8011 _).mpr ⟨hs'' ▸ hR1, fun γ => ?_⟩
        show C.ρ γ (p.1 * p'.1) = p.1 * p'.1
        rw [map_mul, eq_of_alg_hom_lem_197 C e hinv aux_sym_3541, eq_of_alg_hom_lem_197 C e' hinv' h_step_31393]
      · show p.2 * p'.2 = j (p.1 * p'.1)
        rw [map_mul, aux_sym_3114, h_step_34923]
      · exact hx'.trans (mul_le_one' aux_sym_9616 h_step_28263)
      · exact hy'.trans (mul_le_one' aux_sym_647 aux_sym_9215)
    · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
      · have h := submodule_mem_of_alg_hom_lem_3 σ j hj e'' (hs'' ▸ h_step_2433)
        rwa [RingEquiv.apply_symm_apply] at h
      · rw [NNReal.coe_max, max_le_iff]
        exact ⟨le_of_nnreal_lem_87 _ _ _ _ hx' aux_sym_9616 h_step_28263 (Or.inr h_step_31393), le_of_nnreal_lem_87 _ _ _ _ hy' aux_sym_647 aux_sym_9215 (Or.inr h_step_34923)⟩
  · refine Or.inr ⟨hs'' ▸ hR1, ?_, ?_⟩
    · have h := submodule_mem_of_alg_hom_lem_3 σ j hj e'' (hs'' ▸ h_step_2433)
      rwa [RingEquiv.apply_symm_apply] at h
    · rw [NNReal.coe_max, max_le_iff]
      exact ⟨le_of_nnreal_lem_87 _ _ _ _ hx' aux_sym_9616 h_step_28263 (Or.inl aux_sym_3541), le_of_nnreal_lem_87 _ _ _ _ hy' aux_sym_647 aux_sym_9215 (Or.inl aux_sym_3114)⟩

theorem subset_of_submodule_lin_indep_lem (hB : AuxNs311 L t) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ}
    {r s : ℕ} (e : Fin r → F) (f : Fin s → F) (hR : ∀ i, e i ∈ C.X.R m 0)
    (hinv : ∀ γ i, C.ρ γ (e i) = e i) (hli : LinearIndependent Ω f)
    (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (h_step_42635 : ∀ γ i, C.ρ γ (f i) = f i) (b : aux_sym_3292 L t) :
    aux_decl_353 C.N σ j.toAddEquiv (C.hat m) (nnrealDef_216 C σ j m) e b ⊆
      aux_decl_353 C.N σ j.toAddEquiv (C.hat m) (nnrealDef_216 C σ j m) f b := by
  have aux_sym_2720 : Submodule.span Ω (Set.range e) ≤ Submodule.span Ω (Set.range f) :=
    hs ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  rintro p (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨(aux_iff_lem_91 C hB f hli h_step_42635 _).mpr ⟨aux_sym_2720 (submodule_mem_lem_33 C.N e h1), eq_of_alg_hom_lem_197 C e hinv h1⟩,
      h2, h3, h4⟩
  · refine Or.inr ⟨aux_sym_2720 h1, ?_, h3⟩
    have h := submodule_mem_of_alg_hom_lem_3 σ j hj f (aux_sym_2720 (submodule_mem_of_alg_hom_lem_5 σ j hj e h2))
    rwa [RingEquiv.apply_symm_apply] at h

theorem aux_iff_lem_2084 (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) {m : ℤ} {s : ℕ}
    (f : Fin s → F) (hs : Submodule.span Ω (Set.range f) = C.X.R m 0) (p : F × F') :
    p ∈ both Ω j.toAddEquiv f ↔ p.1 ∈ C.X.R m 0 ∧ j.symm p.2 ∈ C.X.R m 0 := by
  rw [both, Submodule.mem_prod, ← hs]
  refine and_congr_right fun _ => ⟨submodule_mem_of_alg_hom_lem_5 σ j hj f, fun h => ?_⟩
  have h' := submodule_mem_of_alg_hom_lem_3 σ j hj f h
  rwa [RingEquiv.apply_symm_apply] at h'

end Agree

end aux_sym_5167.AuxNs6291.Pair.GaloisIntermediateFieldNs18
