import Proofs.General.AuxDefs29

open Set Filter Topology Metric Equiv aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.AuxNs5779

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449

variable {k d n : ℕ}

private theorem aux_le_lem_9691 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs aux_sym_9897 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, aux_sym_9897⟩

private theorem eq_of_finset_lem_318 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    aux_sym_160 (insert i P) = aux_sym_160 P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [aux_sym_160, aux_sym_133]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private theorem aux_eq_lem_4930 (aux_sym_7360 : cardDef_3) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.aux_sym_348 (D + 2)} (hg : ∀ v, auxDef_106 ε' v g' = auxDef_106 ε v g)
    (hh : ∀ v, auxDef_106 ε' v h' = auxDef_106 ε v h) (v : V) : auxDef_106 ε' v (g'⁻¹ * h') = auxDef_106 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, auxDef_106 e w (g * h) = auxDef_106 e (auxDef_106 e w g) h :=
    fun e w g h => (((aux_sym_7360 D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, auxDef_106 e w 1 = w := fun e w => (aux_sym_7360 D V e w).2.1
  have inj : ∀ x y, auxDef_106 ε x g = auxDef_106 ε y g → x = y := by
    intro x y hxy
    have hx : auxDef_106 ε (auxDef_106 ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : auxDef_106 ε (auxDef_106 ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : auxDef_106 ε' v g'⁻¹ = auxDef_106 ε v g⁻¹ := by
    apply inj
    have e1 : auxDef_106 ε (auxDef_106 ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : auxDef_106 ε (auxDef_106 ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem eventually_nhds_lt_lem_2 (cross : auxDef_5234) (edges : continuousDef_26) (Q : AuxNs4706 k d n)
    (u : AuxNs3805 k (d + 2) n) {a b h : ℝ} (hadm : aux_sym_7570 u.1.1 a b h)
    (aux_sym_7917 : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, auxDef_106 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (aux_sym_160 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      auxDef_106 (Q.ε' u) v (aux_sym_160 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have aux_sym_3246 : Continuous Q.all := (edges k d n Q).1
  have h_step_5968 := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := aux_sym_7917 j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have aux_sym_7472 : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj aux_sym_7472) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_step_49727 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : AuxNs3805 k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.aux_sym_3679 (Q.all u) p).comp (aux_sym_3246.tendsto u)
  have aux_sym_10280 : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (h_step_49727.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : AuxNs3805 k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have aux_sym_2639 := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [aux_sym_10280, E2, aux_sym_2639] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have h_step_25638 := (h1 _).2 hp
      rw [← hj] at h_step_25638
      exact hdisj _ h_step_25638 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have aux_sym_8976 : Q.R'.K (Q.all u) (Q.all w) (aux_sym_160 P) =
      aux_sym_160 (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_step_20954 := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_step_20954 with aux_sym_8919 | ⟨aux_sym_8919, aux_sym_6739⟩
    · exact aux_sym_8919
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at aux_sym_8919 aux_sym_6739
      exact ⟨aux_sym_8919 ▸ hp.1, lt_trans aux_sym_6739 hp.2⟩
  calc auxDef_106 (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (aux_sym_160 P))
      = auxDef_106 (Q.ε' w) v (aux_sym_160 {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [aux_sym_8976, hat]
    _ = Q.S.M w.1.1 a b h v := (h_step_5968 w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = auxDef_106 (Q.ε' u) v (aux_sym_160 P) := h_step_5968 u a b h v hadm

private theorem eventually_nhds_eq_lem_4 (aux_sym_7360 : cardDef_3) (aux_sym_3472 : aux_decl_857) (cross : auxDef_5234) (edges : continuousDef_26)
    (Q : AuxNs4706 k d n) (u : AuxNs3805 k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, auxDef_106 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = auxDef_106 (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with h_step_28647
  have aux_sym_5944 : Z.Finite := (((aux_sym_3472 k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have h_step_38787 : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, aux_sym_3898⟩ := aux_le_lem_9691 (aux_sym_5944.image Complex.re) c
  obtain ⟨η, hη, h_step_24109⟩ := aux_le_lem_9691 (aux_sym_5944.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra aux_sym_8036
    have h1 := aux_sym_3898 T.re ⟨T, hT, rfl⟩ aux_sym_8036
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have aux_sym_10077 : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra aux_sym_8036
    have := h_step_24109 T.im ⟨T, hT, rfl⟩ aux_sym_8036
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → aux_sym_7570 u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh aux_sym_8036
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact aux_sym_8036 (aux_sym_10077 ⟨x, h⟩ (Or.inl hT) hh)
  have aux_sym_7917 : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh aux_sym_8036 p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => aux_sym_8036 ?_⟩
    · have := hcol _ (h_step_38787 p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (h_step_38787 p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact aux_sym_10077 _ (h_step_38787 p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have aux_sym_8919 : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (h_step_38787 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨aux_sym_8919 j hj.1, by simp only; linarith [hj.2]⟩)
  have h_step_35346 : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (aux_sym_8919 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra aux_sym_1561
        exact hji (aux_sym_10077 _ (h_step_38787 j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (aux_sym_160 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      aux_sym_160 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [h_step_35346, eq_of_finset_lem_318 hlt, inv_mul_cancel_left]
  have aux_sym_2105 := eventually_nhds_lt_lem_2 cross edges Q u (hadm _ h0 (by linarith)) (aux_sym_7917 _ h0 (by linarith))
  have A1 := eventually_nhds_lt_lem_2 cross edges Q u (hadm _ h1 (by linarith)) (aux_sym_7917 _ h1 (by linarith))
  filter_upwards [aux_sym_2105, A1] with w aux_sym_6713 g1 v
  rw [hgen, map_mul, map_inv]
  convert aux_eq_lem_4930 aux_sym_7360 aux_sym_6713 g1 v using 4

private theorem aux_ne_lem_73 (aux_sym_7360 : cardDef_3) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.aux_sym_348 (D + 2)) := by
  intro h
  have L := aux_sym_7360 D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [AuxNs102.aux_sym_159] at h1

private theorem aux_ne_lem_249 (aux_sym_7360 : cardDef_3) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.aux_sym_348 (D + 2)) (hq : ε q = s(w, w))
    (hc : auxDef_106 ε v c⁻¹ = w) : aux_sym_310 ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have h_step_28990 : ∀ x g h, auxDef_106 ε x (g * h) = auxDef_106 ε (auxDef_106 ε x g) h ∧ aux_sym_310 ε x (g * h) = aux_sym_310 ε x g * aux_sym_310 ε (auxDef_106 ε x g) h :=
    fun x g h => ((aux_sym_7360 D V ε x).2.2.2.2 g).1 h
  have hw := (aux_sym_7360 D V ε w).2.2.2.1 q
  have h_step_49406 : auxDef_106 ε w (gen q) = w := by rw [hw.1, hq]; simp [AuxNs102.aux_sym_159]
  have hlq : aux_sym_310 ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have aux_sym_3753 : aux_sym_310 ε v c⁻¹ * aux_sym_310 ε w c = 1 := by
    have := (h_step_28990 v c⁻¹ c).2
    rw [inv_mul_cancel, (aux_sym_7360 D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : aux_sym_310 ε w c = (aux_sym_310 ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right aux_sym_3753
  intro h
  rw [(h_step_28990 v _ c).2, (h_step_28990 v c⁻¹ (gen q)).2, (h_step_28990 v c⁻¹ (gen q)).1, hc, h_step_49406, hlq, hinv] at h
  apply aux_ne_lem_73 aux_sym_7360 q
  have h' := congrArg (fun t => (aux_sym_310 ε v c⁻¹)⁻¹ * t * aux_sym_310 ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem eventually_nhds_eq_lem_2 (edges : continuousDef_26) (Q : AuxNs4706 k d n) (u : AuxNs3805 k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have aux_sym_3246 : Continuous Q.all := (edges k d n Q).1
  have aux_sym_2202 : Continuous fun u' : AuxNs3805 k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have h_step_50504 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.aux_sym_3679 (Q.all u) q).comp (aux_sym_3246.tendsto u)
    have t2 := aux_sym_2202.tendsto u
    have aux_sym_8036 : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from aux_sym_8036))
  have aux_sym_398 : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (h_step_50504 q hq).mono fun _ h _ => h
  filter_upwards [aux_sym_398] with u' hu'
  by_contra aux_sym_8036
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply aux_sym_8036
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem eventually_nhds_lt_lem (vertex : eventuallyNhdsDef_3) (edges : continuousDef_26) (Q : AuxNs4706 k d n)
    (u : AuxNs3805 k (d + 2) n) (i : Fin n) (v : Fin k) (aux_sym_6589 : complexTendstoNhdsDef_2 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', complexTendstoNhdsDef_2 Q.S u'.1.1 (u'.1.2 i) v' →
      auxDef_106 (Q.ε' u') v' (aux_sym_160 {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have aux_sym_3246 : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v aux_sym_6589
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨h_step_35645, h_step_42392⟩, h_step_44532⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have h_step_44532 : T.re < b := h_step_44532
  have hf : Continuous fun u' : AuxNs3805 k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have aux_sym_6202 := (hf.tendsto u).eventually h_step_35645
  have ht : ∀ q, Tendsto (fun u' : AuxNs3805 k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.aux_sym_3679 (Q.all u) q).comp (aux_sym_3246.tendsto u)
  have aux_sym_8919 : ∀ q, Tendsto (fun u' : AuxNs3805 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have aux_sym_6739 : ∀ q, Tendsto (fun u' : AuxNs3805 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have aux_sym_10280 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((aux_sym_8919 q).eventually_lt (aux_sym_8919 q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((aux_sym_6739 q).eventually_lt (aux_sym_6739 q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have aux_sym_2639 : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((aux_sym_8919 q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((aux_sym_8919 q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [eventually_nhds_eq_lem_2 edges Q u i, aux_sym_10280, E2, aux_sym_2639, aux_sym_6202] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have h_step_10661 : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, h_step_19577⟩, h_step_6563⟩ := ((hB.and h_step_10661).and self_mem_nhdsWithin).exists
  have h_step_6563 : T'.re < b' := h_step_6563
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have h_step_7100 : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have h_step_29537 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [h_step_29537 (π p), h_step_7100 q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have aux_sym_6438 := h2 p q0
  have aux_sym_6135 := h3 q0
  rw [hyp', hyp] at a1 a2 a3 aux_sym_6438
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have h_step_51502 := aux_sym_6135.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨h_step_19577 _ h, h_step_51502⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := aux_sym_6438 hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := aux_sym_6135.2 (h_step_42392 q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem eventually_nhds_ne_lem_2 (aux_sym_7360 : cardDef_3) (vertex : eventuallyNhdsDef_3) (edges : continuousDef_26)
    (Q : AuxNs4706 k d n) (u : AuxNs3805 k (d + 2) n) (i : Fin n) (v : Fin k) (aux_sym_6589 : complexTendstoNhdsDef_2 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, aux_sym_310 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [eventually_nhds_eq_lem_2 edges Q u i, eventually_nhds_lt_lem vertex edges Q u i v aux_sym_6589]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine aux_ne_lem_249 aux_sym_7360 _ (w := v') (by rw [hπ]; exact he) ?_
  have L := aux_sym_7360 (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem eventually_nhds_lem_6 (aux_sym_3265 : AuxNs6255) (aux_sym_8724 : AuxNs3501.AuxStruct191) (vertex : eventuallyNhdsDef_3)
    (edges : continuousDef_26) (Q : AuxNs4706 k d n) (u : AuxNs3805 k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have aux_sym_7360 := aux_sym_3265.aux_sym_3050.aux_sym_7360
  have h_step_29316 : ∀ᶠ u' in 𝓝 u, ∀ i v, auxDef_106 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      auxDef_106 (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => eventually_nhds_eq_lem_4 aux_sym_7360 aux_sym_3265.aux_sym_10737 aux_sym_3265.aux_sym_7662 edges Q u i
  have h_step_7790 : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      aux_sym_310 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, aux_sym_10642, he⟩ := (Q.point u i).2
      filter_upwards [eventually_nhds_ne_lem_2 aux_sym_7360 vertex edges Q u i v0 aux_sym_10642] with u' hu' _ v aux_sym_6589
      rw [he, Sym2.mem_iff, or_self] at aux_sym_6589
      rw [aux_sym_6589]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [h_step_29316, h_step_7790] with u' h1 h2
  refine aux_sym_8724.aux_sym_5821 (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((aux_sym_7360 (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem of_eventually_nhds_lem_4 (carry : auxDef_1842) (Q : AuxNs4706 k d n)
    (aux_sym_3679 : ∀ u, ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → AuxNs3805 k (d + 2) n) (φ : MulAut (Order.aux_sym_348 (d + n + 2))) (hx : Continuous x)
    (hφ : aux_sym_8435 Q.R'.K (Q.all ∘ x) φ) : aux_sym_9908 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, aux_sym_706, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have aux_sym_827 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      aux_sym_9908 (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (aux_sym_3679 (x θ)))
  set A := {θ : ℝ | aux_sym_9908 (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [aux_sym_827 θ] with θ' ⟨h1, h2⟩
    show aux_sym_9908 _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [aux_sym_827 θ] with θ' ⟨h1, h2⟩ h_step_23956
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ h_step_23956).2.1 _ _ h3
    show aux_sym_9908 _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show aux_sym_9908 _ _ _
    rw [aux_sym_706]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem aux_lem_29755 : auxDef_4487 := by
  intro aux_sym_3265 aux_sym_8724 vertex edges k d n Q
  have aux_sym_3679 := fun u => eventually_nhds_lem_6 aux_sym_3265 aux_sym_8724 vertex edges Q u
  exact ⟨aux_sym_3679, of_eventually_nhds_lem_4 aux_sym_3265.aux_sym_3050.carry Q aux_sym_3679⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
