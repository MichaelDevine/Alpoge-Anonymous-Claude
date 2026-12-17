import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

private theorem aux_le_lem_9691 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs aux_sym_9897 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, aux_sym_9897⟩

private theorem eq_of_finset_lem_318 {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    aux_sym_160 (insert i P) = aux_sym_160 P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem aux_eq_lem_4930 (aux_sym_7360 : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.aux_sym_348 (d + 2)} (hg : ∀ v, auxDef_106 ε' v g' = auxDef_106 ε v g)
    (hh : ∀ v, auxDef_106 ε' v h' = auxDef_106 ε v h) (v : V) : auxDef_106 ε' v (g'⁻¹ * h') = auxDef_106 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, auxDef_106 e w (g * h) = auxDef_106 e (auxDef_106 e w g) h :=
    fun e w g h => (((aux_sym_7360 d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, auxDef_106 e w 1 = w := fun e w => (aux_sym_7360 d V e w).2.1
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

private theorem eventually_nhds_lt_lem_2 (cross : auxDef_5234) {k d : ℕ} (Q : AuxStruct41 k (d + 2))
    (u : aux_sym_8606 k (d + 2)) {a b h : ℝ} (hadm : aux_sym_7570 u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, auxDef_106 (Q.ε u') v (Q.R.K u.aux_decl_326 u'.aux_decl_326
      (aux_sym_160 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      auxDef_106 (Q.ε u) v (aux_sym_160 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with aux_sym_903
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have h_step_5324 : ∀ (w : aux_sym_8606 k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.aux_decl_326 j ∈ box := by
    intro w j
    simp [AuxNs141.at]
  have h_step_21078 : ∀ j, ¬(u.1.F (Q.R.y u.aux_decl_326 j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.aux_decl_326 j ∉ box → Q.R.y u.aux_decl_326 j ∈ out := by
    intro j hj
    set T := Q.R.y u.aux_decl_326 j with hT
    have h_step_31216 : T.re ≠ a := by
      intro he
      apply h_step_21078 j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have h_step_44532 : T.re ≠ b := by
      intro he
      apply h_step_21078 j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [aux_sym_903, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have aux_sym_7472 : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h_step_31216),
      lt_of_le_of_ne (not_lt.1 h2) h_step_44532⟩
    have h_step_6216 : T.im ≠ h := by
      intro he
      apply h_step_21078 j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨aux_sym_7472.1.le, aux_sym_7472.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj aux_sym_7472) (Ne.symm h_step_6216))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [aux_sym_903, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_step_49727 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have h_step_32982 : Continuous fun w : aux_sym_8606 k (d + 2) => w.aux_decl_326 :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : aux_sym_8606 k (d + 2) => Q.R.y w.aux_decl_326 (Q.R.π u.aux_decl_326 w.aux_decl_326 p)) (𝓝 u)
      (𝓝 (Q.R.y u.aux_decl_326 p)) := fun p => (Q.R.aux_sym_3679 u.aux_decl_326 p).comp (h_step_32982.tendsto u)
  have aux_sym_10280 : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.aux_decl_326 p ∈ box → Q.R.y w.aux_decl_326 (Q.R.π u.aux_decl_326 w.aux_decl_326 p) ∈ box) ∧
      (Q.R.y u.aux_decl_326 p ∈ out → Q.R.y w.aux_decl_326 (Q.R.π u.aux_decl_326 w.aux_decl_326 p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.aux_decl_326 p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.aux_decl_326 p ∈ out
      · exact ((ht p).eventually_mem (h_step_49727.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.aux_decl_326 q).re < (Q.R.y u.aux_decl_326 p).re →
      (Q.R.y w.aux_decl_326 (Q.R.π u.aux_decl_326 w.aux_decl_326 q)).re < (Q.R.y w.aux_decl_326 (Q.R.π u.aux_decl_326 w.aux_decl_326 p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.aux_decl_326 q).re < (Q.R.y u.aux_decl_326 p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have aux_sym_2639 := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [aux_sym_10280, E2, aux_sym_2639] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.aux_decl_326 w.aux_decl_326).toEmbedding := by
    ext j
    rw [h_step_5324, Finset.mem_map_equiv, hP, h_step_5324]
    have hj : j = Q.R.π u.aux_decl_326 w.aux_decl_326 ((Q.R.π u.aux_decl_326 w.aux_decl_326).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have h_step_25638 := (h1 _).2 (hoff _ hp)
      rw [← hj] at h_step_25638
      exact hdisj _ h_step_25638 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have aux_sym_8976 : Q.R.K u.aux_decl_326 w.aux_decl_326 (aux_sym_160 P) =
      aux_sym_160 (P.map (Q.R.π u.aux_decl_326 w.aux_decl_326).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.aux_decl_326).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_step_20954 := (Q.R.sorted u.aux_decl_326).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_step_20954 with aux_sym_8919 | ⟨aux_sym_8919, aux_sym_6739⟩
    · exact aux_sym_8919
    · exfalso
      apply hq
      rw [hP, h_step_5324] at hp ⊢
      simp only [aux_sym_903, mem_ofPred_eq] at hp ⊢
      simp only at aux_sym_8919 aux_sym_6739
      exact ⟨aux_sym_8919 ▸ hp.1, lt_trans aux_sym_6739 hp.2⟩
  calc auxDef_106 (Q.ε w) v (Q.R.K u.aux_decl_326 w.aux_decl_326 (aux_sym_160 P))
      = auxDef_106 (Q.ε w) v (aux_sym_160 (Q.R.at w box)) := by rw [aux_sym_8976, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = auxDef_106 (Q.ε u) v (aux_sym_160 P) := (Q.edges u).2.2 a b h v hadm

private theorem eventually_nhds_eq_lem_4 (path : AuxStruct327) (aux_sym_3472 : aux_decl_857) (cross : auxDef_5234)
    {k d : ℕ} (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, auxDef_106 (Q.ε u') v (Q.R.K u.aux_decl_326 u'.aux_decl_326 (gen i)) = auxDef_106 (Q.ε u) v (gen i) := by
  have aux_sym_5944 : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((aux_sym_3472 k (d + 2) Q.pos).2.2 u.1).2.1
  have h_step_38787 : ∀ j, ¬(u.1.F (Q.R.y u.aux_decl_326 j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.aux_decl_326) := fun j j' e =>
    (Q.R.sorted u.aux_decl_326).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.aux_decl_326 j ∈ O := by
    intro O j
    simp [AuxNs141.at]
  set c := (Q.R.y u.aux_decl_326 i).re with hc
  set e := (Q.R.y u.aux_decl_326 i).im with he
  obtain ⟨δ, hδ, aux_sym_3898⟩ := aux_le_lem_9691 (aux_sym_5944.image Complex.re) c
  obtain ⟨η, hη, h_step_24109⟩ := aux_le_lem_9691 (aux_sym_5944.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra aux_sym_8036
    have h1 := aux_sym_3898 T.re ⟨T, hT, rfl⟩ aux_sym_8036
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → aux_sym_7570 u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh aux_sym_8036
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := h_step_24109 h ⟨⟨x, h⟩, hT, rfl⟩ aux_sym_8036
      linarith
  have aux_sym_2105 := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have aux_sym_8919 : ∀ j, (Q.R.y u.aux_decl_326 j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.aux_decl_326 j).re = c :=
    fun j hj => hcol _ (h_step_38787 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.aux_decl_326).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨aux_sym_8919 j hj.1, by simp only; linarith [hj.2]⟩)
  have h_step_35346 : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.aux_decl_326 j).im = e
      · exact Or.inl (hinj (Complex.ext (aux_sym_8919 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra aux_sym_1561
        have h1 := h_step_24109 _ ⟨_, h_step_38787 j, rfl⟩ hji
        have h2 : |(Q.R.y u.aux_decl_326 j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (aux_sym_160 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      aux_sym_160 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [h_step_35346, eq_of_finset_lem_318 hlt, inv_mul_cancel_left]
  filter_upwards [eventually_nhds_lt_lem_2 cross Q u aux_sym_2105, eventually_nhds_lt_lem_2 cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact aux_eq_lem_4930 path.aux_sym_7360 h0 h1 v

private theorem eventually_nhds_lem_6 (path : AuxStruct327) (aux_sym_3472 : aux_decl_857) (cross : auxDef_5234)
    {k d : ℕ} (Q : AuxStruct41 k (d + 2)) (u : aux_sym_8606 k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R.K u.aux_decl_326 u'.aux_decl_326) (Q.ε u) (Q.ε u') := by
  have aux_sym_3246 : ∀ᶠ u' in 𝓝 u, ∀ i v, auxDef_106 (Q.ε u') v (Q.R.K u.aux_decl_326 u'.aux_decl_326 (gen i)) =
      auxDef_106 (Q.ε u) v (gen i) := eventually_all.2 fun i => eventually_nhds_eq_lem_4 path aux_sym_3472 cross Q u i
  filter_upwards [aux_sym_3246] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.aux_sym_7360 d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem of_eventually_nhds_lem_4 (carry : auxDef_1842) {k d : ℕ} (Q : AuxStruct41 k (d + 2))
    (aux_sym_3679 : ∀ u, ∀ᶠ u' in 𝓝 u, aux_sym_9908 (Q.R.K u.aux_decl_326 u'.aux_decl_326) (Q.ε u) (Q.ε u'))
    (x : ℝ → aux_sym_8606 k (d + 2)) (φ : MulAut (Order.aux_sym_348 (d + 2))) (hx : Continuous x)
    (hφ : aux_sym_8435 Q.R.K (fun θ => (x θ).aux_decl_326) φ) : aux_sym_9908 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, aux_sym_706, hf2⟩ := hφ
  have L := carry d (Fin k)
  have aux_sym_827 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).aux_decl_326 (x θ').aux_decl_326 * f θ ∧
      aux_sym_9908 (Q.R.K (x θ).aux_decl_326 (x θ').aux_decl_326) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (aux_sym_3679 (x θ)))
  set A := {θ : ℝ | aux_sym_9908 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem aux_lem_2857 : auxDef_5705 := by
  intro path aux_sym_3472 cross k d Q
  exact ⟨eventually_nhds_lem_6 path aux_sym_3472 cross Q,
    of_eventually_nhds_lem_4 path.carry Q (eventually_nhds_lem_6 path aux_sym_3472 cross Q)⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779
