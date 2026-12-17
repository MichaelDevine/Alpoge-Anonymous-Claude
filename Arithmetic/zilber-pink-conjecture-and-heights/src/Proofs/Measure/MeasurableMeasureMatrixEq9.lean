module
public import Proofs.Measure.MeasurableMeasureZmodEq16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs2231
open aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone.AuxNs6610

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem aux_eq_lem_11050 (g : auxDef_4947) (y : W.M.F) :
    g • y = aux_sym_3844.aux_decl_926 (W.act.hom g) (fun A => W.fld_1840 g Unit A) y := by
  show W.aux_sym_192 g y = _
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_3844.aux_eq_lem_13902, AuxStruct53.aux_sym_4406]

omit [W.IsDense] in
private theorem eq_of_finset_lem_123 (g : auxDef_4947) (N' : Finset (OnePoint (aux_sym_7932 p))) (z : OnePoint (aux_sym_7932 p) → W.M.F)
    (s : OnePoint (aux_sym_7932 p)) : g • aux_sym_10283 p N' z s = aux_sym_10283 p N' (fun v => g • z v) s := by
  simp only [aux_eq_lem_11050]
  rw [aux_eq_lem_12801]

omit [W.IsDense] in
private theorem aux_eq_lem_615 (g : auxDef_4947) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.aux_eq_lem_10995 g x y

omit [W.IsDense] in
private theorem eq_of_nnreal_lem_291 (g : auxDef_4947) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.eq_of_nnreal_lem_290 g c x

omit [W.IsDense] in
private theorem of_zmod_lem_114 (hn : 1 ≤ n) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') : AuxNs6901 E₁ E₂ w (aux_sym_4010 E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := AuxNs2909.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := AuxNs2909.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, aux_sym_1611 p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [zmod_eq_lem_209, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, aux_sym_1611 p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have aux_sym_1538 : aux_sym_1611 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [zmod_eq_lem_209, map_one]
  have aux_sym_6653 : aux_sym_1611 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [zmod_eq_lem_209, map_zero]
  refine ⟨Matrix.of ![aux_sym_4010 (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [aux_sym_8872, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [aux_sym_378, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), aux_sym_1611 p 0 (x - y) = aux_sym_1611 p 0 x - aux_sym_1611 p 0 y := by
      intro x y
      simp only [zmod_eq_lem_209, map_sub]
    rw [hsub, aux_sym_2518, aux_sym_2518, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [aux_sym_4010, a₁, b₁, aux_sym_1538, aux_sym_6653]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [aux_sym_4010, b₁, b₂, aux_sym_1538, aux_sym_6653, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [aux_sym_4010, a₁, b₁, a₂, b₂, aux_sym_1538, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [aux_sym_378, aux_sym_4010, Fin.sum_univ_two]
    | coe s' => simp [aux_sym_378, aux_sym_4010, Fin.sum_univ_two]

private theorem eq_of_zmod_nnreal_lem_27 (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_step_31610 : ∀ μ ∈ aux_decl_165 p, b 0 μ ≤ ϱ)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hF : AuxNs6901 E₁ E₂ v L L') {M : ℕ} {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)} (hT : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) Z))
    (σ : auxDef_4947) (h_step_29290 : aux_decl_574 σ L = L) (h_step_28405 : aux_decl_574 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_step_52860 : aux_decl_574 σ (aux_sym_4010 E₁ E₂ w) = fun ω => aux_sym_4010 E₁ E₂ w ω + κ (Z ω)) :
    σ • (zmodNnrealDef_14 S n b e E₁ E₂ w ⊞₂ ϱ • aux_sym_9505 W Z) = zmodNnrealDef_14 S n b e E₁ E₂ w ⊞₂ ϱ • aux_sym_9505 W Z := by
  have h_step_9403 := of_zmod_lem_114 hn hE hvw hF
  have h_step_24291 : AuxNs2909 (aux_sym_352 (aux_sym_4010 E₁ E₂ w) L) := AuxNs6901.aux_lem_10183 hE h_step_9403
  have hX : AuxNs2909 (aux_sym_4010 E₁ E₂ w) := h_step_24291.aux_decl_90
  have hL : AuxNs2909 L := h_step_24291.snd
  have aux_sym_5944 : AuxNs2909 Z := hT.snd
  have h_step_26938 : Indep (aux_sym_352 E₁ E₂) Z := hT.aux_lem_150
  have hfX := (of_zmod_lem_123 h_step_9403).1
  have h_step_29554 := (of_zmod_lem_123 h_step_9403).2
  have h_step_45278 : Indep Z (aux_sym_352 L (aux_sym_4010 E₁ E₂ w)) :=
    h_step_26938.symm.mono (aux_sym_1069.aux_lem_22342 Z) fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨h_step_29554 ω ω' (by simp [aux_sym_352, h.1, h.2]), hfX ω ω' (by simp [aux_sym_352, h.1, h.2])⟩
  have h_step_20746 : Indep L (aux_sym_352 Z (aux_sym_4010 E₁ E₂ w)) := (h_step_45278.aux_lem_58 h_step_24291.aux_lem_150.symm).2
  have hXZ : Indep (aux_sym_4010 E₁ E₂ w) Z := h_step_26938.mono hfX (aux_sym_1069.aux_lem_22342 Z)
  have hX' : AuxNs2909 (fun ω => aux_sym_4010 E₁ E₂ w ω + κ (Z ω)) :=
    (AuxNs2909.aux_lem_5600 (aux_sym_3104.2 ⟨hX, aux_sym_5944, hXZ⟩) κ).aux_decl_90
  have h_step_35279 : aux_sym_34 (aux_sym_352 Z (aux_sym_4010 E₁ E₂ w)) (ϱ • aux_sym_9505 W Z) :=
    (of_nnreal_lem_282 ϱ aux_sym_5944).mono (aux_sym_1069.aux_sym_10186 Z _)
  have h_step_3937 : aux_sym_34 (aux_sym_352 Z (aux_sym_4010 E₁ E₂ w)) (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) :=
    ((aux_sym_460 S hb).eqv.aux_sym_35 hX).mono (aux_sym_1069.aux_sym_2975 _ _)
  have h_step_8126 : aux_sym_34 (aux_sym_352 Z (aux_sym_4010 E₁ E₂ w)) (zmodPrimeNnrealDef_6 S n b fun ω => aux_sym_4010 E₁ E₂ w ω + κ (Z ω)) :=
    ((aux_sym_460 S hb).eqv.aux_sym_35 hX').mono fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : AuxNs3846 (zmodPrimeNnrealDef_6 S n e L) := (aux_sym_460 S he).aux_sym_3123 L hL
  have h_step_51230 : aux_sym_34 L (zmodPrimeNnrealDef_6 S n e L) := (aux_sym_460 S he).eqv.aux_sym_35 hL
  rw [eq_of_zmod_lem_261 S hb he hint hE h_step_9403, aux_eq_lem_615, aux_eq_lem_615, eq_of_nnreal_lem_291,
    (aux_sym_460 S hb).eqv σ _ hX, h_step_52860, (aux_sym_460 S he).eqv σ L hL, h_step_29290, aux_lem_13833 σ Z aux_sym_5944, h_step_28405,
    aux_sym_7494 (zmodPrimeNnrealDef_6 S n b _) (zmodPrimeNnrealDef_6 S n e L), ← (dist_eq_lem_62 h_step_20746 hN h_step_51230 h_step_8126 h_step_35279).2,
    eq_of_zmod_nnreal_lem_49 S κ hb h_step_31610 hX hXZ, (dist_eq_lem_62 h_step_20746 hN h_step_51230 h_step_3937 h_step_35279).2, aux_sym_7494 (zmodPrimeNnrealDef_6 S n e L)]

private theorem eq_of_zmod_nnreal_lem_39 {b e : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (h_step_43228 : ∀ μ ∈ aux_decl_165 p, e 0 μ ≤ ϱ)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hF : AuxNs6901 E₁ E₂ v L L') {M : ℕ} {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)} (hT : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) Z))
    (σ : auxDef_4947) (h_step_29290 : aux_decl_574 σ L = L) (h_step_28405 : aux_decl_574 σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (h_step_53145 : aux_decl_574 σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (zmodNnrealDef_14 S n b e E₁ E₂ v ⊞₂ ϱ • aux_sym_9505 W Z) = zmodNnrealDef_14 S n b e E₁ E₂ v ⊞₂ ϱ • aux_sym_9505 W Z := by
  have h_step_14446 : AuxNs2909 (aux_sym_352 L L') := AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := h_step_14446.aux_decl_90
  have hL' : AuxNs2909 L' := h_step_14446.snd
  have aux_sym_5944 : AuxNs2909 Z := hT.snd
  have h_step_26938 : Indep (aux_sym_352 E₁ E₂) Z := hT.aux_lem_150
  have h_step_29554 := (of_zmod_lem_123 hF).1
  have h_step_12682 := (of_zmod_lem_123 hF).2
  have h_step_43381 : Indep Z (aux_sym_352 L L') :=
    h_step_26938.symm.mono (aux_sym_1069.aux_lem_22342 Z) fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨h_step_29554 ω ω' (by simp [aux_sym_352, h.1, h.2]), h_step_12682 ω ω' (by simp [aux_sym_352, h.1, h.2])⟩
  have h_step_29805 : Indep L (aux_sym_352 Z L') := (h_step_43381.aux_lem_58 h_step_14446.aux_lem_150).2
  have h_step_4428 : Indep L' Z := h_step_26938.mono h_step_12682 (aux_sym_1069.aux_lem_22342 Z)
  have hY' : AuxNs2909 (fun ω => L' ω + κ (Z ω)) := (AuxNs2909.aux_lem_5600 (aux_sym_3104.2 ⟨hL', aux_sym_5944, h_step_4428⟩) κ).aux_decl_90
  have h_step_35279 : aux_sym_34 (aux_sym_352 Z L') (ϱ • aux_sym_9505 W Z) := (of_nnreal_lem_282 ϱ aux_sym_5944).mono (aux_sym_1069.aux_sym_10186 Z _)
  have h_step_40731 : aux_sym_34 (aux_sym_352 Z L') (zmodPrimeNnrealDef_6 S n e L') := ((aux_sym_460 S he).eqv.aux_sym_35 hL').mono (aux_sym_1069.aux_sym_2975 _ _)
  have h_step_32324 : aux_sym_34 (aux_sym_352 Z L') (zmodPrimeNnrealDef_6 S n e fun ω => L' ω + κ (Z ω)) :=
    ((aux_sym_460 S he).eqv.aux_sym_35 hY').mono fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : AuxNs3846 (zmodPrimeNnrealDef_6 S n b L) := (aux_sym_460 S hb).aux_sym_3123 L hL
  have h_step_51230 : aux_sym_34 L (zmodPrimeNnrealDef_6 S n b L) := (aux_sym_460 S hb).eqv.aux_sym_35 hL
  rw [eq_of_zmod_lem_261 S hb he hint hE hF, aux_eq_lem_615, aux_eq_lem_615, eq_of_nnreal_lem_291,
    (aux_sym_460 S hb).eqv σ L hL, h_step_29290, (aux_sym_460 S he).eqv σ L' hL', h_step_53145, aux_lem_13833 σ Z aux_sym_5944, h_step_28405,
    ← (dist_eq_lem_62 h_step_29805 hN h_step_51230 h_step_32324 h_step_35279).2, eq_of_zmod_nnreal_lem_49 S κ he h_step_43228 hL' h_step_4428, (dist_eq_lem_62 h_step_29805 hN h_step_51230 h_step_40731 h_step_35279).2]

theorem dist_nnreal_le_of_measurable_lem_2 (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {lo hi : ℝ}
    (hlo : 0 < lo) (h_step_52389 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset aux_sym_247} {M : ℕ} (hM : 1 ≤ M) {Z : aux_sym_1797 → Fin M → ZMod (p ^ n)} (h_step_18853 : AuxNs2909 Z)
    (h_step_44086 : (aux_sym_788.aux_decl_51 J).Is Z) (hI : DependsOn (aux_sym_352 E₁ E₂) (I : Set aux_sym_247)) (hIJ : Disjoint I J) :
    AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L ⊞₂
        θ • zmodPrimeNnrealDef_6 S n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) L') (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * aux_sym_6129 (aux_sym_9505 W L') (θ • zmodPrimeNnrealDef_6 S n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) L') -
      aux_sym_2804 (θ • zmodPrimeNnrealDef_6 S n (nnrealDef_76 U m (N.card : ℝ≥0)⁻¹) L') *
        dist (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z) (AuxNs4528.aux_sym_2745 _ (hi.toNNReal • aux_sym_9505 W Z)) / √(M : ℝ) ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (t • zmodPrimeNnrealDef_6 S n (auxDef_5939 n (U.indicator 1)) L)
        (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have h_step_14446 : AuxNs2909 (aux_sym_352 L L') := AuxNs6901.aux_lem_10183 hE hF
  have hL : AuxNs2909 L := h_step_14446.aux_decl_90
  have hL' : AuxNs2909 L' := h_step_14446.snd
  have h_step_26938 : Indep (aux_sym_352 E₁ E₂) Z :=
    of_finset_lem_76 hI (aux_sym_1069.aux_sym_10659 h_step_44086) hIJ
  have hT : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) Z) := aux_sym_3104.2 ⟨hE, h_step_18853, h_step_26938⟩
  obtain ⟨g, hg, h_step_54951, h_step_39373, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have h_step_55453 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have aux_sym_7589 : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h_step_25147 : DependsOn (aux_sym_352 (aux_sym_352 E₁ E₂) Z) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
    have h1 := hI.mono (show ((I : Set aux_sym_247)) ⊆ ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) by simp)
    have h2 := (aux_sym_1069.aux_sym_10659 h_step_44086).mono
      (show ((J : Set aux_sym_247)) ⊆ ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : auxDef_4947, aux_decl_574 σ (aux_sym_352 (aux_sym_352 E₁ E₂) Z) =
      aux_sym_352 (fun ω => aux_sym_352 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := AuxNs2909.aux_lem_5600 hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have h_step_4003 : DependsOn (aux_sym_352 (fun ω => aux_sym_352 E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
      intro x y hxy
      have h := h_step_25147 hxy
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj h_step_25147 h_step_4003 (aux_sym_1069.aux_lem_22646 hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have h_step_13932 : ∀ j, aux_decl_574 (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have h_step_49230 : ∀ j, aux_decl_574 (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have h_step_28405 : ∀ j, aux_decl_574 (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have h_step_29290 : ∀ j, aux_decl_574 (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (h_step_13932 j) ω
    have e2 := congrFun (h_step_49230 j) ω
    simp only [aux_decl_574, Function.comp_apply] at e1 e2 ⊢
    rw [h_step_54951]
    simp only [aux_sym_378, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * h_step_55453
  have h_step_53145 : ∀ j, aux_decl_574 (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (h_step_13932 j) ω
    have e2 := congrFun (h_step_49230 j) ω
    simp only [aux_decl_574, Function.comp_apply] at e1 e2 ⊢
    rw [h_step_39373]
    simp only [aux_sym_378, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * aux_sym_7589
  have h_step_52860 : ∀ j w, aux_decl_574 (σ j) (aux_sym_4010 E₁ E₂ w) = fun ω => aux_sym_4010 E₁ E₂ w ω +
      aux_sym_4010 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (h_step_13932 j) ω
    have e2 := congrFun (h_step_49230 j) ω
    simp only [aux_decl_574, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [aux_decl_574, aux_sym_4010] using e2
    | coe s =>
      simp only [aux_decl_574, Function.comp_apply, aux_sym_4010, e1, e2]
      ring
  have hb := of_measurable_lem_11 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := of_measurable_lem_11 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) i μ ≤ auxDef_5939 (m + 1) (aux_sym_9676 U) i μ ∧
      auxDef_5939 (m + 1) (aux_sym_9676 U) (i + 1) μ ≤ auxDef_5939 m (aux_sym_9676 U) i μ := by
    intro i μ _
    simp only [auxDef_5939]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have aux_sym_2022 : ∀ μ, aux_sym_9676 U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_step_52389 hμ).2
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  have aux_sym_989 : ∀ μ ∈ aux_decl_165 p, auxDef_5939 (m + 1) (aux_sym_9676 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [auxDef_5939, Nat.succ_pos m, ite_true]
    exact aux_sym_2022 μ
  have he0 : ∀ μ ∈ aux_decl_165 p, auxDef_5939 m (aux_sym_9676 U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [auxDef_5939]
    split_ifs
    · exact aux_sym_2022 μ
    · exact zero_le
  have h_step_4438 : ∀ j s', σ j • (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z).aux_sym_347 s' =
      (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z).aux_sym_347 s' := by
    intro j s'
    unfold zmodNnrealFinsetDef_20 aux_sym_8794
    have aux_sym_9320 : ∀ w : OnePoint (ZMod p), σ j • (zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • aux_sym_9505 W Z) = zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 U)) (auxDef_5939 m (aux_sym_9676 U)) E₁ E₂ w ⊞₂
        hi.toNNReal • aux_sym_9505 W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact eq_of_zmod_nnreal_lem_39 S hb he hint he0 hE hF hT (σ j) (h_step_29290 j) (h_step_28405 j) (fun z => z j) (h_step_53145 j)
      · exact eq_of_zmod_nnreal_lem_27 S hn hb he hint aux_sym_989 hE hwv hF hT (σ j) (h_step_29290 j) (h_step_28405 j)
          (fun z => aux_sym_4010 (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (h_step_52860 j w)
    rw [AuxNs4528.aux_eq_lem_6979, aux_eq_lem_14502, eq_of_nnreal_lem_291, eq_of_finset_lem_123, aux_eq_lem_12947 p _ _ _ _ fun x _ => aux_sym_9320 _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := of_measurable_nnreal_lem_12 hW hU hUI hm hε
  have h_step_5038 := of_nnreal_lem_350 θ hpe
  have h_step_22576 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := of_measurable_nnreal_lem_30 (n := n) h_step_22576 h1b
  have hxt := of_nnreal_lem_350 t hx
  have h_step_12682 := (of_zmod_lem_123 hF).2
  have h_step_29554 := (of_zmod_lem_123 hF).1
  have h_step_7222 : Indep L' Z := h_step_26938.mono h_step_12682 (aux_sym_1069.aux_lem_22342 Z)
  have hYW : AuxNs2909 (aux_sym_352 L' Z) := aux_sym_3104.2 ⟨hL', h_step_18853, h_step_7222⟩
  have h_step_43381 : Indep Z (aux_sym_352 L L') :=
    h_step_26938.symm.mono (aux_sym_1069.aux_lem_22342 Z) fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨h_step_29554 ω ω' (by simp [aux_sym_352, h.1, h.2]), h_step_12682 ω ω' (by simp [aux_sym_352, h.1, h.2])⟩
  have h_step_26368 : Indep L (aux_sym_352 L' Z) :=
    ((h_step_43381.aux_lem_58 h_step_14446.aux_lem_150).2).mono (aux_sym_1069.aux_lem_22342 L) fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := dist_le_of_nnreal_lem_55 (zmodNnrealFinsetDef_20 S n N U m E₁ E₂ hi.toNNReal Z) (aux_sym_138 (K := aux_sym_7932 p) p v) hM hYW h_step_26368
    ((aux_sym_460 S hxt).aux_sym_3123 L hL) ((aux_sym_460 S hxt).eqv.aux_sym_35 hL) (aux_sym_460 S h_step_5038) hi.toNNReal σ h_step_29290 h_step_53145 h_step_4438
  rw [aux_lem_17964 S hx t hL, aux_lem_17964 S hpe θ hL'] at key
  exact key

end aux_sym_9833.AuxNs2231
