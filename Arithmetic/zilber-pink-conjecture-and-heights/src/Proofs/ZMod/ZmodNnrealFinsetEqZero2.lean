module

public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.DistNnreal7
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Metric.DistNnrealFinsetEq13
public import Proofs.Measure.MeasurableMeasureIntegrableLe84
public import Proofs.Measure.MeasureZmodPrime158

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem eq_zero_of_finset_lem_21 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι) :
    aux_sym_4518 s (fun _ : ι => (0 : X)) = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem aux_lem_15656 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hU : AuxNs2909 fun ω α => X α ω) : AuxNs2970 X := by
  refine ⟨fun α => (of_zmod_lem_169 hU α).1, fun c => ?_⟩
  have h1 : aux_sym_297 (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, aux_sym_297 (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(of_zmod_lem_169 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem aux_eq_zero_lem_1855 (A : aux_sym_279) : AuxNs5943 {x : A.M.F | x.aux_sym_181 = 0} where
  zero := aux_sym_6440.aux_sym_8397
  smul c x hx := by
    show (c • x).aux_sym_181 = 0
    rw [aux_sym_6440.aux_sym_1080, show x.aux_sym_181 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, show x.aux_sym_181 = 0 from hx, show y.aux_sym_181 = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem eq_zero_of_nnreal_lem_31 (A : aux_sym_279) {Γ : σ → Type} (Z : ∀ α, aux_sym_1797 → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (aux_sym_4646 A.toAuxStruct53 Z t).aux_sym_181 = 0 :=
  (aux_eq_zero_lem_1855 A).aux_sym_4518 fun j _ => (aux_eq_zero_lem_1855 A).smul _ _ (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_3732 {Γ : σ → Type} {E : aux_sym_1797 → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem aux_sym_2044 {A : aux_sym_279} {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (aux_sym_5944 : AuxNs2970 Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).aux_sym_181 = 0 ∧ aux_sym_34 (Z α) (x α)) (hy : ∀ α, (y α).aux_sym_181 = 0 ∧ aux_sym_34 (Z α) (y α)) :
    aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ y = aux_sym_4518 Finset.univ (fun α => x α ⊞₂ y α) ∧
      aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2 = ∑ α, aux_sym_2804 (x α) ^ 2 ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ y) = ∑ α, aux_sym_6129 (x α) (y α) := by
  have hx' : ∀ α, aux_sym_34 (Z α) (x α) ∧ (x α).aux_sym_181 = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, aux_sym_34 (Z α) (y α) ∧ (y α).aux_sym_181 = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, aux_sym_34 (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).aux_sym_181 = 0 :=
    fun α => ⟨(aux_lem_5172 (Z α)).1.zero, aux_sym_6440.aux_sym_8397⟩
  obtain ⟨-, hip, aux_sym_903⟩ := dist_finset_eq_lem_2 A aux_sym_5944 hx' hy'
  obtain ⟨hd, -, -⟩ := dist_finset_eq_lem_2 A aux_sym_5944 hx' h0
  refine ⟨aux_sym_903, ?_, hip⟩
  rw [eq_zero_of_finset_lem_21] at hd
  simpa [aux_sym_2804] using hd

theorem aux_lem_13269 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, aux_sym_1797 → Γ α}
    {B : ∀ α, aux_sym_1797 → Δ α} (hA : AuxNs2909 fun ω α => A α ω) (hB : ∀ α, auxDef_10189 (B α) (A α)) (h_step_53770 : ∀ α, AuxNs2909 (B α)) :
    AuxNs2909 fun ω α => B α ω := by
  obtain ⟨g, I, hd, h_step_32633⟩ := AuxNs2970.aux_lem_24768 (aux_iff_lem_1763.mp hA).2
  have h_step_33835 : ∀ α, DependsOn (aux_decl_574 g (B α)) (I α : Set aux_sym_247) := fun α =>
    aux_sym_1069.aux_lem_12682 (h_step_32633 α) fun ω ω' h => hB α _ _ h
  have hI : AuxNs2970 fun α => aux_decl_574 g (B α) := aux_sym_1069.of_finset_lem_367 h_step_33835 hd
  have hU : AuxNs2909 fun ω α => aux_decl_574 g (B α) ω := aux_iff_lem_1763.mpr ⟨fun α => (h_step_53770 α).aux_decl_574 g, hI⟩
  have hU' := hU.aux_decl_574 g⁻¹
  convert hU' using 1
  funext ω α
  simp [aux_decl_574, Equiv.Perm.inv_def]

variable (w : AuxNs1686) {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def AuxNs1686.nnrealFinsetDef_6 (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, aux_sym_1797 → ZMod (q α)) : w.A.M.F :=
  aux_sym_4518 Finset.univ fun α => s α • (J α).Y (X α)

theorem AuxNs1686.of_nnreal_lem_138 (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : aux_sym_1797 → (∀ α, ZMod (q α)) => w.nnrealFinsetDef_6 J s fun α ω => E ω α) := by
  intro g E hE
  unfold AuxNs1686.nnrealFinsetDef_6
  rw [eq_of_finset_lem_52]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (of_zmod_lem_169 (X := fun α ω => E ω α) hE α)]
  rfl

theorem AuxNs1686.of_nnreal_lem_455 (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hU : AuxNs2909 fun ω α => X α ω) : (w.nnrealFinsetDef_6 J s X).aux_sym_181 = 0 := by
  exact w.of_finset_lem_230 Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (of_zmod_lem_169 hU α)

theorem AuxNs1686.of_nnreal_lem_291 (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    (hU : AuxNs2909 fun ω α => X α ω) : aux_sym_34 (fun ω α => X α ω) (w.nnrealFinsetDef_6 J s X) := by
  exact (aux_lem_5172 _).1.aux_sym_4518 fun α _ => (aux_lem_5172 _).1.smul _ _
    (((J α).fix (X α) (of_zmod_lem_169 hU α)).mono fun ω ω' h => congrFun h α)

theorem AuxNs1686.sum_le_of_nnreal_lem_7 (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, aux_sym_1797 → ZMod (q α)} (hU : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef_6 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (integralNnrealFinsetDef sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : AuxNs2970 X := aux_lem_15656 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).aux_sym_181 = 0 ∧ aux_sym_34 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [aux_sym_6440.aux_sym_1080, (J α).mean (X α) (of_zmod_lem_169 hU α), mul_zero],
      (aux_lem_5172 _).1.smul _ _ ((J α).fix (X α) (of_zmod_lem_169 hU α))⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hc hc
  unfold AuxNs1686.nnrealFinsetDef_6
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J α) (of_zmod_lem_169 hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have aux_sym_1930 : 0 ≤ aux_sym_2804 ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [aux_eq_lem_14871, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : aux_sym_2804 ((J α).Y (X α)) ^ 2 ≤ integralNnrealFinsetDef sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * aux_sym_2804 ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * aux_sym_2804 ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq aux_sym_1930
    _ ≤ (s₀ : ℝ) ^ 2 * (integralNnrealFinsetDef sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem aux_sym_2680 {A : aux_sym_279} (s : σ → ℝ≥0) :
    AuxStruct273 (fun E : aux_sym_1797 → (∀ α, ZMod (q α)) => aux_sym_4646 A.toAuxStruct53 (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (aux_lem_3732 hE.1 α)]
    rfl
  · exact aux_lem_25551 A.prod (eq_zero_of_nnreal_lem_31 A _ (fun α => aux_lem_3732 hE.1 α) s)

private theorem list_i_union_eq_of_nnreal_lem {A : aux_sym_279} {ι : Type} [DecidableEq ι] (I : ι → Finset aux_sym_247)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → aux_sym_1917 aux_sym_247)
    (hy : ∀ a, (y a).AuxNs6217 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, A.toAuxStruct53.aux_sym_7334⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : aux_sym_1917 aux_sym_247, xa.AuxNs6217 (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, by rw [h0, aux_sym_10020.nnreal_eq_zero_lem_2]; exact A.toAuxStruct53.aux_sym_7334⟩
      · exact ⟨(y a).aux_sym_226 (s a), (hy a).aux_sym_226 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.toAuxStruct53.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.toAuxStruct53.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem aux_lem_32886 {A : aux_sym_279} (s : σ → ℝ≥0) {E : aux_sym_1797 → (∀ α, ZMod (q α))} (hE : AuxNs2909 E) :
    AuxNs6591 A (aux_sym_4646 A.toAuxStruct53 (fun α ω => E ω α) s) := by
  classical
  have hI : AuxNs2970 fun α ω => E ω α := aux_lem_15656 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_step_32633⟩ := AuxNs2970.aux_lem_24768 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => aux_lem_3732 hE.1 α
  have hy : ∀ α, (aux_sym_1917.F (Setoid.ker (aux_decl_574 g fun ω => E ω α))).AuxNs6217 (I α) :=
    fun α => aux_sym_1917.aux_lem_28911 (iff_of_finset_lem_54.mp (h_step_32633 α))
  obtain ⟨x, hx, hF⟩ := list_i_union_eq_of_nnreal_lem (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • aux_sym_4646 A.toAuxStruct53 (fun α ω => E ω α) s =
      aux_sym_4518 Finset.univ fun α => s α • A.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g fun ω => E ω α))) := by
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (hL α)]
    rfl
  have hP : x.AuxNs392 := ⟨_, hx⟩
  have hx' : A.F x = g • aux_sym_4646 A.toAuxStruct53 (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : AuxNs4763 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.toAuxStruct53.aux_eq_lem_11722 (g⁻¹) hP, ← A.toAuxStruct53.aux_eq_lem_22, hx', inv_smul_smul]

private theorem of_nnreal_lem_245 {A : aux_sym_279} {Γ Δ : Type} {X : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • aux_sym_9505 A.toAuxStruct53 X ⊞₂ (t + r) • aux_sym_9505 A.toAuxStruct53 Y =
      t • aux_sym_9505 A.toAuxStruct53 (aux_sym_352 X Y) ⊞₂ r • aux_sym_9505 A.toAuxStruct53 Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : AuxNs3846 (t • aux_sym_9505 A.toAuxStruct53 X) :=
    aux_lem_25551 A.prod ((aux_eq_zero_lem_1855 A).smul _ _ (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hX)).1)
  rw [← aux_sym_2792, (dist_eq_lem_62 h hN ((aux_lem_5172 X).1.smul _ _ (aux_sym_9660 hX))
    ((aux_lem_5172 Y).1.smul _ _ (aux_sym_9660 hY)) ((aux_lem_5172 Y).1.smul _ _ (aux_sym_9660 hY))).2, ← aux_sym_7451,
    ← (aux_sym_9780 h).1]

private theorem finset_of_nnreal_lem_4 {A : aux_sym_279} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : aux_sym_1797 → (∀ α, ZMod (q α))} (hV : AuxNs2909 (aux_sym_352 V E')) :
    aux_sym_4646 A.toAuxStruct53 (fun α ω => V ω α) s ⊞₂ s₀ • aux_sym_9505 A.toAuxStruct53 E' =
      aux_sym_4518 Finset.univ fun α => s α • aux_sym_9505 A.toAuxStruct53 (aux_sym_352 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • aux_sym_9505 A.toAuxStruct53 (fun ω => E' ω α) := by
  have h_step_42058 : AuxNs2909 E' := AuxNs2909.snd hV
  have h_step_40635 : ∀ α, Loc fun ω => E' ω α := fun α => aux_lem_3732 h_step_42058.1 α
  have h_step_47016 : ∀ α, Loc fun ω => V ω α := fun α => aux_lem_3732 (AuxNs2909.aux_decl_90 hV).1 α
  have h_step_29720 : AuxNs2970 fun α ω => E' ω α := ((aux_iff_lem_1763 (E := fun α ω => E' ω α)).mp h_step_42058).2
  have h1 : aux_sym_4646 A.toAuxStruct53 (fun α ω => E' ω α) 1 = aux_sym_9505 A.toAuxStruct53 E' := aux_eq_lem_4154 A.toAuxStruct53 h_step_29720 h_step_40635
  have hF : s₀ • aux_sym_9505 A.toAuxStruct53 E' =
      aux_sym_4518 Finset.univ fun α => s₀ • aux_sym_9505 A.toAuxStruct53 (fun ω => E' ω α) := by
    rw [← h1]
    unfold aux_sym_4646
    rw [aux_sym_670]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : AuxNs2909 fun ω α => (V ω α, E' ω α) := aux_sym_1069.aux_lem_17925 hV e
  have hIP : AuxNs2970 fun α ω => (V ω α, E' ω α) :=
    ((aux_iff_lem_1763 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, aux_sym_34 (fun ω => (V ω α, E' ω α)) (s α • aux_sym_9505 A.toAuxStruct53 (fun ω => V ω α)) ∧
      (s α • aux_sym_9505 A.toAuxStruct53 (fun ω => V ω α)).aux_sym_181 = 0 := fun α =>
    ⟨(aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_47016 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (aux_eq_zero_lem_1855 A).smul _ _ (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_47016 α))).1⟩
  have hx' : ∀ α, aux_sym_34 (fun ω => (V ω α, E' ω α)) (s₀ • aux_sym_9505 A.toAuxStruct53 (fun ω => E' ω α)) ∧
      (s₀ • aux_sym_9505 A.toAuxStruct53 (fun ω => E' ω α)).aux_sym_181 = 0 := fun α =>
    ⟨(aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_40635 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (aux_eq_zero_lem_1855 A).smul _ _ (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_40635 α))).1⟩
  obtain ⟨-, -, hb⟩ := dist_finset_eq_lem_2 A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (aux_sym_4518 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (AuxNs2909.aux_lem_150 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := of_nnreal_lem_245 (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem aux_sym_1350 {A : aux_sym_279} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : aux_sym_1797 → (∀ α, ZMod (q α)) => aux_sym_4646 A.toAuxStruct53 (fun α ω => E ω α) s)
      (fun E => s₀ • aux_sym_9505 A.toAuxStruct53 E) := by
  intro E E' h
  have hD : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := AuxNs2909.aux_lem_5600 h id
  refine (finset_of_nnreal_lem_4 hs hD).trans (Eq.trans ?_ (finset_of_nnreal_lem_4 hs h).symm)
  refine congrArg (aux_sym_4518 Finset.univ) (funext fun α => ?_)
  have f1 : auxDef_10189 (aux_sym_352 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (aux_sym_352 (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : auxDef_10189 (aux_sym_352 (fun ω => E ω α) fun ω => E' ω α) (aux_sym_352 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [aux_eq_lem_12077 f1 f2]

end aux_sym_9833
