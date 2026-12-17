module
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Galois.GaloisNumberFieldDistEq15
public import Proofs.Measure.MeasureGaloisNumberFieldLe364
public import Proofs.ZMod.ZmodNnrealFinsetEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem eq_zero_of_finset_lem_21 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι) :
    aux_sym_4518 s (fun _ : ι => (0 : X)) = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem aux_lem_15656 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, aux_sym_1797 → Γ α}
    (hU : AuxNs2909 fun ω α => X α ω) : AuxNs2970 X :=
  ((aux_iff_lem_1763 (E := X)).mp hU).2

private theorem aux_lem_25377 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, aux_sym_1797 → Γ α}
    (hX : AuxNs2909 fun o α => X α o) (α : σ) : AuxNs2909 (X α) := by
  exact (aux_iff_lem_1763.mp hX).1 α

private theorem aux_sym_610 (h : AuxStruct6 L) : AuxNs3846 (0 : h.W.M.F) := by
  have h0 : AuxNs3846 (aux_sym_9505 h.W (fun _ : aux_sym_1797 => ())) := aux_lem_13361 ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.aux_lem_1820).2.2 0 _ h0
  rwa [aux_sym_10020.nnreal_eq_zero_lem_2] at this

private theorem aux_lem_2438 (h : AuxStruct6 L) : AuxNs5943 {x : h.W.M.F | AuxNs3846 x} where
  zero := aux_sym_610 h
  smul c x hx := (h.toExt.aux_lem_1820).2.2 c x hx
  box x hx y hy := (h.toExt.aux_lem_1820).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem aux_lem_32525 (h : AuxStruct6 L) {Γ : σ → Type} (Z : ∀ α, aux_sym_1797 → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : AuxNs3846 (aux_sym_4646 h.W Z t) :=
  (aux_lem_2438 h).aux_sym_4518 fun j _ => (aux_lem_2438 h).smul _ _ (aux_lem_13361 (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_lem_3732 {Γ : σ → Type} {E : aux_sym_1797 → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem aux_sym_2044 {h : AuxStruct6 L} {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (aux_sym_5944 : AuxNs2970 Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) (hy : ∀ α, AuxNs3846 (y α) ∧ aux_sym_34 (Z α) (y α)) :
    aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ y = aux_sym_4518 Finset.univ (fun α => x α ⊞₂ y α) ∧
      aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2 = ∑ α, aux_sym_2804 (x α) ^ 2 ∧
      aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ y) = ∑ α, aux_sym_6129 (x α) (y α) := by
  have hx' : ∀ α, aux_sym_34 (Z α) (x α) ∧ AuxNs3846 (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, aux_sym_34 (Z α) (y α) ∧ AuxNs3846 (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, aux_sym_34 (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ AuxNs3846 ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(aux_lem_5172 (Z α)).1.zero, aux_sym_610 h⟩
  obtain ⟨-, hip, aux_sym_903⟩ := dist_finset_eq_lem_2 h aux_sym_5944 hx' hy'
  obtain ⟨hd, -, -⟩ := dist_finset_eq_lem_2 h aux_sym_5944 hx' h0
  refine ⟨aux_sym_903, ?_, hip⟩
  rw [eq_zero_of_finset_lem_21] at hd
  simpa [aux_sym_2804] using hd

variable (w : AuxNs1686 L) {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def AuxNs1686.nnrealFinsetDef_6 (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) : w.W.M.F :=
  aux_sym_4518 Finset.univ fun α => s α • (J α).Y (X α)

theorem AuxNs1686.of_nnreal_lem_138 (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : aux_sym_1797 → (∀ α, aux_sym_8728 w.D (q α)) => w.nnrealFinsetDef_6 J s fun α ω => E ω α) := by
  intro g E hE
  unfold AuxNs1686.nnrealFinsetDef_6
  rw [eq_of_finset_lem_52]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (aux_lem_25377 (X := fun α ω => E ω α) hE α)]
  rfl

theorem AuxNs1686.of_nnreal_lem_455 (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
    (hU : AuxNs2909 fun ω α => X α ω) : AuxNs3846 (w.nnrealFinsetDef_6 J s X) :=
  (aux_lem_2438 w.toAuxStruct6).aux_sym_4518 fun α _ => (aux_lem_2438 w.toAuxStruct6).smul _ _
    ((J α).aux_sym_3123 (X α) (aux_lem_25377 hU α))

theorem AuxNs1686.of_nnreal_lem_291 (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
    (hU : AuxNs2909 fun ω α => X α ω) : aux_sym_34 (fun ω α => X α ω) (w.nnrealFinsetDef_6 J s X) := by
  exact (aux_lem_5172 _).1.aux_sym_4518 fun α _ => (aux_lem_5172 _).1.smul _ _
    (((J α).fix (X α) (aux_lem_25377 hU α)).mono fun ω ω' h => congrFun h α)

theorem AuxNs1686.sum_le_of_nnreal_lem_7 (J : ∀ α, w.AuxNs3805 sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} (hU : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef_6 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (integralNnrealFinsetDef sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : AuxNs2970 X := aux_lem_15656 hU
  have hc : ∀ α, AuxNs3846 (s α • (J α).Y (X α)) ∧ aux_sym_34 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(aux_lem_2438 w.toAuxStruct6).smul _ _ ((J α).aux_sym_3123 (X α) (aux_lem_25377 hU α)),
      (aux_lem_5172 _).1.smul _ _ ((J α).fix (X α) (aux_lem_25377 hU α))⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 (h := w.toAuxStruct6) hI hc hc
  unfold AuxNs1686.nnrealFinsetDef_6
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J α) (aux_lem_25377 hU α))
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

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem aux_sym_2680 {h : AuxStruct6 L} (s : σ → ℝ≥0) :
    AuxStruct273 (fun E : aux_sym_1797 → (∀ α, G α) => aux_sym_4646 h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (aux_lem_3732 hE.1 α)]
    rfl
  · exact aux_lem_32525 h _ (fun α => aux_lem_3732 hE.1 α) s

private theorem list_i_union_eq_of_nnreal_lem {h : AuxStruct6 L} {ι : Type} [DecidableEq ι] (I : ι → Finset aux_sym_247)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → aux_sym_1917 aux_sym_247)
    (hy : ∀ a, (y a).AuxNs6217 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, h.W.aux_sym_7334⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : aux_sym_1917 aux_sym_247, xa.AuxNs6217 (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨aux_sym_1917.aux_sym_256, aux_sym_1917.aux_lem_14245, by rw [h0, aux_sym_10020.nnreal_eq_zero_lem_2]; exact h.W.aux_sym_7334⟩
      · exact ⟨(y a).aux_sym_226 (s a), (hy a).aux_sym_226 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem aux_lem_32886 {h : AuxStruct6 L} (s : σ → ℝ≥0) {E : aux_sym_1797 → (∀ α, G α)} (hE : AuxNs2909 E) :
    AuxNs6591 h (aux_sym_4646 h.W (fun α ω => E ω α) s) := by
  classical
  have hI : AuxNs2970 fun α ω => E ω α := aux_lem_15656 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, h_step_32633⟩ := AuxNs2970.aux_lem_24768 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => aux_lem_3732 hE.1 α
  have hy : ∀ α, (aux_sym_1917.F (Setoid.ker (aux_decl_574 g fun ω => E ω α))).AuxNs6217 (I α) :=
    fun α => aux_sym_1917.aux_lem_28911 (iff_of_finset_lem_54.mp (h_step_32633 α))
  obtain ⟨x, hx, hF⟩ := list_i_union_eq_of_nnreal_lem (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • aux_sym_4646 h.W (fun α ω => E ω α) s =
      aux_sym_4518 Finset.univ fun α => s α • h.W.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g fun ω => E ω α))) := by
    unfold aux_sym_4646
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    rw [smul_comm g (s α), aux_sym_7913 g (hL α)]
    rfl
  have hP : x.AuxNs392 := ⟨_, hx⟩
  have hx' : h.W.F x = g • aux_sym_4646 h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : AuxNs4763 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.aux_eq_lem_11722 (g⁻¹) hP, ← h.W.aux_eq_lem_22, hx', inv_smul_smul]

private theorem of_nnreal_lem_245 {h : AuxStruct6 L} {Γ Δ : Type} {X : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • aux_sym_9505 h.W X ⊞₂ (t + r) • aux_sym_9505 h.W Y = t • aux_sym_9505 h.W (aux_sym_352 X Y) ⊞₂ r • aux_sym_9505 h.W Y := by
  haveI : h.W.IsDense := h.toExt.aux_lem_6289
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : AuxNs3846 (t • aux_sym_9505 h.W X) := (aux_lem_2438 h).smul _ _ (aux_lem_13361 hX)
  rw [← aux_sym_2792, (dist_eq_lem_62 hi hN ((aux_lem_5172 X).1.smul _ _ (aux_sym_9660 hX))
    ((aux_lem_5172 Y).1.smul _ _ (aux_sym_9660 hY)) ((aux_lem_5172 Y).1.smul _ _ (aux_sym_9660 hY))).2, ← aux_sym_7451,
    ← (aux_sym_9780 hi).1]

private theorem finset_of_nnreal_lem_4 {h : AuxStruct6 L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : aux_sym_1797 → (∀ α, G α)} (hV : AuxNs2909 (aux_sym_352 V E')) :
    aux_sym_4646 h.W (fun α ω => V ω α) s ⊞₂ s₀ • aux_sym_9505 h.W E' =
      aux_sym_4518 Finset.univ fun α => s α • aux_sym_9505 h.W (aux_sym_352 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • aux_sym_9505 h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.aux_lem_6289
  have h_step_42058 : AuxNs2909 E' := AuxNs2909.snd hV
  have h_step_40635 : ∀ α, Loc fun ω => E' ω α := fun α => aux_lem_3732 h_step_42058.1 α
  have h_step_47016 : ∀ α, Loc fun ω => V ω α := fun α => aux_lem_3732 (AuxNs2909.aux_decl_90 hV).1 α
  have h_step_29720 : AuxNs2970 fun α ω => E' ω α := ((aux_iff_lem_1763 (E := fun α ω => E' ω α)).mp h_step_42058).2
  have h1 : aux_sym_4646 h.W (fun α ω => E' ω α) 1 = aux_sym_9505 h.W E' := aux_eq_lem_4154 h.W h_step_29720 h_step_40635
  have hF : s₀ • aux_sym_9505 h.W E' = aux_sym_4518 Finset.univ fun α => s₀ • aux_sym_9505 h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold aux_sym_4646
    rw [aux_sym_670]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : AuxNs2909 fun ω α => (V ω α, E' ω α) := aux_sym_1069.aux_lem_17925 hV e
  have hIP : AuxNs2970 fun α ω => (V ω α, E' ω α) :=
    ((aux_iff_lem_1763 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, aux_sym_34 (fun ω => (V ω α, E' ω α)) (s α • aux_sym_9505 h.W (fun ω => V ω α)) ∧
      AuxNs3846 (s α • aux_sym_9505 h.W (fun ω => V ω α)) := fun α =>
    ⟨(aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_47016 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (aux_lem_2438 h).smul _ _ (aux_lem_13361 (h_step_47016 α))⟩
  have hx' : ∀ α, aux_sym_34 (fun ω => (V ω α, E' ω α)) (s₀ • aux_sym_9505 h.W (fun ω => E' ω α)) ∧
      AuxNs3846 (s₀ • aux_sym_9505 h.W (fun ω => E' ω α)) := fun α =>
    ⟨(aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_40635 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (aux_lem_2438 h).smul _ _ (aux_lem_13361 (h_step_40635 α))⟩
  obtain ⟨-, -, hb⟩ := dist_finset_eq_lem_2 h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (aux_sym_4518 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (AuxNs2909.aux_lem_150 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := of_nnreal_lem_245 (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem aux_sym_1350 {h : AuxStruct6 L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : aux_sym_1797 → (∀ α, G α) => aux_sym_4646 h.W (fun α ω => E ω α) s) (fun E => s₀ • aux_sym_9505 h.W E) := by
  intro E E' hE
  have hD : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := AuxNs2909.aux_lem_5600 hE id
  refine (finset_of_nnreal_lem_4 hs hD).trans (Eq.trans ?_ (finset_of_nnreal_lem_4 hs hE).symm)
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

end aux_sym_9833.Field.AuxNs305
