module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Measure.MeasureZmodPrime101
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureInnerProdTendstoLe2
import Proofs.Topology.FilterContinuousDistMem2
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasureIntegralZmod12
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.MeasurableMeasureNs39
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

section Geometry
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

private theorem aux_lem_15873 (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := dist_lem_19 x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem aux_eq_lem_9005 {𝒦 : Set X} (h_step_11735 : AuxNs938 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : aux_sym_2804 f = aux_sym_2804 f') (hef : aux_sym_6129 e f = aux_sym_6129 e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : aux_sym_6129 (e ⊞₂ g) (f' ⊞₂ g) = aux_sym_6129 e f' + aux_sym_6129 e g + aux_sym_6129 f' g + aux_sym_6129 g g := by
    rw [h_step_11735.add _ hf' _ hg _ (h_step_11735.box _ he _ hg), aux_sym_876 _ f', aux_sym_876 _ g, h_step_11735.add _ he _ hg _ hf',
      h_step_11735.add _ he _ hg _ hg, aux_sym_876 f' e, aux_sym_876 f' g, aux_sym_876 g e]
    ring
  have a2 : aux_sym_6129 e (f' ⊞₂ g) = aux_sym_6129 e f' + aux_sym_6129 e g := h_step_11735.add _ hf' _ hg _ he
  have h_step_5430 : aux_sym_6129 f g = aux_sym_6129 f' g := by
    have h1 := aux_eq_lem_15214 f g
    rw [hfg, aux_eq_lem_15214, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := dist_lem (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := dist_lem e f
    rw [aux_eq_lem_15214, aux_eq_lem_15214, a1, ← aux_sym_2604 g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := eq_of_dist_lem_13 (aux_lem_15873 g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : aux_sym_3431 e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← nnreal_eq_lem_27]; rfl
    have aux_sym_1112 : aux_sym_3431 (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← nnreal_eq_lem_27]; rfl
    rw [m1, aux_sym_1112, hfg] at hm
    exact hm
  have hq : aux_sym_6129 (e ⊞₂ f) g = aux_sym_6129 e g + aux_sym_6129 f g := by
    have h1 := congrArg (fun x => aux_sym_2804 x ^ 2) hm'
    simp only [aux_eq_lem_15214, aux_eq_lem_14871, aux_sym_1725, mul_pow] at h1
    rw [a1, aux_sym_2604 g] at h1
    have hn2 : aux_sym_2804 f ^ 2 = aux_sym_2804 f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [h_step_5430]
    linarith
  refine aux_eq_lem_16131 ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 ?_)
    rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, aux_eq_lem_15214, a2, hq, hn, hef, h_step_5430]
    ring
  · have aux_sym_8407 : aux_sym_6129 e (e ⊞₂ f) + aux_sym_6129 e g ≤ aux_sym_6129 (e ⊞₂ f ⊞₂ g) e := by
      rw [aux_sym_876 _ e]; exact aux_lem_27896 e _ g
    have aux_sym_6691 : aux_sym_6129 (f' ⊞₂ g) (e ⊞₂ f) + aux_sym_6129 (f' ⊞₂ g) g ≤ aux_sym_6129 (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [aux_sym_876 _ (f' ⊞₂ g)]; exact aux_lem_27896 _ _ g
    have aux_sym_5404 : aux_sym_6129 (e ⊞₂ f) f + aux_sym_6129 (e ⊞₂ f) g ≤ aux_sym_6129 (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, aux_sym_876 (f ⊞₂ g)]; exact aux_lem_27896 _ f g
    have c1 : aux_sym_6129 e (e ⊞₂ f) = aux_sym_2804 e ^ 2 + aux_sym_6129 e f := AuxNs3948.aux_eq_lem_5545 e f
    have c2 : aux_sym_6129 (e ⊞₂ f) f = aux_sym_2804 f ^ 2 + aux_sym_6129 f e := by
      rw [aux_sym_876, aux_sym_7494]; exact AuxNs3948.aux_eq_lem_5545 f e
    have aux_sym_10146 : aux_sym_6129 (f' ⊞₂ g) g = aux_sym_2804 g ^ 2 + aux_sym_6129 g f := by
      rw [← hfg, aux_sym_876, aux_sym_7494]; exact AuxNs3948.aux_eq_lem_5545 g f
    rw [aux_eq_lem_15214, aux_eq_lem_15214, a2]
    rw [hq] at aux_sym_5404
    have hn2 : aux_sym_2804 f ^ 2 = aux_sym_2804 f' ^ 2 := by rw [hn]
    have aux_sym_7635 := aux_sym_876 f e
    have aux_sym_4725 := aux_sym_876 g f
    linarith

end Geometry

section AuxNs2219

private theorem of_nnreal_lem_9 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : aux_sym_9833.AuxNs5949 n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem of_measurable_nnreal_lem_20 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : aux_sym_9833.AuxNs5949 n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem aux_eq_lem_10610 (aux_sym_10764 : b - c ≤ a - c) (h_step_7145 : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at h_step_7145; exact (le_min_iff.1 h_step_7145).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 aux_sym_10764
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at aux_sym_10764; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 aux_sym_10764)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at h_step_7145; exact h_step_7145
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end AuxNs2219

section Cones
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_10513 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : aux_sym_1797 → Γ₀} (hX : AuxNs2909 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : aux_sym_1797 → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : AuxNs2909 Y := by
  have h_step_10042 : Y = f ∘ X := funext hY
  rw [h_step_10042]
  exact hX.comp (aux_lem_30302 f hf)

private theorem of_zmod_lem_170 {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) (α : σ) :
    AuxNs2909 (aux_sym_352 (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem aux_sym_3405 {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) :
    AuxNs2909 fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (aux_lem_18682 (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem aux_sym_9113 {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) : AuxNs2909 X :=
  aux_lem_10513 h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem aux_mem_lem_2080 {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 n a → aux_sym_9833.zmodPrimeNnrealDef_6 S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 n a → aux_sym_9833.zmodPrimeNnrealDef_6 S n a (fun ω => Y ω α) ∈ ℒ) ∧
      aux_sym_9505 W X ∈ ℒ ∧ aux_sym_9505 W Y ∈ ℒ := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun x ω => Sum.elim (X ω) (Y ω) x) (aux_sym_3405 h)
  have hX : AuxNs2909 X := aux_sym_9113 h
  have hY : AuxNs2909 Y := aux_lem_10513 h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, h_step_50765, fun α a ha => hmem (Sum.inl α) _ (aux_sym_9833.Cone.aux_sym_6999 S ha),
    fun α a ha => hmem (Sum.inr α) _ (aux_sym_9833.Cone.aux_sym_6999 S ha), ?_, ?_⟩
  · rw [eq_of_finset_lem_384 (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_step_50765.aux_mem_lem_868 fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [eq_of_finset_lem_384 (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_step_50765.aux_mem_lem_868 fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem mem_of_zmod_nnreal_lem_4 {ℒ : Set W.M.F} (h_step_50765 : AuxNs938 ℒ) {X : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), aux_sym_9833.AuxNs5949 n a → aux_sym_9833.zmodPrimeNnrealDef_6 S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α)) : aux_sym_9833.Cone.aux_decl_413 S n a X ∈ ℒ :=
  h_step_50765.aux_mem_lem_868 fun α _ => hm α _ (ha α)

private theorem eq_of_zmod_nnreal_lem_16 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α))
    (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α)) (hab : ∀ α m, ∀ μ ∈ aux_decl_165 p, a α m μ ≤ b α m μ)
    {X Y Z : aux_sym_1797 → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (aux_sym_5944 : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : AuxNs2909 (aux_sym_352 X Y)) (h_step_36932 : AuxNs2909 (aux_sym_352 Z Y)) :
    aux_sym_9833.Cone.aux_decl_413 S n a Z ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b Y = aux_sym_9833.Cone.aux_decl_413 S n a X ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b Y := by
  obtain ⟨ℒ, h_step_50765, hX, hY, -⟩ := aux_mem_lem_2080 S hXY
  obtain ⟨ℒ', h_step_17456, hZ', hY', -⟩ := aux_mem_lem_2080 S h_step_36932
  simp only [aux_sym_9833.Cone.aux_decl_413]
  rw [← h_step_17456.aux_sym_8544 (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← h_step_50765.aux_sym_8544 (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine aux_eq_lem_11186 fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ aux_decl_165 p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := aux_sym_9833.Cone.zmod_lem_72 S (ha α) (hb α) 0 hle β χ (of_zmod_lem_170 hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [aux_sym_5944]
  rw [hz]
  exact key

private theorem of_zmod_nnreal_lem_15 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α))
    (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α)) {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) :
    aux_sym_9833.Cone.aux_decl_413 S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      aux_sym_9833.Cone.aux_decl_413 S n a X ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b Y :=
  aux_sym_9833.Cone.eq_of_zmod_nnreal_lem_35 S (by rintro (α | α); exacts [ha α, hb α]) (aux_sym_3405 h)

private theorem sum_of_zmod_nnreal_lem_2 {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α))
    (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α)) (ha' : ∀ α, aux_sym_9833.AuxNs5949 n (a' α)) (hb' : ∀ α, aux_sym_9833.AuxNs5949 n (b' α))
    {X Y : aux_sym_1797 → σ → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) :
    aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n a X ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b Y) (aux_sym_9833.Cone.aux_decl_413 S n a' X ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b' Y) =
      ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (a α) (a' α) + ∑ α, aux_sym_9833.Cone.aux_decl_156 p n (b α) (b' α) := by
  have hs : ∀ x, aux_sym_9833.AuxNs5949 n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, aux_sym_9833.AuxNs5949 n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← of_zmod_nnreal_lem_15 S ha hb h, ← of_zmod_nnreal_lem_15 S ha' hb' h,
    aux_sym_9833.Cone.sum_eq_lem_225 S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (aux_sym_3405 h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem eq_of_zmod_nnreal_lem_75 {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ aux_decl_165 p, a α m μ = b α m μ)
    (X : aux_sym_1797 → σ → ZMod (p ^ n)) : aux_sym_9833.Cone.aux_decl_413 S n a X = aux_sym_9833.Cone.aux_decl_413 S n b X := by
  unfold aux_sym_9833.Cone.aux_decl_413 aux_sym_9833.zmodPrimeNnrealDef_6
  refine aux_eq_lem_11186 fun α _ => aux_eq_lem_11186 fun m _ => ?_
  congr 1
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem eq_of_nnreal_lem_421 {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ aux_decl_165 p, a i μ * b i μ = a i μ * b' i μ) :
    aux_sym_9833.Cone.aux_decl_156 p n a b = aux_sym_9833.Cone.aux_decl_156 p n a b' := by
  unfold aux_sym_9833.Cone.aux_decl_156
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_measurable_zmod_lem_4 (hW : aux_sym_9833.auxDef_5356) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, aux_sym_9833.AuxNs5949 n (ξ₁ α))
    (h₂ : ∀ α, aux_sym_9833.AuxNs5949 n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (aux_sym_10764 : ∀ α i, ∀ μ ∈ aux_decl_165 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_step_7145 : ∀ α i, ∀ μ ∈ aux_decl_165 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : aux_sym_1797 → σ → ZMod (p ^ n)} (h_step_30781 : AuxNs2909 (aux_sym_352 A Δ)) :
    (aux_sym_9833.Cone.aux_decl_413 S n ξ₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • aux_sym_9505 W Δ =
      aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • aux_sym_9505 W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have h_step_13338 : ∀ α, aux_sym_9833.AuxNs5949 n (e₁ α) := by rw [he₁]; exact fun α => of_nnreal_lem_9 (h₁ α) (hc α)
  have h_step_9941 : ∀ α, aux_sym_9833.AuxNs5949 n (f₁ α) := by rw [hf₁]; exact fun α => of_measurable_nnreal_lem_20 (h₁ α) (hc α)
  have h_step_24116 : ∀ α, aux_sym_9833.AuxNs5949 n (e₂ α) := by rw [he₂]; exact fun α => of_nnreal_lem_9 (h₂ α) (hc α)
  have h_step_5515 : ∀ α, aux_sym_9833.AuxNs5949 n (f₂ α) := by rw [hf₂]; exact fun α => of_measurable_nnreal_lem_20 (h₂ α) (hc α)
  set B : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let h_step_28425 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let h_step_15975 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have h_step_55185 : AuxNs2909 (aux_sym_352 A B) := aux_lem_10513 h_step_30781 (h_step_28425.prod (h_step_28425 - h_step_15975))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [h_step_28425, h_step_15975]⟩) fun ω => by simp [aux_sym_352, h_step_28425, h_step_15975, hB]
  have h_step_42801 : AuxNs2909 (aux_sym_352 B A) := aux_lem_10513 h_step_30781 ((h_step_28425 - h_step_15975).prod h_step_28425)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [h_step_28425, h_step_15975]⟩) fun ω => by simp [aux_sym_352, h_step_28425, h_step_15975, hB]
  have h_step_24142 : AuxNs2909 (aux_sym_352 Δ A) := aux_lem_10513 h_step_30781 (h_step_15975.prod h_step_28425)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [h_step_28425, h_step_15975]⟩) fun ω => by simp [aux_sym_352, h_step_28425, h_step_15975]
  have h_step_25405 : AuxNs2909 (aux_sym_352 Δ B) := aux_lem_10513 h_step_30781 (h_step_15975.prod (h_step_28425 - h_step_15975))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [h_step_28425, h_step_15975]⟩) fun ω => by simp [aux_sym_352, h_step_28425, h_step_15975, hB]
  have h_step_9713 : AuxNs2909 (aux_sym_352 B Δ) := aux_lem_10513 h_step_30781 ((h_step_28425 - h_step_15975).prod h_step_15975)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [h_step_28425, h_step_15975]⟩) fun ω => by simp [aux_sym_352, h_step_28425, h_step_15975, hB]
  have aux_sym_9707 : AuxNs2909 A := aux_sym_9113 h_step_30781
  have h_step_51756 : AuxNs2909 B := aux_sym_9113 h_step_42801
  have uD : AuxNs2909 Δ := aux_sym_9113 h_step_24142
  obtain ⟨h_step_33021, h_step_13846, h_step_27168, h_step_43706, -, -⟩ := aux_mem_lem_2080 S h_step_55185
  obtain ⟨h_step_1218, h_step_26723, h_step_52679, h_step_2450, -, h_step_47432⟩ := aux_mem_lem_2080 S h_step_30781
  obtain ⟨h_step_17769, h_step_12935, h_step_15487, h_step_51774, h_step_43871, -⟩ := aux_mem_lem_2080 S h_step_25405
  have hG₂ : K • aux_sym_9505 W Δ ∈ h_step_1218 := h_step_26723.smul K _ h_step_47432
  have h_step_32713 : K • aux_sym_9505 W Δ ∈ h_step_17769 := h_step_12935.smul K _ h_step_43871
  have h_step_37497 : aux_sym_9833.Cone.aux_decl_413 S n ξ₁ A = aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ A := by
    rw [← aux_sym_9833.Cone.aux_eq_lem_7198 S h_step_13338 h_step_9941 aux_sym_9707]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have h_step_48828 : aux_sym_9833.Cone.aux_decl_413 S n ξ₂ B = aux_sym_9833.Cone.aux_decl_413 S n e₂ B ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B := by
    rw [← aux_sym_9833.Cone.aux_eq_lem_7198 S h_step_24116 h_step_5515 h_step_51756]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : aux_sym_9833.Cone.aux_decl_413 S n ξ₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n ξ₂ B =
      (aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ B) ⊞₂
        (aux_sym_9833.Cone.aux_decl_413 S n f₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B) := by
    rw [h_step_37497, h_step_48828]
    exact h_step_13846.aux_eq_lem_10110 (mem_of_zmod_nnreal_lem_4 S h_step_13846 h_step_27168 h_step_13338) (mem_of_zmod_nnreal_lem_4 S h_step_13846 h_step_27168 h_step_9941) (mem_of_zmod_nnreal_lem_4 S h_step_13846 h_step_43706 h_step_24116)
      (mem_of_zmod_nnreal_lem_4 S h_step_13846 h_step_43706 h_step_5515)
  have aux_sym_10470 : aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ B =
      aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ Δ := by
    have h := eq_of_zmod_nnreal_lem_16 S h_step_24116 h_step_13338 (fun α m μ hμ => by simp only [he₁, he₂]; exact aux_sym_10764 α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      h_step_42801 h_step_24142
    rw [aux_sym_7494, ← h, aux_sym_7494]
  have aux_sym_3593 : aux_sym_9833.Cone.aux_decl_413 S n f₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B =
      aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B :=
    (eq_of_zmod_nnreal_lem_16 S h_step_9941 h_step_5515 (fun α m μ hμ => by simp only [hf₁, hf₂]; exact h_step_7145 α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) h_step_55185 h_step_25405).symm
  have hff : (aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B) ⊞₂ K • aux_sym_9505 W Δ =
      (aux_sym_9833.Cone.aux_decl_413 S n f₂ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ) ⊞₂ K • aux_sym_9505 W Δ := by
    have hle := aux_sym_9833.Cone.of_nnreal_lem_357 S h_step_5515 (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ h_step_9713
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [h_step_12935.aux_lem_58 (mem_of_zmod_nnreal_lem_4 S h_step_12935 h_step_15487 h_step_9941) (mem_of_zmod_nnreal_lem_4 S h_step_12935 h_step_51774 h_step_5515) h_step_32713, ← hle,
      ← h_step_26723.aux_lem_58 (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_9941) (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_5515) hG₂,
      aux_sym_7494 (aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ)]
  have hn : aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B) =
      aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n f₂ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ) := by
    have aux_sym_7635 := sum_of_zmod_nnreal_lem_2 S h_step_9941 h_step_5515 h_step_9941 h_step_5515 h_step_25405
    have aux_sym_4725 := sum_of_zmod_nnreal_lem_2 S h_step_5515 h_step_9941 h_step_5515 h_step_9941 h_step_30781
    rw [aux_sym_2604] at aux_sym_7635 aux_sym_4725
    exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (by rw [aux_sym_7635, aux_sym_4725]; ring)
  have hef : aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ Δ)
      (aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ B) =
      aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ Δ)
        (aux_sym_9833.Cone.aux_decl_413 S n f₂ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ) := by
    conv_lhs => rw [← aux_sym_10470, ← aux_sym_3593]
    rw [sum_of_zmod_nnreal_lem_2 S h_step_13338 h_step_24116 h_step_9941 h_step_5515 h_step_55185, sum_of_zmod_nnreal_lem_2 S h_step_13338 h_step_24116 h_step_5515 h_step_9941 h_step_30781]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => eq_of_nnreal_lem_421 fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (aux_eq_lem_10610 (aux_sym_10764 α i μ hμ) (h_step_7145 α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (aux_eq_lem_10610 (aux_sym_10764 α i μ hμ) (h_step_7145 α i μ hμ)).2.2.2
  have he : aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n e₂ Δ ∈ h_step_1218 :=
    h_step_26723.box _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_13338) _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_24116)
  have hf' : aux_sym_9833.Cone.aux_decl_413 S n f₂ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ ∈ h_step_1218 :=
    h_step_26723.box _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_5515) _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_9941)
  have h_step_20283 := aux_eq_lem_9005 h_step_26723 he hf' hG₂ hff hn hef
  have hmax : aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      aux_sym_9833.Cone.aux_decl_413 S n e₁ A ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₂ A := by
    rw [← aux_sym_9833.Cone.aux_eq_lem_7198 S h_step_13338 h_step_5515 aux_sym_9707]
    refine eq_of_zmod_nnreal_lem_75 S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (aux_eq_lem_10610 (aux_sym_10764 α m μ hμ) (h_step_7145 α m μ hμ)).1
  have aux_sym_2099 : aux_sym_9833.Cone.aux_decl_413 S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      aux_sym_9833.Cone.aux_decl_413 S n e₂ Δ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n f₁ Δ := by
    rw [← aux_sym_9833.Cone.aux_eq_lem_7198 S h_step_24116 h_step_9941 uD]
    refine eq_of_zmod_nnreal_lem_75 S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (aux_eq_lem_10610 (aux_sym_10764 α m μ hμ) (h_step_7145 α m μ hμ)).2.1
  rw [hq, aux_sym_10470, aux_sym_3593, h_step_20283, hmax, aux_sym_2099, ← h_step_26723.aux_lem_58 he hf' hG₂,
    ← h_step_26723.aux_lem_58 (h_step_26723.box _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_13338) _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_5515))
      (h_step_26723.box _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_24116) _ (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_9941)) hG₂,
    h_step_26723.aux_eq_lem_10110 (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_13338) (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_24116) (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_52679 h_step_5515)
      (mem_of_zmod_nnreal_lem_4 S h_step_26723 h_step_2450 h_step_9941)]

end aux_sym_10207.aux_sym_305.MeasurableMeasureNs39
