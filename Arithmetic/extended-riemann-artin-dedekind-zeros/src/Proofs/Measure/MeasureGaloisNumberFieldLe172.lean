module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberField45
public import Proofs.Measure.MeasureGaloisNumberFieldLe11
public import Proofs.Measure.MeasureGaloisNumberField46
public import Proofs.Measure.MeasureGaloisNumberFieldLe241
public import Proofs.Measure.MeasureGaloisNumberFieldLe155
public import Proofs.Measure.MeasureGaloisNumberFieldLe247
public import Proofs.Measure.MeasureZmodDistLe25
public import Proofs.Measure.MeasureGaloisNumberFieldEq86
public import Proofs.Measure.MeasureGaloisNumberFieldLe35
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero38
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Metric.ZmodDistLogLe8
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureGaloisNumberFieldLe65
public import Proofs.Measure.MeasureGaloisNumberFieldLe41
public import Proofs.Measure.MeasureGaloisNumberFieldLe121
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.ZMod.ZmodLogSqrtLe
public import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field MeasureGaloisNs34

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2430 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r₀ : ℕ) (v : AuxNs4072 L) (f : AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) → (∀ τ j μ, E.aux_sym_8338 v τ j μ ≤ E.aux_sym_205 f τ j μ) →
      (∀ V, E.algHomFinsetSumDef_4 f V ≤ r₀) → E.AuxNs2658 m r₀ (E.Z ^ k)⁻¹ (E.aux_sym_8338 v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := aux_le_lem_16 (L := L) k
  obtain ⟨c₂, hS⟩ := AuxNs3630.dist_le_lem_197 hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := aux_le_lem_4202 (L := L) (k₁ + 3)
  obtain ⟨h_step_17870, hC⟩ := aux_le_lem_10346 hH k₄
  obtain ⟨c₆, aux_sym_1012⟩ := AuxNs6805.aux_lem_21933 (L := L)
  refine ⟨c₁ + c₂ + c₄ + h_step_17870 + c₆, fun E hE m r₀ v f hm1 h_step_38147 hmn hr hf aux_sym_6589 hvf aux_sym_1270 => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have h_step_52626 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos h_step_1054 3; linarith
  have aux_sym_11019 : ∀ V, E.AuxNs2658 m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.aux_sym_8338 (E.algHomDef_92 v V)) := by
    intro V
    have aux_sym_7610 : ∀ τ j, AuxNs3630.algHomDef_63 E f V τ j ≤ m := fun τ j => (le_of_alg_hom_finset_lem_3 E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.aux_sym_7328 ≤ j → AuxNs3630.algHomDef_63 E f V τ j = 0 := fun τ j hj => eq_zero_of_alg_hom_finset_lem_3 E f {V} τ hj
    have h_step_25190 : (E.aux_sym_134 (AuxNs3630.algHomDef_63 E f V) : ℝ) ≤ E.Z ^ 3 :=
      (AuxNs3630.aux_le_lem_8173 E h_step_38147 aux_sym_7610).trans h_step_52626
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 h_step_38147 hmn h_step_25190 (AuxNs3630.aux_lem_3766 E aux_sym_7610 hc0)
    have hr' : E.AuxNs2658 m r₀ (E.Z ^ k₄)⁻¹ (E.aux_sym_205 (AuxNs3630.algHomDef_63 E f V)) :=
      hch.mono le_rfl (by rw [AuxNs3630.eq_of_alg_hom_lem_16]; exact aux_sym_1270 V) le_rfl
    have hon : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_92 v V)) := by
      rw [← AuxNs3630.eq_of_alg_hom_lem_198]
      exact AuxNs3630.of_alg_hom_finset_lem_7 E aux_sym_6589 _
    have hle : ∀ τ j μ, E.aux_sym_8338 (E.algHomDef_92 v V) τ j μ ≤ E.aux_sym_205 (AuxNs3630.algHomDef_63 E f V) τ j μ := by
      intro τ j μ
      rw [← AuxNs3630.eq_of_alg_hom_lem_198]
      exact AuxNs3630.le_of_alg_hom_finset_lem E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 h_step_38147 hmn hon (AuxNs3630.aux_sym_7704 E aux_sym_7610) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.aux_sym_8338 v) hm1 h_step_38147 hmn aux_sym_6589 hr ?_
  intro h_step_52402 X H h_step_17395
  obtain ⟨hX, -, -⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 X H) from h_step_17395)
  have hX' := AuxNs3630.aux_lem_31301 E hr X H h_step_17395
  have htf : (E.aux_sym_134 f : ℝ) ≤ E.Z ^ 3 := (AuxNs3630.aux_le_lem_8173 E h_step_38147 hf).trans h_step_52626
  have hSt := AuxNs3630.aux_lem_20539 E htf h_step_52402.1
  have h_step_12497 := aux_sym_1012 E (hE.mono (by omega)) m (E.aux_sym_134 f) E.top hm1 h_step_38147 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 h_step_38147 hmn hf aux_sym_6589 hvf h_step_12497 hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.aux_decl_914 r₀ X H) hm1 h_step_38147 hmn hf aux_sym_6589 hvf h_step_12497 hSt hX'
  have hres := AuxNs3630.aux_eq_lem_15798 E hr X H
  have h3 : dist (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top X)
      (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top (E.aux_decl_914 r₀ X H)) ≤
        E.auxDef_252.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (aux_sym_10207.AuxNs4150.dist_sum_le_of_finset_lem_3 _ _ _).trans ?_
    calc ∑ V ∈ E.auxDef_252, dist (E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top X)
          (E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top (E.aux_decl_914 r₀ X H))
        ≤ ∑ _V ∈ E.auxDef_252, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => aux_sym_11019 V E.top E.top X (E.aux_decl_914 r₀ X H) h_step_52402 h_step_52402 hX hX' ?_
          rw [aux_sym_1069.aux_eq_zero_lem_86 (fun o ho => ho (by rw [hres]))]
          have := E.sc.aux_sym_3445
          positivity
      _ = E.auxDef_252.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := AuxNs3630.card_le_lem_215 E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have h_step_55365 : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.auxDef_252.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ h_step_55365]
    have hZ2 : 2 + (E.auxDef_252.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.aux_sym_74 (E.aux_sym_8338 v) E.top X) (E.aux_sym_74 (E.aux_sym_8338 v) E.top (E.aux_decl_914 r₀ X H))
      ≤ dist (E.aux_sym_74 (E.aux_sym_8338 v) E.top X) (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top X) +
          dist (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top X)
            (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top (E.aux_decl_914 r₀ X H)) +
          dist (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) E.top (E.aux_decl_914 r₀ X H))
            (E.aux_sym_74 (E.aux_sym_8338 v) E.top (E.aux_decl_914 r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.auxDef_252.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.aux_sym_74 (E.aux_sym_8338 v) E.top (E.aux_decl_914 r₀ X H))]
        gcongr
    _ = (2 + (E.auxDef_252.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem card_le_lem_38 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : AuxNs2220 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
      ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.algHomFinsetSumDef_4 f V ≤ r₀) → (∀ V, E.algHomFinsetSumDef_4 f' V ≤ r₀) →
      (∀ i, aux_sym_7570 E.w E.sc m (q i)) → (∀ i, E.AuxNs421 m r₀ (q i)) → E.auxDef_4480 X →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := dist_card_le_lem_8 (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := aux_le_lem_2430 hH k₂
  obtain ⟨c₃, hO⟩ := aux_sym_8686 hH κ (k + κ + 4)
  obtain ⟨c₄, h_step_51950⟩ := AuxNs3630.aux_lem_232 (L := L)
  obtain ⟨h_step_17870, aux_sym_1012⟩ := AuxNs6805.aux_lem_21933 (L := L)
  obtain ⟨c₆, hN⟩ := card_le_lem_256 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 h_step_38147 hmn hf hf' hap h_step_25190 aux_sym_1270 hts'
    hadm h_step_51285 hX => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_26779 : ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_step_25190
  set r₁ := min r₀ (E.aux_sym_134 f + E.aux_sym_134 f') with h_step_44984
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_step_26779
  have h_step_21116 : ∀ i, E.AuxNs421 m r₁ (q i) := fun i => aux_lem_5883 E (h_step_51285 i) (min_le_left _ _)
  have h_step_54774 : ∀ V, E.algHomFinsetSumDef_4 f V ≤ r₁ := fun V =>
    le_min (aux_sym_1270 V) ((le_of_alg_hom_lem_4 E f V).trans (Nat.le_add_right _ _))
  have h_step_39068 : ∀ V, E.algHomFinsetSumDef_4 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((le_of_alg_hom_lem_4 E f' V).trans (Nat.le_add_left _ _))
  have h_step_31698 : ∀ g : AuxNs2220 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.algHomFinsetSumDef_4 g V ≤ r₁) →
      E.AuxNs2658 m r₁ (E.Z ^ k₂)⁻¹ (E.aux_sym_205 g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (aux_sym_2517 g) g hm1 h_step_38147 hmn hr₁ hg
      (by rw [aux_eq_lem_3587]; exact AuxNs3630.aux_sym_7704 E hg) (by rw [aux_eq_lem_3587]; exact fun _ _ _ => le_rfl) hgs
    rwa [aux_eq_lem_3587] at h
  obtain ⟨aux_sym_2741, hXs, h_step_30175⟩ := h_step_51950 E (hE.mono (by omega)) m r₁ q X hr₁ h_step_21116 hX
  have h_step_33693 : ∀ i, AuxNs2909 (X i) := (aux_iff_lem_1763.1 hX).1
  have h_step_51202 : ∀ i, AuxNs2909 (aux_sym_2741 i) := (aux_iff_lem_1763.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (h_step_51285 i).1.trans (aux_le_lem_4979 E (h_step_51285 i))
  have h_step_36813 : ∀ i : ι, E.AuxNs421 m r₁ E.top := fun i => AuxNs3630.aux_lem_20539 E hr₁ (hY i)
  have h_step_39921 : ∀ i : ι, E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') E.top := fun i => AuxNs3630.aux_lem_20539 E h_step_26779 (hY i)
  have h_step_3440 : ∀ i : ι, aux_sym_7570 E.w E.sc m E.top := fun i =>
    aux_sym_1012 E (hE.mono (by omega)) m r₁ E.top hm1 h_step_38147 hmn hr₁ (h_step_36813 i)
  have hpr : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r₁ (X i) o ≠ E.aux_sym_81 r₁ (aux_sym_2741 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.aux_sym_3445
    refine le_trans (le_of_eq ?_) ((h_step_30175 i).trans (by linarith))
    exact aux_sym_1069.aux_eq_lem_4678 fun o => ne_comm
  have aux_sym_4717 : ∀ g : AuxNs2220 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.algHomFinsetSumDef_4 g V ≤ r₁) →
      dist (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 g) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => E.aux_sym_205 g) (fun _ => E.top) aux_sym_2741)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.aux_sym_205 g) q (fun _ => E.top) X aux_sym_2741 hι
      (fun i => ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E hg, h_step_3440 i⟩) (fun _ => h_step_31698 g hg hgs) h_step_21116 h_step_36813 hX hXs hpr
  have aux_sym_1538 := aux_sym_4717 f hf h_step_54774
  have aux_sym_5488 := aux_sym_4717 f' hf' h_step_39068
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) aux_sym_2741 hι hm1 h_step_38147 hmn hf hf' hap h_step_25190 h_step_3440 h_step_39921 hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.aux_sym_205 f) q X
    (fun i => ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E hf, hadm i⟩) h_step_33693
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.aux_sym_205 f') (fun _ => E.top) aux_sym_2741
    (fun i => ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E hf', h_step_3440 i⟩) h_step_51202
  exact le_of_dist_lem_28 E hι _ _ _ _ aux_sym_1538 aux_sym_5488 hn1 hn2 ho

theorem matrix_card_le_lem_15 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : AuxNs2220 L) (a c : Option μ → aux_sym_4209 L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), G = 1 ∨ G = matrixOptionDef_8 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.algHomDef_125 f f' →
      ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.algHomFinsetSumDef_4 f V ≤ r₀) → (∀ V, E.algHomFinsetSumDef_4 f' V ≤ r₀) →
      (∀ i, E.AuxNs2627 m (a i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.aux_sym_205 f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.aux_sym_205 f' τ j μ') →
      (∀ i, E.AuxNs421 m r₀ (q i)) → (∀ i, E.AuxNs421 m r₀ (q' i)) → E.auxDef_4480 X → E.auxDef_4480 W →
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 r₀ (W i) ω ≠ E.matrixSumDef_18 G r₀ X i ω) ≤ E.sc.τ / 16) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := dist_card_le_lem_8 (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, h_step_36575⟩ := aux_le_lem_4202 (L := L) k₂
  obtain ⟨c₃, hR⟩ := aux_le_lem_2430 hH k₃
  obtain ⟨c₄, hO⟩ := matrix_card_le_lem_12 hH κ (k + κ + 4)
  obtain ⟨h_step_17870, h_step_51950⟩ := AuxNs3630.aux_lem_232 (L := L)
  obtain ⟨c₆, aux_sym_1012⟩ := AuxNs6805.aux_lem_21933 (L := L)
  obtain ⟨h_step_6337, hN⟩ := card_le_lem_256 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆ + h_step_6337, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 h_step_38147 hmn hf hf'
    hap h_step_25190 aux_sym_1270 hts' hFa hFc hale hcle h_step_51285 h_step_41836 hX hW hres => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_26779 : ((E.aux_sym_134 f + E.aux_sym_134 f' : ℕ) : ℝ) ≤ E.Z ^ 3 := h_step_25190
  set r₁ := min r₀ (E.aux_sym_134 f + E.aux_sym_134 f') with h_step_44984
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) h_step_26779
  have h_step_21116 : ∀ i, E.AuxNs421 m r₁ (q i) := fun i => aux_lem_5883 E (h_step_51285 i) (min_le_left _ _)
  have h_step_8425 : ∀ i, E.AuxNs421 m r₁ (q' i) := fun i => aux_lem_5883 E (h_step_41836 i) (min_le_left _ _)
  have h_step_54774 : ∀ V, E.algHomFinsetSumDef_4 f V ≤ r₁ := fun V =>
    le_min (aux_sym_1270 V) ((le_of_alg_hom_lem_4 E f V).trans (Nat.le_add_right _ _))
  have h_step_39068 : ∀ V, E.algHomFinsetSumDef_4 f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((le_of_alg_hom_lem_4 E f' V).trans (Nat.le_add_left _ _))
  have h_step_31698 : ∀ g : AuxNs2220 L, (∀ τ j, g τ j ≤ m) → (∀ V, E.algHomFinsetSumDef_4 g V ≤ r₁) →
      ∀ b : aux_sym_4209 L, aux_sym_4209.aux_sym_7508 E.g m b → (∀ τ j μ', b τ j μ' ≤ E.aux_sym_205 g τ j μ') → E.AuxNs2658 m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (aux_sym_2517 g) g hm1 h_step_38147 hmn hr₁ hg
      (by rw [aux_eq_lem_3587]; exact AuxNs3630.aux_sym_7704 E hg) (by rw [aux_eq_lem_3587]; exact fun _ _ _ => le_rfl) hgs
    rw [aux_eq_lem_3587] at h
    exact h_step_36575 E (hE.mono (by omega)) m r₁ b (E.aux_sym_205 g) hm1 h_step_38147 hmn hb (AuxNs3630.aux_sym_7704 E hg) hr₁ hbg h
  obtain ⟨aux_sym_2741, hXs, h_step_30175⟩ := h_step_51950 E (hE.mono (by omega)) m r₁ q X hr₁ h_step_21116 hX
  obtain ⟨hWs, h_step_34655⟩ := AuxNs3630.sum_le_of_matrix_option_lem E G aux_sym_2741 hG hXs
  set aux_sym_10804 : Option μ → aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun i ω => ∑ j, G i j • aux_sym_2741 j ω with h_step_14780
  have h_step_33693 : ∀ i, AuxNs2909 (X i) := (aux_iff_lem_1763.1 hX).1
  have h_step_45402 : ∀ i, AuxNs2909 (aux_sym_10804 i) := (aux_iff_lem_1763.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (h_step_51285 none).1.trans (aux_le_lem_4979 E (h_step_51285 none))
  have h_step_36813 : E.AuxNs421 m r₁ E.top := AuxNs3630.aux_lem_20539 E hr₁ hY
  have h_step_39921 : E.AuxNs421 m (E.aux_sym_134 f + E.aux_sym_134 f') E.top := AuxNs3630.aux_lem_20539 E h_step_26779 hY
  have h_step_3440 : aux_sym_7570 E.w E.sc m E.top := aux_sym_1012 E (hE.mono (by omega)) m r₁ E.top hm1 h_step_38147 hmn hr₁ h_step_36813
  have hτ := E.sc.aux_sym_3445
  have h_step_33117 : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r₁ (X i) o ≠ E.aux_sym_81 r₁ (aux_sym_2741 i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => ne_comm)) (h_step_30175 i)
  have h_step_49378 : ∀ i, aux_sym_297 (fun o => E.aux_sym_81 r₁ (W i) o ≠ E.aux_sym_81 r₁ (aux_sym_10804 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have aux_sym_8976 : aux_sym_297 (fun o => E.aux_sym_81 r₁ (W i) o ≠ E.matrixSumDef_18 G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 fun o ho h' =>
        ho (eq_of_matrix_lem_762 E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have h_step_47478 : aux_sym_297 (fun o => E.matrixSumDef_18 G r₁ X i o ≠ E.matrixSumDef_18 G r₁ aux_sym_2741 i o) ≤ E.sc.τ / 16 := by
      refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945 (B := fun o => E.aux_sym_81 r₁ (X i) o ≠ E.aux_sym_81 r₁ (aux_sym_2741 i) o)
        (C := fun o => E.aux_sym_81 r₁ (X none) o ≠ E.aux_sym_81 r₁ (aux_sym_2741 none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (eq_of_matrix_lem_760 E G r₁ X aux_sym_2741 i o fun j hj => ?_)
        rcases aux_sym_5894 hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [h_step_33117 i, h_step_33117 none]
    have hWr : ∀ o, E.aux_sym_81 r₁ (aux_sym_10804 i) o = E.matrixSumDef_18 G r₁ aux_sym_2741 i o := fun o => by rw [h_step_34655 r₁ hr₁ i]
    refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_2945
      (B := fun o => E.aux_sym_81 r₁ (W i) o ≠ E.matrixSumDef_18 G r₁ X i o)
      (C := fun o => E.matrixSumDef_18 G r₁ X i o ≠ E.matrixSumDef_18 G r₁ aux_sym_2741 i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have h_step_28228 : ∀ i, E.AuxNs2627 m (a i) E.top := fun i => ⟨hm1, hmn, h_step_38147, (hFa i).2.2.2.1, h_step_3440⟩
  have h_step_51962 : ∀ i, E.AuxNs2627 m (c i) E.top := fun i => ⟨hm1, hmn, h_step_38147, (hFc i).2.2.2.1, h_step_3440⟩
  have aux_sym_1538 := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X aux_sym_2741 hι hFa h_step_28228
    (fun i => h_step_31698 f hf h_step_54774 (a i) (hFa i).2.2.2.1 (hale i)) h_step_21116 (fun _ => h_step_36813) hX hXs
    (fun i => le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => Iff.rfl)) ((h_step_33117 i).trans (by linarith)))
  have aux_sym_5488 := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W aux_sym_10804 hι hFc h_step_51962
    (fun i => h_step_31698 f' hf' h_step_39068 (c i) (hFc i).2.2.2.1 (hcle i)) h_step_8425 (fun _ => h_step_36813) hW hWs h_step_49378
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) aux_sym_2741 aux_sym_10804 hG hι hm1 h_step_38147 hmn hf hf'
    hap h_step_25190 h_step_28228 h_step_51962 hale hcle (fun _ => h_step_39921) (fun _ => h_step_39921) hXs hWs (fun i => by
      rw [aux_sym_1069.aux_eq_zero_lem_86 fun o h' => h' (by rw [h_step_34655 _ h_step_26779 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa h_step_33693
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) aux_sym_10804 h_step_51962 h_step_45402
  exact le_of_dist_lem_28 E hι _ _ _ _ aux_sym_1538 aux_sym_5488 hn1 hn2 ho

theorem dist_sum_eq_zero_lem_2 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : AuxNs4072 L) (f : AuxNs2220 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) →
      (∀ τ j μ, E.aux_sym_8338 v τ j μ ≤ E.aux_sym_205 f τ j μ) → (∀ V, E.algHomFinsetSumDef_4 f V ≤ r₀) → aux_sym_7570 E.w E.sc m q →
      E.AuxNs421 m r₀ q → AuxNs2909 X → E.S.aux_sym_10069 n = 0 → dist n AuxNs423.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.auxDef_252, E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := AuxNs3630.dist_eq_zero_lem_5 (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := matrix_card_le_lem_15 hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 h_step_38147 hmn hr hf aux_sym_6589 hvf aux_sym_1270 hadm h_step_51285 hX hn hdn => ?_⟩
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have aux_sym_989 : E.S.b 0 n = 0 := by
    have h := E.S.aux_sym_195.aux_sym_1544 (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [aux_sym_6440.aux_eq_lem_6083, aux_sym_10020.nnreal_eq_zero_lem_2] at h
    simpa using h
  have h_step_52626 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos h_step_1054 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v A)) q X) n +
          E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v (insert V A))) q X) n := by
    intro A V hV
    have h_step_22816 : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_92 v V)) := by
      rw [← AuxNs3630.eq_of_alg_hom_lem_198]; exact AuxNs3630.of_alg_hom_finset_lem_7 E aux_sym_6589 _
    have h_step_24739 : ∀ τ j μ', E.aux_sym_8338 (E.algHomDef_92 v V) τ j μ' ≤ E.aux_sym_205 (AuxNs3630.algHomDef_63 E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← AuxNs3630.eq_of_alg_hom_lem_198]; exact AuxNs3630.le_of_alg_hom_finset_lem E hvf {V} τ j μ'
    have h_step_49608 : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v A) + E.aux_sym_8338 (E.algHomDef_92 v V)) := by
      rw [← AuxNs3630.eq_of_alg_hom_finset_lem_4 E v hV]; exact AuxNs3630.of_alg_hom_finset_lem_7 E aux_sym_6589 _
    rw [AuxNs3630.eq_of_alg_hom_finset_lem_4 E v hV]
    set a := E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v A)
    set b := E.aux_sym_8338 (E.algHomDef_92 v V)
    have h_step_30427 : aux_sym_4209.aux_sym_7508 E.g m a := AuxNs3630.of_alg_hom_finset_lem_7 E aux_sym_6589 A
    have h_step_39869 : aux_sym_4209.aux_sym_7508 E.g m b := h_step_22816
    have hFa : E.AuxNs2627 m a q := ⟨hm1, hmn, h_step_38147, h_step_30427, hadm⟩
    have h_step_9688 : E.AuxNs2627 m b q := ⟨hm1, hmn, h_step_38147, h_step_39869, hadm⟩
    have h_step_52638 : ∀ τ j, AuxNs3630.algHomFinsetDef_5 E f A τ j ≤ m := fun τ j => (le_of_alg_hom_finset_lem_3 E f A τ j).trans (hf τ j)
    have h_step_25696 : ∀ τ j, AuxNs3630.algHomDef_63 E f V τ j ≤ m := fun τ j => (le_of_alg_hom_finset_lem_3 E f {V} τ j).trans (hf τ j)
    have htA := AuxNs3630.aux_le_lem_8173 E h_step_38147 h_step_52638
    have htV := AuxNs3630.aux_le_lem_8173 E h_step_38147 h_step_25696
    have h_step_25190 : ((E.aux_sym_134 (AuxNs3630.algHomFinsetDef_5 E f A) + E.aux_sym_134 (AuxNs3630.algHomDef_63 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have h_step_35327 : ∀ W, E.algHomFinsetSumDef_4 (AuxNs3630.algHomFinsetDef_5 E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => le_of_alg_hom_finset_lem_3 E f A x.1 x.2) (aux_sym_1270 W)
    have h_step_3264 : ∀ W, E.algHomFinsetSumDef_4 (AuxNs3630.algHomDef_63 E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => le_of_alg_hom_finset_lem_3 E f {V} x.1 x.2) (aux_sym_1270 W)
    have aux_sym_5952 : E.auxDef_4480 (fun _ : Option Empty => X) := by
      let e : aux_sym_8728 E.w.D q ≃ (Option Empty → aux_sym_8728 E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact aux_sym_1069.aux_lem_17925 hX e
    have hs : ∀ c : aux_sym_4209 L, E.finsetDef_88 (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.aux_sym_3555 c q X := by
      intro c
      simp [finsetDef_88, aux_sym_4518]
    have h_step_32370 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (AuxNs3630.algHomFinsetDef_5 E f A) (AuxNs3630.algHomDef_63 E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 h_step_38147 hmn h_step_52638 h_step_25696 (AuxNs3630.of_alg_hom_finset_lem_5 E f f hV) h_step_25190 h_step_35327 h_step_3264 (fun _ => hFa) (fun _ => h_step_9688)
      (fun _ => AuxNs3630.le_of_alg_hom_finset_lem E hvf A)
      (fun _ => h_step_24739)
      (fun _ => h_step_51285) (fun _ => h_step_51285) aux_sym_5952 aux_sym_5952 (fun i => by
        rw [aux_sym_1069.aux_eq_zero_lem_86 fun ω h' => h' (option_eq_lem_21 E r₀ X i ω).symm]
        have := E.sc.aux_sym_3445
        positivity)
    rw [hs, hs] at h_step_32370
    have h_step_9445 := hG E (hE.mono (by omega)) m q a b X n hFa h_step_9688 hX
      (AuxNs3630.eq_zero_of_alg_hom_finset_lem E m v hV) h_step_32370 hn hdn
    have h_step_19624 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_30427⟩
    have h_step_23951 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b := ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_39869⟩
    have h_step_28583 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h_step_49608⟩
    have hd := aux_sym_10207.AuxNs205.dist_le_lem_327 E.ℛ (by omega) h_step_19624 h_step_23951 h_step_28583 hadm hX
    have hlip := aux_sym_9833.AuxNs1641.dist_le_lem_108 E.S.aux_sym_195 (E.ℛ.aux_sym_3555 (a + b) q X)
      (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) hn
    have h_step_46732 : dist (E.ℛ.aux_sym_3555 (a + b) q X).aux_sym_2728 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X).aux_sym_2728 ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (aux_sym_4249.aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _) hd
    have h_step_40595 : dist n AuxNs423.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n AuxNs423.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have h_step_41736 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := aux_le_lem_233 E k hcR hZT
    have h_step_42919 : |E.S.b (E.ℛ.aux_sym_3555 (a + b) q X) n - E.S.b (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) n| ≤
        dist (E.ℛ.aux_sym_3555 (a + b) q X).aux_sym_2728 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X).aux_sym_2728 * dist n AuxNs423.o := hlip
    have aux_sym_7560 : E.S.b (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X) n - δ ≤ E.S.b (E.ℛ.aux_sym_3555 (a + b) q X) n := by
      have h1 := (abs_le.1 h_step_42919).1
      have h2 : dist (E.ℛ.aux_sym_3555 (a + b) q X).aux_sym_2728 (E.ℛ.aux_sym_3555 a q X ⊞₂ E.ℛ.aux_sym_3555 b q X).aux_sym_2728 * dist n AuxNs423.o ≤ δ :=
        le_trans (mul_le_mul h_step_46732 h_step_40595 dist_nonneg (mul_nonneg E.sc.aux_sym_1729.le (by positivity))) h_step_41736
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.aux_sym_8338 (AuxNs3630.algHomFinsetDef_9 E v ∅) = 0 := by
        funext τ k μ
        simp [aux_sym_8338, AuxNs3630.algHomFinsetDef_9]
      rw [h0, E.ℛ.zero, aux_sym_989]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.auxDef_252
  rw [AuxNs3630.aux_eq_lem_12629] at hk
  have hfin : (E.auxDef_252.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := card_le_lem_124 E k h_step_10953
  linarith

end aux_sym_10207.AuxNs3964

end
