module

public import Proofs.Measure.MeasureTendstoEventually18
public import Proofs.Measure.MeasureMatrixDet27
import Proofs.Measure.MeasurableMeasureIntegrable94
import Proofs.Measure.MeasureIntegrableIntegralEq60
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {G : Type} [Group G]
def AuxNs458 {I : Type} (𝒰 : Ultrafilter I) {N : I → aux_sym_3844.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε
structure AuxStruct134 {I : Type} (𝒰 : Ultrafilter I) (N : I → aux_sym_3844.{0} K) (Ω : aux_sym_3844.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  aux_sym_4040 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  aux_sym_7061 : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  aux_sym_2229 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  aux_sym_2951 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).aux_sym_254 t) = (cls κ S).aux_sym_254 t
  aux_sym_3237 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  aux_sym_3656 : ∀ ι [Fintype ι] S, aux_sym_3844.aux_sym_6360 (cls ι S) = aux_sym_10758 𝒰 fun i => aux_sym_3844.aux_sym_6360 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  aux_sym_3316 : ∀ x, AuxNs458 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → aux_sym_3844.{0} K} {M Ω Ω' : aux_sym_3844.{0} K}
private theorem aux_lem_131 {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem aux_exists_lem_164 (𝒰 : Ultrafilter I) (N : I → aux_sym_3844.{0} K) (h : ∀ i, (N i).aux_sym_127 = 1) :
    ∃ Ω, Nonempty (AuxStruct134 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := aux_sym_3844.aux_lem_18631 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.aux_sym_205, fun ι _ => V.aux_surjective_lem_46, fun ι _ => V.aux_sym_4040,
    fun ι _ => V.aux_sym_7061, V.aux_sym_2229, V.aux_sym_2951, fun ι _ => V.aux_sym_3237, fun ι _ => V.aux_sym_3656, V.aux_decl_25,
    fun _ hx => (V.auxDef_7650 Unit).aux_sym_3316 hx⟩⟩⟩
namespace AuxStruct134
variable (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1)
theorem aux_eq_lem_16212 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.aux_sym_2229 (0 : Matrix ι ι K) fun _ => ⊤
private theorem aux_eq_lem_9335 : ∃ φ : (AuxStruct26.aux_decl_151 fun i => (N i).toAuxStruct26).Hom Ω.toAuxStruct26,
    ∀ ι [Fintype ι] S, φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (AuxStruct26.auxDef_8670 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (AuxStruct26.aux_eq_lem_2973 S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    try obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
  · simp only [← AuxStruct26.aux_eq_lem_9237, AuxStruct26.aux_eq_lem_2973]; exact U.aux_sym_7061 ι S T
  · simp only [← AuxStruct26.aux_eq_lem_10084, AuxStruct26.aux_eq_lem_2973]; exact U.aux_sym_4040 ι S T
  · simp only [← AuxStruct26.aux_eq_lem_5286, AuxStruct26.aux_eq_lem_2973]; exact U.aux_sym_3237 ι
  · simp only [← AuxStruct26.aux_eq_lem_5646, AuxStruct26.aux_eq_lem_2973]; exact U.aux_eq_lem_16212 ι
  · show U.cls _ (AuxStruct26.auxDef_8670 _) = (U.cls _ (AuxStruct26.auxDef_8670 _)).map t
    simpa only [← AuxStruct26.eq_of_matrix_lem_442, AuxStruct26.aux_eq_lem_2973] using U.aux_sym_2229 t S
  · show U.cls _ (AuxStruct26.auxDef_8670 _) = (U.cls _ (AuxStruct26.auxDef_8670 _)).aux_sym_254 t
    simpa only [← AuxStruct26.eq_of_matrix_lem_751, AuxStruct26.aux_eq_lem_2973] using U.aux_sym_2951 t S
include h in
theorem aux_eq_lem_11439 : ∃ V : aux_sym_3844.AuxNs398 𝒰 N Ω, (∀ ι [Fintype ι] S, V.aux_sym_205 S = U.cls ι S) ∧
    ∀ x, AuxNs458 𝒰 x → V.aux_decl_25 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.aux_eq_lem_9335
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = AuxStruct26.submoduleLinearMapComapDef_3 S := AuxStruct26.Sub.ext fun x => (hA x).trans AuxStruct26.aux_iff_lem_864.symm
    rw [hφ]; exact U.aux_sym_3656 ι S
  · refine aux_sym_6440.ext (funext fun t => ?_)
    rw [aux_sym_7861.AuxNs398.aux_sym_3316 _ hx, U.aux_sym_3316 x hx]
    simp only [aux_sym_3844.AuxNs398.aux_eq_lem_15061, aux_sym_3844.AuxNs398.aux_sym_205, hφ]
include U h
theorem aux_sym_127 : Ω.aux_sym_127 = 1 :=
  let ⟨V, _⟩ := U.aux_eq_lem_11439 h
  tendsto_nhds_unique V.tendsto_nhds_lem_223 (by simp only [h]; exact tendsto_const_nhds)
theorem tendsto_nhds_lem_260 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    Tendsto (fun i => aux_sym_6129 (x i) (y i)) 𝒰 (𝓝 (aux_sym_6129 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  rw [← hV x hx, ← hV y hy]; exact aux_sym_7861.AuxNs398.tendsto_nhds_lem_260 _ hx hy
theorem tendsto_nhds_lem_268 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  rw [← hV x hx, ← hV y hy]; exact aux_sym_7861.AuxNs398.tendsto_nhds_lem_268 _ hx hy
theorem tendsto_nhds_lem_186 {x} (hx : AuxNs458 𝒰 x) : Tendsto (fun i => (x i).aux_sym_181) 𝒰 (𝓝 (U.lim x).aux_sym_181) := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  rw [← hV x hx]; exact aux_sym_7861.AuxNs398.tendsto_nhds_lem_186 _ hx
theorem aux_eq_lem_11431 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  obtain ⟨hb, e⟩ := (V.auxDef_7650 Unit).aux_eq_lem_11431 hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem of_nnreal_lem_300 (t : ℝ≥0) {x} (hx : AuxNs458 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  obtain ⟨hs, e⟩ := (V.auxDef_7650 Unit).of_nnreal_lem_300 hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem eq_of_nnreal_lem_91 (A : ℝ≥0) {x} (hx : AuxNs458 𝒰 x) :
    U.lim (fun i => (x i).aux_decl_133 A) = (U.lim x).aux_decl_133 A := by
  obtain ⟨V, -, hV⟩ := U.aux_eq_lem_11439 h
  have hc : AuxNs458 𝒰 fun i => (x i).aux_decl_133 A :=
    AuxNs6010.AuxNs2532.aux_lem_33218 (.of_forall fun i => aux_sym_6440.of_nnreal_lem_371 _ A)
  rw [← hV x hx, ← hV _ hc]; exact aux_sym_7861.AuxNs398.eq_of_nnreal_lem_91 _ hx A
private theorem aux_eq_lem_14168 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, AuxNs458 𝒰 (x n)) (n : ℕ) :
    AuxNs458 𝒰 (fun i => auxDef_12919 (fun k => x k i) n) ∧
      U.lim (fun i => auxDef_12919 (fun k => x k i) n) = auxDef_12919 (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.aux_eq_lem_11439 h
  have aux_sym_7758 (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : AuxNs458 𝒰 y) : AuxNs458 𝒰 fun i => c • y i :=
    ((V.auxDef_7650 Unit).of_nnreal_lem_300 hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [auxDef_12919, aux_eq_lem_15348 _ _ ht]
    have ha := aux_sym_7758 (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := aux_sym_7758 (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.auxDef_7650 Unit).aux_eq_lem_11431 ha hb).1, ?_⟩
    rw [U.aux_eq_lem_11431 h ha hb, U.of_nnreal_lem_300 h _ ih.1, U.of_nnreal_lem_300 h _ (hx _), ih.2]
theorem aux_eq_lem_336 {x : ℕ → ∀ i, (N i).F} (hx : AuxNs458 𝒰 (x 0)) (he : ∀ i, AuxNs881 fun n => x n i)
    (hl : ∀ n i, (x n i).aux_decl_3 = (x 0 i).aux_decl_3) (aux_sym_7719 : AuxNs881 fun n => U.lim (x n)) :
    AuxNs458 𝒰 (fun i => aux_decl_19 fun n => x n i) ∧
      U.lim (fun i => aux_decl_19 fun n => x n i) = aux_decl_19 fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.aux_eq_lem_11439 h
  have hxn n : AuxNs458 𝒰 (x n) := aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), aux_sym_2804 (x 0 i) ^ 2 < B :=
    ⟨_, (((V.auxDef_7650 Unit).tendsto_nhds_lem_254 hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have aux_sym_3679 n : ∀ᶠ i in (𝒰 : Filter I),
      dist (aux_decl_19 fun k => x k i) (auxDef_12919 (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).dist_le_lem_311 n).trans ?_))
    gcongr
    exact (((he i).dist_eq_lem_56 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : AuxNs458 𝒰 fun i => aux_decl_19 fun k => x k i := aux_sym_6440.AuxNs2532.aux_lem_546 fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.aux_eq_lem_14168 h hxn n).1, (aux_sym_3679 n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) aux_sym_7719.tendsto_nhds_lem_8⟩
  rw [← (U.aux_eq_lem_14168 h hxn n).2, dist_comm]
  exact le_of_tendsto (U.tendsto_nhds_lem_268 h hT (U.aux_eq_lem_14168 h hxn n).1) (aux_sym_3679 n)
theorem aux_lem_23046 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, AuxStruct247 (Γ i) (N i)) :
    ∃ a : AuxStruct247 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.aux_eq_lem_11439 h
  obtain ⟨B, hB⟩ := V.aux_lem_23046 fun i => (⟨(b i).toAuxStruct247, (b i).aux_sym_6360⟩ : aux_sym_3844.AuxStruct247 (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.aux_sym_6360 (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.aux_surjective_lem_46 A
    simp only [hB]
    exact V.aux_eq_lem_16480 (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.aux_sym_205 T = (B.hom (π g)).app ι (V.aux_sym_205 S); rw [hB]
    exact V.aux_eq_lem_16480 ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem aux_eq_lem_3795 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, aux_sym_3844.AuxStruct334 M (N i)) :
    ∃ D : aux_sym_3844.AuxStruct334 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).aux_sym_8744 ι S) → D.aux_sym_8744 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).aux_sym_4638 x) →
        AuxNs458 𝒰 y ∧ D.aux_sym_4638 x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.aux_eq_lem_11439 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    aux_lem_131 s fun i hi => (d i hi).aux_sym_8744 ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.aux_sym_205 X = V.aux_sym_205 Y := fun e => V.aux_eq_lem_16480 (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.aux_sym_205 X ≤ V.aux_sym_205 Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.aux_lem_19382 inf_le_right)
  let D : aux_sym_3844.AuxStruct334 M Ω := ⟨fun ι _ => ⟨fun A => V.aux_sym_205 (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).aux_sym_8744 ι).mono e⟩,
    fun ι _ A => by
      show aux_sym_3844.aux_sym_6360 (V.aux_sym_205 _) = _
      rw [V.aux_sym_3656, aux_eq_lem_694 (g := fun _ => aux_sym_3844.aux_sym_6360 A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg aux_sym_3844.aux_sym_6360 (hF _ _ _ _ hi)).trans ((d i hi).aux_sym_6370 ι A) :)), aux_eq_lem_10922],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).aux_sym_6579 ι).trans V.aux_sym_3237,
    fun t A => by
      show (V.aux_sym_205 _).map t ≤ V.aux_sym_205 _
      rw [← V.aux_sym_2229]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.aux_sym_205 _ ≤ (V.aux_sym_205 _).aux_sym_254 t
      rw [← V.aux_sym_2951]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.aux_sym_205 _ = (V.aux_sym_205 _).aux_sym_6126 (V.aux_sym_205 _)
      rw [← V.aux_eq_lem_14950]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).aux_sym_8088]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : AuxNs458 𝒰 y := aux_sym_6440.AuxNs2532.of_measure_eventually_lem (μ := x.aux_decl_3)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ aux_eq_lem_8936 _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_7861.AuxNs398.aux_sym_3316 _ ht, (D.aux_sym_4638 x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem aux_lem_83 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toAuxStruct26.Hom (N i).toAuxStruct26)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N i) ((φ i hi).app ι S) = aux_sym_3844.aux_sym_6360 S) :
    ∃ Φ : M.toAuxStruct26.Hom Ω.toAuxStruct26, ∀ ι [Fintype ι] (S : M.Sub ι),
      aux_sym_3844.aux_sym_6360 (M := Ω) (Φ.app ι S) = aux_sym_3844.aux_sym_6360 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.aux_eq_lem_11439 h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    aux_lem_131 s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.aux_eq_lem_16480 (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.aux_sym_7061 ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.aux_sym_4040 ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.aux_sym_3237 ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.aux_eq_lem_16212 ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).aux_sym_2216 t A).trans (U.aux_sym_2229 t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).matrix_fld_24 t A).trans (U.aux_sym_2951 t _)⟩,
    fun ι _ S => ⟨(U.aux_sym_3656 ι _).trans ((aux_eq_lem_694 (g := fun _ => aux_sym_3844.aux_sym_6360 S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg aux_sym_3844.aux_sym_6360 (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (aux_eq_lem_10922 _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem aux_eq_lem_14121 (U' : AuxStruct134 𝒰 N' Ω') (d : ∀ i, aux_sym_3844.AuxStruct334 (N i) (N' i)) (D : aux_sym_3844.AuxStruct334 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.cls ι S) = U'.cls ι fun i => (d i).aux_sym_8744 ι (S i))
    {x} (hx : AuxNs458 𝒰 x) :
    D.aux_sym_4638 (U.lim x) = U'.lim fun i => (d i).aux_sym_4638 (x i) := by
  obtain ⟨V, hV, hl⟩ := U.aux_eq_lem_11439 h
  obtain ⟨V', hV', hl'⟩ := U'.aux_eq_lem_11439 fun i => (aux_eq_lem_13353 (d i)).trans (h i)
  have hy : AuxNs458 𝒰 fun i => (d i).aux_sym_4638 (x i) := aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall fun i => aux_eq_lem_8936 _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.aux_eq_lem_14121 V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem aux_eq_lem_14976 (U' : AuxStruct134 𝒰 N' Ω') (d : ∀ i, aux_sym_3844.AuxStruct334 (N i) (N' i)) :
    ∃ D : aux_sym_3844.AuxStruct334 Ω Ω',
      (∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.cls ι S) = U'.cls ι fun i => (d i).aux_sym_8744 ι (S i)) ∧
      ∀ x, AuxNs458 𝒰 x → D.aux_sym_4638 (U.lim x) = U'.lim fun i => (d i).aux_sym_4638 (x i) := by
  obtain ⟨V, hV, -⟩ := U.aux_eq_lem_11439 h
  obtain ⟨V', hV', -⟩ := U'.aux_eq_lem_11439 fun i => (aux_eq_lem_13353 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.aux_eq_lem_3795 V' d
  have hD' : ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.cls ι S) = U'.cls ι fun i => (d i).aux_sym_8744 ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.aux_eq_lem_14121 h U' d D hD' hx⟩
end AuxStruct134
theorem AuxNs458.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).aux_sym_127 = 1) (hx : AuxNs458 𝒰 x)
    (hy : AuxNs458 𝒰 y) :
    AuxNs458 𝒰 fun i => x i ⊞₂ y i := AuxNs6010.AuxNs2532.box hx hy
theorem AuxNs458.const (x : M.F) : AuxNs458 𝒰 (N := fun _ => M) fun _ => x :=
  aux_sym_6440.AuxNs2532.of_measure_eventually_lem (.of_forall fun _ => rfl)
theorem AuxNs458.aux_lem_19640 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : AuxNs458 𝒰 x)
    (h : ∀ i, (y i).aux_decl_3 = (x i).aux_decl_3) :
    AuxNs458 𝒰 y := aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall h)

structure AuxNs2619 (𝒰 : Ultrafilter I) (S T : AuxNs3481 K G) extends Ext S T where
  U : AuxStruct134 𝒰 (fun _ => S.src.M) T.src.M
  U' : AuxStruct134 𝒰 (fun _ => S.tgt.M) T.tgt.M
  fld_1157 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  fld_2560 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  aux_sym_8744 : ∀ ι [Fintype ι] A, T.d.aux_sym_8744 ι (U.cls ι A) = U'.cls ι fun n => S.d.aux_sym_8744 ι (A n)
private theorem aux_eq_lem_770 {O : AuxNs12 K G} {b : AuxStruct247 G Ω} (U : AuxStruct134 𝒰 (fun _ => O.M) Ω) (i : AuxNs651 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.aux_sym_4638 x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.aux_eq_lem_11439 fun _ => O.one
  refine .trans ?_ ((V.aux_eq_lem_12887 (fun _ => (AuxNs651.aux_sym_169 O.a).aux_sym_10573.toAuxStruct334) x).trans
    (hl _ (.const x)))
  exact aux_sym_6440.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem aux_eq_lem_3559 (𝒰 : Ultrafilter I) (O : AuxNs12 K G) :
    ∃ (P : AuxNs12 K G) (U : AuxStruct134 𝒰 (fun _ => O.M) P.M) (i : AuxNs651 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_164 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.aux_lem_23046 (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.aux_lem_83 (fun _ => O.one) Set.univ univ_mem (fun _ _ => (AuxNs651.aux_sym_169 O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.aux_sym_127 fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem aux_exists_lem_128 (𝒰 : Ultrafilter I) (S : AuxNs3481 K G) : ∃ T, Nonempty (AuxNs2619 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := aux_eq_lem_3559 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := aux_eq_lem_3559 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.aux_eq_lem_14976 (fun _ => S.src.one) U' fun _ => S.d.toAuxStruct334
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.aux_sym_2144 g ι (B n))
  · rw [aux_eq_lem_770 U i hi, aux_eq_lem_770 U' i' hi']
    exact hl _ (.const x)
namespace AuxNs2619
variable {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T)
theorem aux_eq_lem_9457 (x) : E.i.aux_sym_4638 x = E.U.lim fun _ => x :=
  aux_eq_lem_770 E.U E.i E.fld_1157 x
theorem aux_eq_lem_2926 (x) : E.i'.aux_sym_4638 x = E.U'.lim fun _ => x :=
  aux_eq_lem_770 E.U' E.i' E.fld_2560 x
theorem aux_eq_lem_13758 (g) {x} (hx : AuxNs458 𝒰 x) :
    T.src.a.aux_sym_4638 g (E.U.lim x) = E.U.lim fun n => S.src.a.aux_sym_4638 g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.aux_eq_lem_11439 fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.aux_sym_4638 g (x n)) (hx.aux_lem_19640 fun n => aux_sym_3844.aux_eq_lem_3425 _ _ (x n))]
  exact V.aux_eq_lem_13758 (b := ⟨T.src.a.toAuxStruct247, T.src.a.aux_sym_6360⟩) (fun _ => S.src.a.aux_sym_6360 g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem aux_eq_lem_6384 {x} (hx : AuxNs458 𝒰 x) : T.d.aux_sym_4638 (E.U.lim x) = E.U'.lim fun n => S.d.aux_sym_4638 (x n) :=
  E.U.aux_eq_lem_14121 (fun _ => S.src.one) E.U' (fun _ => S.d.toAuxStruct334) T.d.toAuxStruct334 E.aux_sym_8744 hx
end AuxNs2619

end aux_sym_4249.aux_sym_1256
