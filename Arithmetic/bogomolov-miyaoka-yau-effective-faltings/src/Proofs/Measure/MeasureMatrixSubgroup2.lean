module

public import Proofs.Measure.MeasureTendstoEventually9
public import Proofs.Measure.MeasureMatrixDet7
import Proofs.Measure.MeasureIntegrableIntegral19
import Proofs.Measure.MeasureIntegrableIntegral28
import Proofs.Measure.MeasureIntegrableIntegralDefs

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
  aux_sym_2229 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  aux_sym_2951 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).aux_sym_254 t) = (cls κ S).aux_sym_254 t
  aux_sym_3237 : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  aux_sym_3656 : ∀ ι [Fintype ι] S, aux_sym_3844.aux_sym_6360 (cls ι S) = aux_sym_10758 𝒰 fun i => aux_sym_3844.aux_sym_6360 (S i)
  lim : (∀ i, (N i).F) → Ω.F
  aux_sym_3316 : ∀ x, AuxNs458 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → aux_sym_3844.{0} K} {M Ω Ω' : aux_sym_3844.{0} K}
private theorem of_nnreal_lem_412 {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : AuxNs458 𝒰 x) : AuxNs458 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact AuxNs6010.AuxNs2532.aux_lem_33218 (.of_forall fun i => by rw [aux_sym_10020.zero_smul']; exact aux_sym_6440.aux_lem_2976)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [aux_sym_6440.eq_of_nnreal_lem_516 ht, aux_sym_10020.dist_eq_of_nnreal_lem, ← le_div_iff₀' pos]
private theorem aux_lem_131 {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem aux_exists_lem_164 (𝒰 : Ultrafilter I) (N : I → aux_sym_3844.{0} K) (h : ∀ i, (N i).aux_sym_127 = 1) :
    ∃ Ω, Nonempty (AuxStruct134 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := aux_sym_3844.aux_lem_18631 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.aux_sym_205
    surj _ _ := V.aux_surjective_lem_46
    aux_sym_4040 _ _ := V.aux_sym_4040
    aux_sym_7061 _ _ := V.aux_sym_7061
    aux_sym_2229 := V.aux_sym_2229
    aux_sym_2951 := V.aux_sym_2951
    aux_sym_3237 _ _ := V.aux_sym_3237
    aux_sym_3656 _ _ := V.aux_sym_3656
    lim := V.aux_decl_25
    aux_sym_3316 _ hx := (V.auxDef_7650 Unit).aux_sym_3316 hx }⟩⟩
namespace AuxStruct134
variable (U : AuxStruct134 𝒰 N Ω) (h : ∀ i, (N i).aux_sym_127 = 1)
theorem aux_eq_lem_16212 (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (by simp only [aux_sym_3844.aux_eq_lem_4150, U.aux_sym_3656, aux_sym_3844.aux_eq_zero_lem_1398, aux_eq_lem_10922, le_refl])
private theorem aux_eq_lem_9335 : ∃ φ : (AuxStruct26.aux_decl_151 fun i => (N i).toAuxStruct26).Hom Ω.toAuxStruct26,
    ∀ ι [Fintype ι] S, φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S) = U.cls ι S := by
  choose π hπ using fun i => AuxStruct26.aux_eq_lem_1444 (N := fun i => (N i).toAuxStruct26) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).aux_sym_1511 A B)).trans (U.aux_sym_7061 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).aux_eq_lem_2067 A B)).trans (U.aux_sym_4040 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).aux_eq_lem_15408)).trans (U.aux_sym_3237 ι)
  · exact (congrArg _ (funext fun i => (π i).aux_sym_7875)).trans (U.aux_eq_lem_16212 ι)
  · exact (congrArg _ (funext fun i => (π i).aux_sym_2216 t A)).trans (U.aux_sym_2229 t _)
  · exact (congrArg _ (funext fun i => (π i).matrix_fld_24 t A)).trans (U.aux_sym_2951 t _)
include h in
theorem aux_eq_lem_11439 : ∃ V : aux_sym_3844.AuxNs398 𝒰 N Ω, (∀ ι [Fintype ι] S, V.aux_sym_205 S = U.cls ι S) ∧
    ∀ x, AuxNs458 𝒰 x → V.aux_decl_25 x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.aux_eq_lem_9335
  let V : aux_sym_3844.AuxNs398 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨AuxStruct26.submoduleLinearMapComapDef_3 S, (hφ ι S).trans hS⟩
      fld_2093 ι _ S A hA := by
        rw [show A = AuxStruct26.submoduleLinearMapComapDef_3 S from AuxStruct26.Sub.ext fun x => (hA x).trans AuxStruct26.aux_iff_lem_864.symm, hφ, U.aux_sym_3656]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => aux_sym_6440.ext (funext fun t => ?_)⟩
  rw [U.aux_sym_3316 x hx, (V.auxDef_7650 Unit).aux_sym_3316 hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem aux_sym_127 : Ω.aux_sym_127 = 1 := by
  obtain ⟨V, -⟩ := U.aux_eq_lem_11439 h
  exact tendsto_nhds_unique V.tendsto_nhds_lem_223 (tendsto_const_nhds.congr fun i => (h i).symm)
theorem tendsto_nhds_lem_260 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    Tendsto (fun i => aux_sym_6129 (x i) (y i)) 𝒰 (𝓝 (aux_sym_6129 (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  rw [← lim x hx, ← lim y hy]
  exact (V.auxDef_7650 Unit).tendsto_nhds_lem_260 hx hy
theorem tendsto_nhds_lem_268 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  rw [← lim x hx, ← lim y hy]
  exact (V.auxDef_7650 Unit).tendsto_nhds_lem_268 hx hy
theorem tendsto_nhds_lem_186 {x} (hx : AuxNs458 𝒰 x) : Tendsto (fun i => (x i).aux_sym_181) 𝒰 (𝓝 (U.lim x).aux_sym_181) := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  rw [← lim x hx]
  exact (V.auxDef_7650 Unit).tendsto_nhds_lem_186 hx
theorem aux_eq_lem_11431 {x y} (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  obtain ⟨aux_sym_10867, e⟩ := (V.auxDef_7650 Unit).aux_eq_lem_11431 hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ aux_sym_10867]
theorem of_nnreal_lem_300 (t : ℝ≥0) {x} (hx : AuxNs458 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  obtain ⟨aux_sym_10867, e⟩ := (V.auxDef_7650 Unit).of_nnreal_lem_300 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ aux_sym_10867]
theorem eq_of_nnreal_lem_91 (A : ℝ≥0) {x} (hx : AuxNs458 𝒰 x) : U.lim (fun i => (x i).aux_decl_133 A) = (U.lim x).aux_decl_133 A := by
  obtain ⟨V, -, lim⟩ := U.aux_eq_lem_11439 h
  rw [← lim x hx, ← lim _ (AuxNs6010.AuxNs2532.aux_lem_33218 (.of_forall fun i => aux_sym_6440.of_nnreal_lem_371 (x i) A))]
  exact (V.auxDef_7650 Unit).eq_of_nnreal_lem_91 hx A
private theorem aux_eq_lem_14168 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, AuxNs458 𝒰 (x n)) (n : ℕ) :
    AuxNs458 𝒰 (fun i => auxDef_12919 (fun k => x k i) n) ∧
      U.lim (fun i => auxDef_12919 (fun k => x k i) n) = auxDef_12919 (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [auxDef_12919, aux_eq_lem_15348 _ _ ht]
    refine ⟨AuxNs6010.AuxNs2532.box (of_nnreal_lem_412 _ ih.1) (of_nnreal_lem_412 _ (hx _)), ?_⟩
    rw [U.aux_eq_lem_11431 h (of_nnreal_lem_412 _ ih.1) (of_nnreal_lem_412 _ (hx _)), U.of_nnreal_lem_300 h _ ih.1, U.of_nnreal_lem_300 h _ (hx _), ih.2]
theorem aux_eq_lem_336 {x : ℕ → ∀ i, (N i).F} (hx : AuxNs458 𝒰 (x 0)) (he : ∀ i, AuxNs881 fun n => x n i)
    (hl : ∀ n i, (x n i).aux_decl_3 = (x 0 i).aux_decl_3) (aux_sym_7719 : AuxNs881 fun n => U.lim (x n)) :
    AuxNs458 𝒰 (fun i => aux_decl_19 fun n => x n i) ∧ U.lim (fun i => aux_decl_19 fun n => x n i) = aux_decl_19 fun n => U.lim (x n) := by
  have mean := U.aux_eq_lem_14168 h fun n => aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.aux_eq_lem_11439 h
  obtain ⟨B, hB⟩ := (((V.auxDef_7650 Unit).tendsto_nhds_lem_254 hx).pow 2).isBoundedUnder_le
  have aux_sym_10202 : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (auxDef_12919 (fun k => x k i) n) (aux_decl_19 fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).dist_le_lem_311 n).trans ?_)
    gcongr
    linarith [(he i).dist_eq_lem_56 0, sq_nonneg (aux_sym_2804 (aux_decl_19 fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have aux_sym_10867 : AuxNs458 𝒰 fun i => aux_decl_19 fun n => x n i := aux_sym_6440.AuxNs2532.aux_lem_546 fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (aux_sym_10202 n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨aux_sym_10867, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) aux_sym_7719.tendsto_nhds_lem_8⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendsto_nhds_lem_268 h (mean n).1 aux_sym_10867) (aux_sym_10202 n)
theorem aux_lem_23046 (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, AuxStruct247 (Γ i) (N i)) :
    ∃ a : AuxStruct247 G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.aux_eq_lem_11439 h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.aux_lem_23046 (G := fun i => Γ i) fun i => ⟨(b i).toAuxStruct247, (b i).aux_sym_6360⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.aux_surjective_lem_46 S
    rw [hB, hB]
    exact V.aux_eq_lem_16480 (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.aux_sym_6360 (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.aux_eq_lem_16480 ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem aux_eq_lem_3795 (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, aux_sym_3844.AuxStruct334 M (N i)) :
    ∃ D : aux_sym_3844.AuxStruct334 M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).aux_sym_8744 ι S) → D.aux_sym_8744 ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).aux_sym_4638 x) →
        AuxNs458 𝒰 y ∧ D.aux_sym_4638 x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.aux_eq_lem_11439 h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.aux_sym_205 S ≤ V.aux_sym_205 T := fun e =>
    inf_eq_left.1 ((V.aux_sym_4040 _ _).symm.trans (V.aux_eq_lem_16480 (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.aux_sym_205 S = V.aux_sym_205 T := fun e =>
    V.aux_eq_lem_16480 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => aux_lem_131 s fun i hi => (d i hi).aux_sym_8744 ι A
  let D : aux_sym_3844.AuxStruct334 M Ω :=
    { aux_sym_8744 ι _ := ⟨fun A => V.aux_sym_205 (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).aux_sym_8744 ι).mono hAB⟩
      aux_sym_6370 ι _ A := (V.aux_sym_3656 _).trans ((aux_eq_lem_694 (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).aux_sym_6370])).trans (aux_eq_lem_10922 _))
      aux_sym_6579 ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).aux_sym_6579 ι)).trans V.aux_sym_3237
      map_le t A := (V.aux_sym_2229 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.aux_sym_2951 t _).le
      aux_sym_8088 A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).aux_sym_8088]).trans (V.aux_eq_lem_14950 _ _) }
  have aux_sym_8744 : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).aux_sym_8744 ι S) →
      D.aux_sym_8744 ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, aux_sym_8744, fun x y e => ?_⟩
  have aux_sym_10867 : AuxNs458 𝒰 y := aux_sym_6440.AuxNs2532.of_measure_eventually_lem (μ := x.aux_decl_3) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, aux_eq_lem_8936])
  refine ⟨aux_sym_10867, aux_sym_6440.ext (funext fun t => ?_)⟩
  rw [U.aux_sym_3316 y aux_sym_10867, (D.aux_sym_4638 x).left]
  exact biInf_congr fun r _ => aux_sym_8744 Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem aux_lem_83 (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toAuxStruct26.Hom (N i).toAuxStruct26)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N i) ((φ i hi).app ι S) = aux_sym_3844.aux_sym_6360 S) :
    ∃ Φ : M.toAuxStruct26.Hom Ω.toAuxStruct26, ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := Ω) (Φ.app ι S) = aux_sym_3844.aux_sym_6360 S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.aux_eq_lem_11439 h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.aux_sym_205 S = V.aux_sym_205 T := fun e =>
    V.aux_eq_lem_16480 (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => aux_lem_131 (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.aux_sym_205 (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, AuxStruct26.Hom.aux_sym_1511]).trans (V.aux_sym_7061 _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, AuxStruct26.Hom.aux_eq_lem_2067]).trans (V.aux_sym_4040 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).aux_eq_lem_15408).trans V.aux_sym_3237
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).aux_sym_7875).trans V.aux_eq_lem_16212
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).aux_sym_2216]).trans (V.aux_sym_2229 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).matrix_fld_24]).trans (V.aux_sym_2951 t _)
  · exact (V.aux_sym_3656 _).trans ((aux_eq_lem_694 (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (aux_eq_lem_10922 _))
private theorem aux_eq_lem_14121 (U' : AuxStruct134 𝒰 N' Ω') (d : ∀ i, aux_sym_3844.AuxStruct334 (N i) (N' i)) (D : aux_sym_3844.AuxStruct334 Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.cls ι S) = U'.cls ι fun i => (d i).aux_sym_8744 ι (S i)) {x} (hx : AuxNs458 𝒰 x) :
    D.aux_sym_4638 (U.lim x) = U'.lim fun i => (d i).aux_sym_4638 (x i) := by
  obtain ⟨V, cls, lim⟩ := U.aux_eq_lem_11439 h
  obtain ⟨V', cls', lim'⟩ := U'.aux_eq_lem_11439 fun i => (aux_eq_lem_13353 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall fun i => aux_eq_lem_8936 (d i) (x i)))]
  exact V.aux_eq_lem_14121 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem aux_eq_lem_14976 (U' : AuxStruct134 𝒰 N' Ω') (d : ∀ i, aux_sym_3844.AuxStruct334 (N i) (N' i)) :
    ∃ D : aux_sym_3844.AuxStruct334 Ω Ω', (∀ ι [Fintype ι] S, D.aux_sym_8744 ι (U.cls ι S) = U'.cls ι fun i => (d i).aux_sym_8744 ι (S i)) ∧
      ∀ x, AuxNs458 𝒰 x → D.aux_sym_4638 (U.lim x) = U'.lim fun i => (d i).aux_sym_4638 (x i) := by
  obtain ⟨V, cls, -⟩ := U.aux_eq_lem_11439 h
  obtain ⟨V', cls', -⟩ := U'.aux_eq_lem_11439 fun i => (aux_eq_lem_13353 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.aux_eq_lem_3795 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.aux_eq_lem_14121 h U' d D hD hx⟩
end AuxStruct134
theorem AuxNs458.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).aux_sym_127 = 1) (hx : AuxNs458 𝒰 x) (hy : AuxNs458 𝒰 y) :
    AuxNs458 𝒰 fun i => x i ⊞₂ y i := AuxNs6010.AuxNs2532.box hx hy
theorem AuxNs458.const (x : M.F) : AuxNs458 𝒰 (N := fun _ => M) fun _ => x :=
  aux_sym_6440.AuxNs2532.of_measure_eventually_lem (.of_forall fun _ => rfl)
theorem AuxNs458.aux_lem_19640 {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : AuxNs458 𝒰 x) (h : ∀ i, (y i).aux_decl_3 = (x i).aux_decl_3) :
    AuxNs458 𝒰 y := aux_sym_6440.AuxNs2532.aux_lem_19640 hx (.of_forall h)

structure AuxNs2619 (𝒰 : Ultrafilter I) (S T : AuxNs3481 K G) extends Ext S T where
  U : AuxStruct134 𝒰 (fun _ => S.src.M) T.src.M
  U' : AuxStruct134 𝒰 (fun _ => S.tgt.M) T.tgt.M
  fld_1157 : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  fld_2560 : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  aux_sym_8744 : ∀ ι [Fintype ι] A, T.d.aux_sym_8744 ι (U.cls ι A) = U'.cls ι fun n => S.d.aux_sym_8744 ι (A n)
private theorem aux_eq_lem_770 {O : AuxNs12 K G} {b : AuxStruct247 G Ω} (U : AuxStruct134 𝒰 (fun _ => O.M) Ω) (i : AuxNs651 O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.aux_sym_4638 x = U.lim fun _ => x := by
  refine aux_sym_6440.ext (funext fun t => ?_)
  rw [U.aux_sym_3316 _ (AuxNs458.const x), (i.aux_sym_4638 x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem aux_eq_lem_3559 (𝒰 : Ultrafilter I) (O : AuxNs12 K G) :
    ∃ (P : AuxNs12 K G) (U : AuxStruct134 𝒰 (fun _ => O.M) P.M) (i : AuxNs651 O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.aux_sym_127 = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := aux_exists_lem_164 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.aux_lem_23046 one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.aux_lem_83 one Set.univ univ_mem (fun _ _ => AuxStruct26.Hom.aux_decl_6 _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.aux_sym_127 one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem aux_exists_lem_128 (𝒰 : Ultrafilter I) (S : AuxNs3481 K G) : ∃ T, Nonempty (AuxNs2619 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := aux_eq_lem_3559 𝒰 S.src
  obtain ⟨P', U', i', aux_sym_731, act'⟩ := aux_eq_lem_3559 𝒰 S.tgt
  obtain ⟨D, aux_sym_8744, aux_sym_4638⟩ := U.aux_eq_lem_14976 (fun _ => S.src.one) U' fun _ => S.d.toAuxStruct334
  have aux_sym_2144 : ∀ g ι [Fintype ι] A, D.aux_sym_8744 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.aux_sym_8744 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', aux_sym_8744, S.d.aux_sym_2144]
  refine ⟨⟨P, P', ⟨D, aux_sym_2144⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, aux_sym_731, act, act', aux_sym_8744⟩⟩⟩
  rw [aux_eq_lem_770 U i diag, aux_eq_lem_770 U' i' aux_sym_731]
  exact aux_sym_4638 _ (AuxNs458.const x)
namespace AuxNs2619
variable {S T : AuxNs3481 K G} (E : AuxNs2619 𝒰 S T)
theorem aux_eq_lem_9457 (x) : E.i.aux_sym_4638 x = E.U.lim fun _ => x := aux_eq_lem_770 E.U E.i E.fld_1157 x
theorem aux_eq_lem_2926 (x) : E.i'.aux_sym_4638 x = E.U'.lim fun _ => x := aux_eq_lem_770 E.U' E.i' E.fld_2560 x
theorem aux_eq_lem_13758 (g) {x} (hx : AuxNs458 𝒰 x) : T.src.a.aux_sym_4638 g (E.U.lim x) = E.U.lim fun n => S.src.a.aux_sym_4638 g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.aux_eq_lem_11439 fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.aux_sym_4638 g (x n)) (hx.aux_lem_19640 fun n => aux_sym_3844.aux_eq_lem_3425 _ _ (x n))]
  exact V.aux_eq_lem_13758 (b := ⟨T.src.a.toAuxStruct247, T.src.a.aux_sym_6360⟩) (fun _ => S.src.a.aux_sym_6360 g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem aux_eq_lem_6384 {x} (hx : AuxNs458 𝒰 x) : T.d.aux_sym_4638 (E.U.lim x) = E.U'.lim fun n => S.d.aux_sym_4638 (x n) :=
  E.U.aux_eq_lem_14121 (fun _ => S.src.one) E.U' (fun _ => S.d.toAuxStruct334) T.d.toAuxStruct334 E.aux_sym_8744 hx
end AuxNs2619

end aux_sym_4249.aux_sym_1256
