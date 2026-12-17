import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6903

open aux_sym_5167.aux_sym_7962

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure AuxNs6674 (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem AuxNs6674.aux_eq_lem_23 (h : AuxNs6674 q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem AuxNs6674.i_union_eq_lem (h : AuxNs6674 q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.aux_eq_lem_23 i hb]

theorem AuxNs6674.aux_lem_29709 (h : AuxNs6674 q O σ) (i : ι) {O' : Set B}
    (h_step_27837 : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.aux_eq_lem_23 i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.aux_eq_lem_23 i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) h_step_27837
  rw [h.i_union_eq_lem]
  exact subset_iUnion (fun i => σ i '' O) i

theorem AuxNs6674.aux_lem_32715 (h : AuxNs6674 q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.aux_eq_lem_23 z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.aux_eq_lem_23 i hc, e', h.aux_eq_lem_23 j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.aux_lem_29709 i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.i_union_eq_lem]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.aux_eq_lem_23 z.2 z.1.2).symm

end Splitting


theorem of_mvpoly_eventually_lem {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} (hΔ : U.Δ ≠ 0)
    (h_step_54887 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (AuxStruct22 n))
      (σ : ι → AuxStruct22 n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.auxDef_2664 O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.aux_sym_124 ζ)) : U.mvpolyEvalDef_9 := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, h_step_54887, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, h_step_28739, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → AuxStruct22 n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ h_step_28739).1⟩
    have hτ (i : ι) {ζ : AuxStruct22 n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine AuxNs6674.aux_lem_32715 (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ h_step_28739
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.aux_sym_124 ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => h_step_54887 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, h_step_28739, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ h_step_28739).image_eq]
      exact finite_univ.image _

theorem aux_sym_4309 {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem aux_lem_23519 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : AuxStruct22 n)
    (aux_sym_6589 : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v aux_sym_6589

theorem aux_eq_lem_8858 {X : Type} (f : X → AuxStruct22 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : aux_sym_2191 B 1} {T : aux_sym_2191 Y 2}
  {q : Y → B}

theorem aux_eq_lem_9000 (hS : AuxNs4917 C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem mvpoly_eval_eq_lem_8 (x : B) (ζ : AuxStruct22 1) :
    MvPolynomial.eval ζ (mvpolyAevalDef_37 C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [mvpolyAevalDef_37]
  rw [aux_sym_4309]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem mvpoly_eval_eq_lem_14 (F : aux_sym_2191 Y 1) (N : ℕ) (ζ : AuxStruct22 N) :
    MvPolynomial.eval ζ (aux_decl_196 F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [aux_decl_196, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem mvpoly_eval_eq_lem_23 (N : ℕ) (ξ : AuxStruct22 (N + 1)) :
    MvPolynomial.eval ξ (mvpolyProdDef_15 C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [mvpolyProdDef_15, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem eval_eq_lem_47 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (c : ℂ) (v : AuxStruct22 n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [aux_sym_2191.slice]
  rw [aux_sym_4309]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem aux_sym_258 (l : AuxNs263) (hS : AuxNs4917 C T q) {aux_sym_7398 : Set (AuxStruct22 1)}
    {h_step_37554 : Fin C.aux_sym_377 → AuxStruct22 1 → B} (h_step_55888 : ∀ a, C.auxDef_2664 aux_sym_7398 (h_step_37554 a))
    (h_step_30018 : ∀ η ∈ aux_sym_7398, BijOn (fun a => h_step_37554 a η) univ (C.aux_sym_124 η)) {aux_sym_8139 : Set (AuxStruct22 2)}
    {τ : AuxStruct22 2 → Y} (hτ : T.auxDef_2664 aux_sym_8139 τ) {w : AuxStruct22 2} (hw : w ∈ aux_sym_8139)
    (hw0 : (fun _ => w 0) ∈ aux_sym_7398) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = h_step_37554 a (fun _ => v 0) := by
  obtain ⟨-, -, -, h_step_38903, -⟩ := l.aux_sym_8886 1 B C hS.1
  have hy := hτ.2.2 w hw
  have h_step_31961 : q (τ w) ∈ C.aux_sym_124 (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, aux_eq_lem_8858 C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (h_step_30018 _ hw0).surjOn h_step_31961
  refine ⟨a, ?_⟩
  have h1 := h_step_38903 aux_sym_7398 (h_step_37554 a) (h_step_55888 a) _ hw0
  have ha' : h_step_37554 a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have h_step_50906 : aux_sym_8139 ∈ 𝓝 w := hτ.1.mem_nhds hw
  have h_step_13612 : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt h_step_50906, Filter.mem_of_superset h_step_50906
      fun v aux_sym_6589 => (hτ.2.2 v aux_sym_6589).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp h_step_13612, Filter.mem_of_superset h_step_50906
      fun v aux_sym_6589 => (hS.2.2.2.1 _ (hτ.2.2 v aux_sym_6589).1).1⟩
  filter_upwards [hqc.eventually h1, h_step_50906] with v aux_sym_6589 h_step_43541
  rw [aux_eq_lem_8858 C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v h_step_43541).1).2, (hτ.2.2 v h_step_43541).2] at aux_sym_6589
  exact aux_sym_6589.symm

theorem continuous_lem_92 (N : ℕ) : Continuous fun ζ : AuxStruct22 (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem continuous_lem_46 {N : ℕ} (j : Fin N) : Continuous fun ζ : AuxStruct22 (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem aux_injective_lem_305 {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem aux_lem_5330 (l : AuxNs263) (hS : AuxNs4917 C T q) (N : ℕ) :
    (mvpolyProdDef_15 C T q N).mvpolyEvalDef_9 := by
  classical
  obtain ⟨h_step_12434, -, hCs, h_step_38903, -⟩ := l.aux_sym_8886 1 B C hS.1
  obtain ⟨h_step_18917, -, hTs, hTi, -⟩ := l.aux_sym_8886 2 Y T hS.2.1
  refine of_mvpoly_eventually_lem ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [mvpolyProdDef_15]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (aux_injective_lem_305 j)
        (by rw [h, map_zero]))
  · rw [mvpoly_eval_eq_lem_23]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [aux_eq_lem_8858 C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [aux_eq_lem_9000 hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (mvpolyProdDef_15 C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (h_step_12434.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (mvpolyProdDef_15 C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (h_step_18917.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [mvpoly_eval_eq_lem_23] at hξ
  have h_step_19889 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have h_step_28997 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨aux_sym_4416, h_step_2550, h_step_6266⟩ := aux_lem_23519 C.Δ _ h_step_19889
  obtain ⟨h_step_37554, h_step_55888, h_step_30018⟩ := hCs _ isOpen_ball (convex_ball _ _) h_step_6266
  choose h_step_16535 h_step_16153 h_step_8640 using fun j => aux_lem_23519 T.Δ _ (h_step_28997 j)
  choose h_step_48139 h_step_52940 h_step_6004 using fun j => hTs _ isOpen_ball (convex_ball _ _) (h_step_8640 j)
  choose A hA using fun j k => aux_sym_258 l hS h_step_55888 h_step_30018 (h_step_52940 j k) (mem_ball_self (h_step_16153 j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self h_step_2550)
  have aux_sym_398 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) aux_sym_4416 ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_step_16535 j) ∧
        ∀ k, q (h_step_48139 j k ![ζ 0, ζ j.succ]) = h_step_37554 (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) aux_sym_4416 :=
      (continuous_lem_92 N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_step_2550))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_step_16535 j) := fun j =>
      (continuous_lem_46 j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (h_step_16153 j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (h_step_48139 j k ![ζ 0, ζ j.succ]) = h_step_37554 (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((continuous_lem_46 j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, h_step_51658, hO, h_step_28739⟩ := _root_.mem_nhds_iff.mp aux_sym_398
  let σ : {x : Fin C.aux_sym_377 × (Fin N → Fin T.aux_sym_377) // ∀ j, A j (x.2 j) = x.1} →
      AuxStruct22 (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (h_step_37554 i.1.1 (fun _ => ζ 0), fun j => h_step_48139 j (i.1.2 j) ![ζ 0, ζ j.succ])
  have h_step_16355 : ∀ i, (mvpolyProdDef_15 C T q N).auxDef_2664 O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((h_step_55888 i.1.1).2.1.comp (continuous_lem_92 N).continuousOn fun ζ hζ => (h_step_51658 hζ).1).prodMk
        (continuousOn_pi.2 fun j => (h_step_52940 j (i.1.2 j)).2.1.comp (continuous_lem_46 j).continuousOn
          fun ζ hζ => ((h_step_51658 hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := h_step_51658 hζ
      refine ⟨⟨((h_step_55888 _).2.2 _ h0).1, fun j => ⟨((h_step_52940 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (h_step_48139 j (i.1.2 j) ![ζ 0, ζ j.succ]) = h_step_37554 i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have aux_sym_9176 : C.p (h_step_37554 i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((h_step_55888 _).2.2 _ h0).2
        have h_step_1243 : ∀ j, T.p (h_step_48139 j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((h_step_52940 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (h_step_37554 i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (h_step_48139 j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [aux_sym_9176, h_step_1243]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, h_step_28739, h_step_16355, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := h_step_51658 hζ
    have e1 := h_step_38903 _ _ (h_step_55888 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (h_step_52940 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(mvpolyProdDef_15 C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(mvpolyProdDef_15 C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have h_step_18726 : (fun _ : Fin 1 => (mvpolyProdDef_15 C T q N).p z 0) = C.p z.1 := (aux_eq_lem_8858 C.p z.1).symm
    have h_step_281 (j : Fin N) : ![(mvpolyProdDef_15 C T q N).p z 0, (mvpolyProdDef_15 C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [aux_eq_lem_9000 hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change h_step_37554 i.1.1 (fun _ => (mvpolyProdDef_15 C T q N).p z 0) = z.1
      rw [h_step_18726]
      exact h1
    · change h_step_48139 j (i.1.2 j) ![(mvpolyProdDef_15 C T q N).p z 0, (mvpolyProdDef_15 C T q N).p z j.succ] = z.2 j
      rw [h_step_281 j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := h_step_51658 hζ
    refine ⟨fun i _ => ((h_step_16355 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have aux_sym_10896 : i.1.1 = i'.1.1 :=
        (h_step_30018 _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have aux_sym_6527 : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (h_step_6004 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext aux_sym_10896 (funext aux_sym_6527))
    · have h_step_2415 : (mvpolyProdDef_15 C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [aux_eq_lem_8858 C.p z.1, ← h_step_2415]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [aux_eq_lem_9000 hS (hz.1.2 j).1, (hz.1.2 j).2, ← h_step_2415]
        rfl
      obtain ⟨a, -, ha⟩ := (h_step_30018 _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (h_step_6004 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (h_step_30018 _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem aux_lem_1294 (l : AuxNs263) (hS : AuxNs4917 C T q) {x : B} (hx : x ∈ C.Ω) :
    (mvpolyAevalDef_37 C T q x).mvpolyEvalDef_9 := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.aux_sym_8886 1 B C hS.1
  obtain ⟨h_step_18917, -, hTs, hTi, -⟩ := l.aux_sym_8886 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := aux_eq_lem_8858 C.p x
  refine of_mvpoly_eventually_lem (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [mvpoly_eval_eq_lem_8]
    have h := hS.2.1.2.1 y hy.1
    rw [aux_eq_lem_9000 hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (h_step_18917.mono fun y hy => hy.1)
  · rw [mvpoly_eval_eq_lem_8] at hη
    obtain ⟨aux_sym_4416, h_step_2550, h_step_6266⟩ := aux_lem_23519 C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨h_step_37554, h_step_55888, h_step_30018⟩ := hCs _ isOpen_ball (convex_ball _ _) h_step_6266
    obtain ⟨h_step_16535, h_step_16153, h_step_8640⟩ := aux_lem_23519 T.Δ ![C.p x 0, η 0] hη
    obtain ⟨h_step_48139, h_step_52940, h_step_6004⟩ := hTs _ isOpen_ball (convex_ball _ _) h_step_8640
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) aux_sym_4416 := mem_ball_self h_step_2550
    obtain ⟨a0, -, ha0⟩ := (h_step_30018 _ hc0).surjOn (show x ∈ C.aux_sym_124 (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      aux_sym_258 l hS h_step_55888 h_step_30018 (h_step_52940 k) (mem_ball_self h_step_16153) (by simpa using hc0)
    have hρ : Continuous fun ζ : AuxStruct22 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have aux_sym_398 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_step_16535 ∧
        ∀ k, q (h_step_48139 k ![C.p x 0, ζ 0]) = h_step_37554 (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_step_16535 :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_step_16153))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, h_step_51658, hO, h_step_16440⟩ := _root_.mem_nhds_iff.mp aux_sym_398
    have h_step_16355 : ∀ k : {k : Fin T.aux_sym_377 // A k = a0},
        (mvpolyAevalDef_37 C T q x).auxDef_2664 O (fun ζ => h_step_48139 k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (h_step_52940 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (h_step_51658 hζ).1, fun ζ hζ => ?_⟩
      have hm := (h_step_52940 k.1).2.2 _ (h_step_51658 hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(h_step_51658 hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (h_step_48139 k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.aux_sym_377 // A k = a0}, inferInstance, O, fun k ζ => h_step_48139 k.1 ![C.p x 0, ζ 0], hO,
      h_step_16440, h_step_16355, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (h_step_52940 k.1) _ (h_step_51658 hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := aux_eq_lem_9000 hS hy.1
        rwa [hy.2] at h
      show h_step_48139 k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((h_step_16355 k).2.2 ζ hζ).1, ((h_step_16355 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((h_step_6004 _ (h_step_51658 hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (mvpolyAevalDef_37 C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [aux_eq_lem_9000 hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (h_step_6004 _ (h_step_51658 hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have h_step_54914 : A k = a0 := (h_step_30018 _ hc0).injOn (mem_univ _) (mem_univ _)
        (((h_step_51658 hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, h_step_54914⟩, mem_univ _, hk⟩

theorem aux_lem_26728 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) (N : ℕ) :
    (aux_decl_196 F N).mvpolyEvalDef_9 := by
  classical
  obtain ⟨h_step_34296, -, hFs, hFi, -⟩ := l.aux_sym_8886 1 Y F hF
  refine of_mvpoly_eventually_lem ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [aux_decl_196]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [mvpoly_eval_eq_lem_14]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [aux_eq_lem_8858 F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (h_step_34296.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [mvpoly_eval_eq_lem_14] at hζ
    have h_step_44012 : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => aux_lem_23519 F.Δ _ (h_step_44012 j)
    choose h_step_32232 h_step_119 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : AuxStruct22 N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have aux_sym_398 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, h_step_51658, hO, h_step_46549⟩ := _root_.mem_nhds_iff.mp aux_sym_398
    have h_step_16355 : ∀ k : Fin N → Fin F.aux_sym_377,
        (aux_decl_196 F N).auxDef_2664 O (fun ζ' j => h_step_32232 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (h_step_119 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => h_step_51658 h j, fun ζ' h => ⟨fun j => ((h_step_119 j (k j)).2.2 _ (h_step_51658 h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (h_step_32232 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((h_step_119 j (k j)).2.2 _ (h_step_51658 h j)).2]
    refine ⟨Fin N → Fin F.aux_sym_377, inferInstance, O, fun k ζ' j => h_step_32232 j (k j) (fun _ => ζ' j), hO,
      h_step_46549, h_step_16355, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(aux_decl_196 F N).Ω] (fun j => h_step_32232 j (k j) (fun _ => ζ' j)),
          h_step_32232 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(aux_decl_196 F N).Ω] (fun j => h_step_32232 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (h_step_32232 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (h_step_119 j (k j)) _ (h_step_51658 h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show h_step_32232 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← aux_eq_lem_8858 F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (h_step_16355 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (h_step_51658 h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (aux_decl_196 F N).p y = ζ' := hy.2
      have h_step_52459 : ∀ j, y j ∈ F.aux_sym_124 (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [aux_eq_lem_8858 F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (h_step_51658 h j)).surjOn (h_step_52459 j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem measurable_sum_of_continuous_lem (l : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n}
    (hU : U.mvpolyEvalDef_9) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem iff_of_complex_lem_72 {N : ℕ} (t : ℂ) (ζ : AuxStruct22 N) (z : B × (Fin N → Y)) :
    z ∈ (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons t ζ) ↔
      z.1 ∈ C.aux_sym_124 (fun _ => t) ∧ z.2 ∈ (aux_decl_196 (mvpolyAevalDef_37 C T q z.1) N).aux_sym_124 ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h_step_54981 : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : AuxStruct22 (N + 1)) := h3
    rw [Fin.cons_inj] at h_step_54981
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [aux_eq_lem_8858 C.p z.1, h_step_54981.1]⟩, fun j => h2 j, h_step_54981.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : AuxStruct22 (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem sum_of_complex_ennreal_lem {N : ℕ} (t : ℂ) (ζ : AuxStruct22 N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons t ζ), G z =
      ∑' x : C.aux_sym_124 (fun _ => t), ∑' y : (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_124 ζ, G (x, y) := by
  let e : (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons t ζ) ≃
      Σ x : C.aux_sym_124 (fun _ => t), (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_124 ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((iff_of_complex_lem_72 t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((iff_of_complex_lem_72 t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (iff_of_complex_lem_72 t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.aux_sym_124 (fun _ => t), (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_124 ζ => G (w.1.1, w.2.1)))

theorem integral_sum_of_complex_lem_2 (l : AuxNs263) (hS : AuxNs4917 C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (mvpolyProdDef_15 C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons t ζ), G z =
      ∑' x : C.aux_sym_124 (fun _ => t), (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_127 fun y => G (x, y) := by
  have : Countable (C.aux_sym_124 fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.aux_sym_124 (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_124 ζ, G (x, y)) := fun x =>
    (measurable_sum_of_continuous_lem l (aux_lem_26728 l (aux_lem_1294 l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.aux_sym_124 (fun _ => t),
          ∑' y : (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_124 ζ, G (x, y) :=
        lintegral_congr fun ζ => sum_of_complex_ennreal_lem t ζ G
    _ = _ := lintegral_tsum hm


theorem of_continuous_ennreal_lem (l : AuxNs263) (hS : AuxNs4917 C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (mvpolyProdDef_15 C T q N).Ω) :
    (mvpolyProdDef_15 C T q N).aux_sym_127 G =
      C.aux_sym_127 fun x => (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_127 fun y => G (x, y) := by
  set S : AuxStruct22 (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (mvpolyProdDef_15 C T q N).aux_sym_124 ξ, G z with h_step_38171
  have hmeas : Measurable S := measurable_sum_of_continuous_lem l (aux_lem_5330 l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (AuxStruct22 (N + 1)))
      (volume : Measure (ℂ × AuxStruct22 N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × AuxStruct22 N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (AuxStruct22 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (mvpolyProdDef_15 C T q N).aux_sym_127 G = ∫⁻ w : ℂ × AuxStruct22 N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × AuxStruct22 N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [aux_sym_2191.aux_sym_127, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, h_step_38171]
  exact integral_sum_of_complex_lem_2 l hS hG t

theorem of_complex_lem_459 {N : ℕ} (c : ℂ) (ζ : AuxStruct22 N) :
    ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 c)).aux_sym_124 ζ =
      (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons c ζ) := by
  have key : ∀ v : AuxStruct22 (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [aux_sym_2191.aux_sym_124, aux_sym_2191.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem sum_of_continuous_ennreal_lem (l : AuxNs263) (hS : AuxNs4917 C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (mvpolyProdDef_15 C T q N).Ω) (x : B) :
    ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 (C.p x 0))).aux_sym_127 G =
      ∑' x' : C.aux_sym_124 (C.p x), (aux_decl_196 (mvpolyAevalDef_37 C T q x') N).aux_sym_127 fun y => G (x', y) := by
  have hf : C.aux_sym_124 (C.p x) = C.aux_sym_124 (fun _ => C.p x 0) := congrArg C.aux_sym_124 (aux_eq_lem_8858 C.p x)
  rw [hf]
  calc ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 (C.p x 0))).aux_sym_127 G
      = ∫⁻ ζ, ∑' z : (mvpolyProdDef_15 C T q N).aux_sym_124 (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [of_complex_lem_459]
    _ = _ := integral_sum_of_complex_lem_2 l hS hG (C.p x 0)

theorem aux_ne_zero_lem_659 (hS : AuxNs4917 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((mvpolyProdDef_15 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : AuxStruct22 1, MvPolynomial.eval v (mvpolyAevalDef_37 C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [eval_eq_lem_47, map_zero, mvpoly_eval_eq_lem_23] at h1
  rw [mvpoly_eval_eq_lem_8] at aux_sym_6589
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← aux_eq_lem_8858 C.p x]
    exact hS.1.2.1 x hx
  · simpa using aux_sym_6589

theorem of_complex_lem_328 (l : AuxNs263) (hS : AuxNs4917 C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (mvpolyProdDef_15 C T q N).aux_sym_8435 F) :
    (aux_decl_196 (mvpolyAevalDef_37 C T q x) N).aux_sym_8435 fun y => F (x, y) := by
  have aux_sym_8119 := ((l.slice N _ (mvpolyProdDef_15 C T q N) (aux_lem_5330 l hS N)).2 _
    (aux_ne_zero_lem_659 hS hx)).2.2.1 F hF
  intro O σ hσ
  refine aux_sym_8119 O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [mvpolyProdDef_15, Fin.succ_ne_zero]

theorem aux_decl_21 : auxDef_410 := by
  intro l N B Y _ _ C T q hS
  exact ⟨aux_lem_5330 l hS N, fun G hG => of_continuous_ennreal_lem l hS N hG, fun x hx =>
    ⟨aux_lem_1294 l hS hx, aux_lem_26728 l (aux_lem_1294 l hS hx) N, aux_ne_zero_lem_659 hS hx,
      fun F hF => of_complex_lem_328 l hS hx hF, fun G hG => sum_of_continuous_ennreal_lem l hS hG x⟩⟩

end AuxNs6903

theorem AuxNs6903 : auxDef_410 := by
  exact AuxNs6903.aux_decl_21

end aux_sym_5167.aux_sym_7962.aux_sym_3661
