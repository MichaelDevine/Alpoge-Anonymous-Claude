module

public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIffPred8Part2

@[expose] public section

open Filter Finsupp
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev core_arithmetic_eq_lem_22754 (p m : ℕ) (r : ℕ → ℕ) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := Finsupp.lmapDomain _ _ r

theorem matrix_linear_eq_lem_3402 (r : ℕ → ℕ) (l : ℕ) : core_arithmetic_eq_lem_22754 p m r (convexMeasureDef_40 l) = convexMeasureDef_40 (r l) :=
  Finsupp.mapDomain_single

theorem matrix_linear_eq_lem_7016 (r r' : ℕ → ℕ) : core_arithmetic_eq_lem_22754 p m r ∘ₗ core_arithmetic_eq_lem_22754 p m r' = core_arithmetic_eq_lem_22754 p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem matrix_linear_le_lem_248 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    core_arithmetic_eq_lem_22754 p m r ∘ₗ core_arithmetic_eq_lem_22754 p m r' = LinearMap.id := by
  rw [matrix_linear_eq_lem_7016, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem matrix_linear_le_lem_2134 {B : CoreArithmeticNs3798 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ IsSuppIffPred8 p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (core_arithmetic_eq_lem_22754 p m r) ≤ IsSuppIffPred8 p m T :=
  (Submodule.map_mono hB).trans (matrix_linear_le_of_zmod_lem_2 fun l hl => by rw [matrix_linear_eq_lem_3402]; exact supp_le_lem_14 (h l hl))

theorem matrix_linear_iff_lem_594 (B : CoreArithmeticNs3798 p m) : B ≤ IsSuppIffPred8 p m Set.univ :=
  fun _ _ => supp_iff_lem_20.2 fun _ h => (h trivial).elim

theorem submodule_supp_zmod_iff_lem {S T : Set ℕ} {v : IsSubmoduleIffPred42 p m} :
    v ∈ IsSuppIffPred8 p m (S ∩ T) ↔ v ∈ IsSuppIffPred8 p m S ∧ v ∈ IsSuppIffPred8 p m T := by
  rw [IsSuppIffPred8, Finsupp.supported_inter, Submodule.mem_inf]

private theorem matrix_linear_le_lem_620 {B : CoreArithmeticNs3798 p m} {S T U : Set ℕ} (hS : B ≤ IsSuppIffPred8 p m S) (hT : B ≤ IsSuppIffPred8 p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ IsSuppIffPred8 p m U :=
  fun _ core_arithmetic_eq_lem_15176 => supp_zmod_le_lem_2 (fun l hl => h l hl.1 hl.2) (submodule_supp_zmod_iff_lem.2 ⟨hS core_arithmetic_eq_lem_15176, hT core_arithmetic_eq_lem_15176⟩)

def MatrixLinearNs1280 (f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m {l' | w' l' = w l}

theorem matrix_linear_eq_lem_7008 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : MatrixLinearNs1280 (core_arithmetic_eq_lem_22754 p m r) w w' :=
  fun l => by rw [matrix_linear_eq_lem_3402]; exact supp_le_lem_14 (h l)

theorem MatrixLinearNs1280.core_arithmetic_prop_lem_12 {f g : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {w w' : ℕ → ℤ} (hf : MatrixLinearNs1280 f w w')
    (hg : MatrixLinearNs1280 g w w') : MatrixLinearNs1280 (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem MatrixLinearNs1280.smul {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m} {w w' : ℕ → ℤ} (hf : MatrixLinearNs1280 f w w')
    (c : ZMod (p ^ (m + 1))) : MatrixLinearNs1280 (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

namespace MatrixLinearNs850
variable (X) in
def ConvexMeasureNs1716 (w : ℕ → ℤ) (B : CoreArithmeticNs3798 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ IsSuppIffPred8 p m {l | k l = w l} → X.MatrixLinearNs1816 k B

namespace ConvexMeasureNs1716
variable {w w' : ℕ → ℤ} {B B' : CoreArithmeticNs3798 p m} {f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m}

theorem convexMeasureDef_16 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ IsSuppIffPred8 p m {l | k l = w l}) (h : X.MatrixLinearNs1816 k B) :
    X.ConvexMeasureNs1716 w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    matrix_linear_le_lem_620 e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem abs_le_lem_1316 (k : ℕ →₀ ℤ) (B : CoreArithmeticNs3798 p m) : B ≤ IsSuppIffPred8 p m {l | k l = k l} :=
  (matrix_linear_iff_lem_594 B).trans (supp_zmod_le_lem_2 fun _ _ => rfl)

theorem matrix_linear_eq_lem_11466 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.MatrixLinearNs1816 k B) : X.ConvexMeasureNs1716 k B := convexMeasureDef_16 hB (abs_le_lem_1316 k B) h

theorem abs_le_lem_1374 {k : ℕ →₀ ℤ} (h : X.ConvexMeasureNs1716 k B) : X.MatrixLinearNs1816 k B := h.2 k (abs_le_lem_1316 k B)

theorem congr (h : X.ConvexMeasureNs1716 w B) (e : B ≤ IsSuppIffPred8 p m {l | w l = w' l}) : X.ConvexMeasureNs1716 w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    matrix_linear_le_lem_620 e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem IsMvpolyPolySuppLePred16 (hB : B.FG) {c : ℤ} (e : B ≤ IsSuppIffPred8 p m {l | w l = c}) : X.ConvexMeasureNs1716 w B :=
  ⟨hB, fun k e' => MatrixLinearNs1816.matrix_linear_eq_lem_820 (.inl hB) <| matrix_linear_eq_lem_6092 (c := c) <|
    matrix_linear_le_lem_620 (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem IsWittSubspaceLePred2 : X.ConvexMeasureNs1716 w ⊥ := IsMvpolyPolySuppLePred16 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.ConvexMeasureNs1716 w B) (h' : X.ConvexMeasureNs1716 w' B) : X.ConvexMeasureNs1716 (w + w') B := by
  refine ⟨h.1, fun k mvpolyPolyDef_862 => ?_⟩
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  obtain ⟨k₁, hk₁⟩ := sum_le_lem_96 s w
  have h₂ := h'.2 (k - k₁) <| matrix_linear_le_lem_620 hs mvpolyPolyDef_862 fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (supp_zmod_le_lem_2 hk₁))).add h₂

theorem core_arithmetic_prop_lem_2 (h : X.ConvexMeasureNs1716 w B) (T : Set ℕ) : X.ConvexMeasureNs1716 w (B ⊓ IsSuppIffPred8 p m T) := by
  classical
  refine ⟨matrix_linear_eq_lem_6962 h.1 inf_le_left, fun k mvpolyPolyDef_862 => ?_⟩
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  obtain ⟨k₁, hk₁⟩ := sum_le_lem_96 s w
  have hc := (h.2 k₁ (hs.trans (supp_zmod_le_lem_2 hk₁))).core_arithmetic_prop_lem_2 h.1 (s.filter (· ∉ T))
  have e : B ⊓ IsSuppIffPred8 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ IsSuppIffPred8 p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, supp_iff_lem_20]
    refine fun core_arithmetic_eq_lem_15176 => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact supp_iff_lem_20.1 (hs core_arithmetic_eq_lem_15176) l hls
  rw [e] at hc
  exact hc.congr (matrix_linear_eq_lem_6962 h.1 inf_le_left) <| matrix_linear_le_lem_620 (inf_le_left.trans hs) mvpolyPolyDef_862
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem matrix_linear_prop_of_disjoint_abs_lem (h : X.ConvexMeasureNs1716 w B) {s t : Finset ℕ} (hs : B ≤ IsSuppIffPred8 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m (t ∩ {l' | w' l' = w l})) : X.ConvexMeasureNs1716 w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := sum_le_lem_96 (s ∪ t) fun l => if l ∈ s then w l else w' l
  have matrix_linear_exists_of_surj_lem : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have core_arithmetic_eq_lem_17526 : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (convexMeasureDef_40 l) ∈ IsSuppIffPred8 p m t := fun l hl => supp_zmod_le_lem_2 Set.inter_subset_left (hf l hl)
  refine convexMeasureDef_16 (h.1.map f) ((Submodule.map_mono hs).trans (matrix_linear_le_of_zmod_lem_2 fun l hl =>
    supp_zmod_le_lem_2 core_arithmetic_eq_lem_17526 (hft l hl))) (MatrixLinearNs1816.matrix_linear_prop_of_disjoint_abs_lem_2 h.1 hs
    (fun l hl => supp_zmod_le_lem_2 (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => supp_zmod_le_lem_2 (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (core_arithmetic_eq_lem_17526 x hx.1).trans ((hx.2 : w' x = w l).trans (matrix_linear_exists_of_surj_lem l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (supp_zmod_le_lem_2 matrix_linear_exists_of_surj_lem))))

theorem map (h : X.ConvexMeasureNs1716 w B) (hf : MatrixLinearNs1280 f w w') : X.ConvexMeasureNs1716 w' (B.map f) := by
  obtain ⟨s, hs⟩ := matrix_linear_le_lem_1228 h.1
  set T := s.biUnion fun l => (f (convexMeasureDef_40 l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.matrix_linear_prop_of_disjoint_abs_lem (f := core_arithmetic_eq_lem_22754 p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [matrix_linear_eq_lem_3402]
      exact supp_le_lem_14 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.matrix_linear_prop_of_disjoint_abs_lem (f := f ∘ₗ core_arithmetic_eq_lem_22754 p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (matrix_linear_le_lem_2134 hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx h_step_hyp_16180 => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s h_step_hyp_16180); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, matrix_linear_eq_lem_3402, Nat.add_sub_cancel]
      exact submodule_supp_zmod_iff_lem.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    matrix_linear_le_lem_248 (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem abs_eq_lem_14 (h : X.ConvexMeasureNs1716 w B) (h' : X.ConvexMeasureNs1716 w B') : X.ConvexMeasureNs1716 w (B ⊔ B') := by
  have g₀ := h.map (matrix_linear_eq_lem_7008 (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (matrix_linear_eq_lem_7008 (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (core_arithmetic_eq_lem_22754 p m (2 * ·))) (B'.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 B) fun l _ => Set.mem_range_self l)
      (matrix_linear_le_lem_2134 (matrix_linear_iff_lem_594 B') fun l _ => Set.mem_range_self l)
  have g : X.ConvexMeasureNs1716 (fun l => w (l / 2)) (B.map (core_arithmetic_eq_lem_22754 p m (2 * ·)) ⊔ B'.map (core_arithmetic_eq_lem_22754 p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k mvpolyPolyDef_862 => (g₀.2 k (le_sup_left.trans mvpolyPolyDef_862)).abs_eq_lem_14 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans mvpolyPolyDef_862))⟩
  have := g.map (f := core_arithmetic_eq_lem_22754 p m (· / 2)) (w' := w) (matrix_linear_eq_lem_7008 fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    matrix_linear_le_lem_248 (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    matrix_linear_le_lem_248 (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem abs_eq_lem_438 (s : Finset ℕ) : X.ConvexMeasureNs1716 w (IsSuppIffPred8 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [IsSuppIffPred8] using (IsWittSubspaceLePred2 : X.ConvexMeasureNs1716 w ⊥)
  | insert a s _ ih =>
    rw [IsSuppIffPred8, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (IsMvpolyPolySuppLePred16 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (supp_le_lem_14 rfl))).abs_eq_lem_14 ih
end ConvexMeasureNs1716
end MatrixLinearNs850
end PlacedTensorLiouville.MatrixLinearNs1650
