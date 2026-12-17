module

public import Proofs.Submodule.SubmoduleLinearMapZmod15

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

abbrev aux_sym_9758 (p m : ℕ) (r : ℕ → ℕ) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := Finsupp.lmapDomain _ _ r

theorem aux_eq_lem_4083 (r : ℕ → ℕ) (l : ℕ) : aux_sym_9758 p m r (aux_sym_253 l) = aux_sym_253 (r l) :=
  Finsupp.mapDomain_single

theorem aux_eq_lem_8163 (r r' : ℕ → ℕ) : aux_sym_9758 p m r ∘ₗ aux_sym_9758 p m r' = aux_sym_9758 p m (r ∘ r') :=
  (Finsupp.lmapDomain_comp _ _ r' r).symm

theorem linear_map_eq_lem_10 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) :
    aux_sym_9758 p m r ∘ₗ aux_sym_9758 p m r' = LinearMap.id := by
  rw [aux_eq_lem_8163, show r ∘ r' = id from funext h]
  exact Finsupp.lmapDomain_id _ _

theorem aux_le_lem_9174 {B : aux_sym_10453 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ finsuppDef_45 p m S)
    (h : ∀ l ∈ S, r l ∈ T) : B.map (aux_sym_9758 p m r) ≤ finsuppDef_45 p m T :=
  (Submodule.map_mono hB).trans (le_of_linear_map_zmod_lem fun l hl => by rw [aux_eq_lem_4083]; exact aux_mem_lem_994 (h l hl))

theorem aux_le_lem_4807 (B : aux_sym_10453 p m) : B ≤ finsuppDef_45 p m Set.univ :=
  fun _ _ => aux_iff_lem_612.2 fun _ h => (h trivial).elim

theorem aux_iff_lem_1992 {S T : Set ℕ} {v : aux_sym_7019 p m} :
    v ∈ finsuppDef_45 p m (S ∩ T) ↔ v ∈ finsuppDef_45 p m S ∧ v ∈ finsuppDef_45 p m T := by
  rw [finsuppDef_45, Finsupp.supported_inter, Submodule.mem_inf]

private theorem aux_le_lem_2607 {B : aux_sym_10453 p m} {S T U : Set ℕ} (hS : B ≤ finsuppDef_45 p m S) (hT : B ≤ finsuppDef_45 p m T)
    (h : ∀ l, l ∈ S → l ∈ T → l ∈ U) : B ≤ finsuppDef_45 p m U :=
  fun _ aux_sym_6589 => aux_le_lem_7041 (fun l hl => h l hl.1 hl.2) (aux_iff_lem_1992.2 ⟨hS aux_sym_6589, hT aux_sym_6589⟩)

def AuxNs3239 (f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (aux_sym_253 l) ∈ finsuppDef_45 p m {l' | w' l' = w l}

theorem aux_lem_16358 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : AuxNs3239 (aux_sym_9758 p m r) w w' :=
  fun l => by rw [aux_eq_lem_4083]; exact aux_mem_lem_994 (h l)

theorem AuxNs3239.aux_sym_60 {f g : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {w w' : ℕ → ℤ} (hf : AuxNs3239 f w w')
    (hg : AuxNs3239 g w w') : AuxNs3239 (f - g) w w' :=
  fun l => by rw [LinearMap.sub_apply]; exact sub_mem (hf l) (hg l)

theorem AuxNs3239.smul {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {w w' : ℕ → ℤ} (hf : AuxNs3239 f w w')
    (c : ZMod (p ^ (m + 1))) : AuxNs3239 (c • f) w w' :=
  fun l => by rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

namespace AuxNs2134
variable (X) in
def AuxNs5377 (w : ℕ → ℤ) (B : aux_sym_10453 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ finsuppDef_45 p m {l | k l = w l} → X.AuxNs4544 k B

namespace AuxNs5377
variable {w w' : ℕ → ℤ} {B B' : aux_sym_10453 p m} {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}

theorem aux_decl_157 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ finsuppDef_45 p m {l | k l = w l}) (h : X.AuxNs4544 k B) :
    X.AuxNs5377 w B :=
  ⟨hB, fun _ e' => h.congr hB <|
    aux_le_lem_2607 e e' fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

private theorem aux_le_lem_5769 (k : ℕ →₀ ℤ) (B : aux_sym_10453 p m) : B ≤ finsuppDef_45 p m {l | k l = k l} :=
  (aux_le_lem_4807 B).trans (aux_le_lem_7041 fun _ _ => rfl)

theorem aux_lem_27173 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.AuxNs4544 k B) : X.AuxNs5377 k B := aux_decl_157 hB (aux_le_lem_5769 k B) h

theorem aux_sym_6376 {k : ℕ →₀ ℤ} (h : X.AuxNs5377 k B) : X.AuxNs4544 k B := h.2 k (aux_le_lem_5769 k B)

theorem congr (h : X.AuxNs5377 w B) (e : B ≤ finsuppDef_45 p m {l | w l = w' l}) : X.AuxNs5377 w' B :=
  ⟨h.1, fun _ e' => h.2 _ <|
    aux_le_lem_2607 e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂.symm⟩

theorem aux_sym_5556 (hB : B.FG) {c : ℤ} (e : B ≤ finsuppDef_45 p m {l | w l = c}) : X.AuxNs5377 w B :=
  ⟨hB, fun k e' => AuxNs4544.aux_lem_2017 (.inl hB) <| aux_lem_14350 (c := c) <|
    aux_le_lem_2607 (U := {l | k l = c}) e' e fun _ (h₁ : _ = _) (h₂ : _ = _) => h₁.trans h₂⟩

theorem aux_decl_417 : X.AuxNs5377 w ⊥ := aux_sym_5556 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.AuxNs5377 w B) (h' : X.AuxNs5377 w' B) : X.AuxNs5377 (w + w') B := by
  refine ⟨h.1, fun k aux_sym_6527 => ?_⟩
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  obtain ⟨k₁, hk₁⟩ := aux_lem_2351 s w
  have h₂ := h'.2 (k - k₁) <| aux_le_lem_2607 hs aux_sym_6527 fun l hl (e : k l = (w + w') l) => by
    simp [hk₁ l hl, e]
  simpa using (h.2 k₁ (hs.trans (aux_le_lem_7041 hk₁))).add h₂

theorem aux_sym_23 (h : X.AuxNs5377 w B) (T : Set ℕ) : X.AuxNs5377 w (B ⊓ finsuppDef_45 p m T) := by
  classical
  refine ⟨aux_lem_16268 h.1 inf_le_left, fun k aux_sym_6527 => ?_⟩
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  obtain ⟨k₁, hk₁⟩ := aux_lem_2351 s w
  have hc := (h.2 k₁ (hs.trans (aux_le_lem_7041 hk₁))).aux_sym_23 h.1 (s.filter (· ∉ T))
  have e : B ⊓ finsuppDef_45 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ finsuppDef_45 p m T := by
    ext v
    simp only [Submodule.mem_inf, and_congr_right_iff, aux_iff_lem_612]
    refine fun aux_sym_6589 => ⟨fun H l hl => ?_, fun H l hl => H l fun hT => hl fun hF =>
      (Finset.mem_filter.1 hF).2 hT⟩
    by_cases hls : l ∈ s
    · exact H l fun hc => hc (Finset.mem_filter.2 ⟨hls, hl⟩)
    · exact aux_iff_lem_612.1 (hs aux_sym_6589) l hls
  rw [e] at hc
  exact hc.congr (aux_lem_16268 h.1 inf_le_left) <| aux_le_lem_2607 (inf_le_left.trans hs) aux_sym_6527
    fun l hl (e : k l = w l) => (hk₁ l hl).trans e.symm

theorem of_finset_lem_190 (h : X.AuxNs5377 w B) {s t : Finset ℕ} (hs : B ≤ finsuppDef_45 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m (t ∩ {l' | w' l' = w l})) : X.AuxNs5377 w' (B.map f) := by
  classical
  obtain ⟨k, hk⟩ := aux_lem_2351 (s ∪ t) fun l => if l ∈ s then w l else w' l
  have aux_sym_1427 : ∀ l ∈ s, k l = w l := fun l hl => by simp [hk l (Finset.mem_union_left t hl), hl]
  have aux_sym_7550 : ∀ l ∈ t, k l = w' l := fun l hl => by
    simp [hk l (Finset.mem_union_right s hl), Finset.disjoint_right.1 d hl]
  have hft : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m t := fun l hl => aux_le_lem_7041 Set.inter_subset_left (hf l hl)
  refine aux_decl_157 (h.1.map f) ((Submodule.map_mono hs).trans (le_of_linear_map_zmod_lem fun l hl =>
    aux_le_lem_7041 aux_sym_7550 (hft l hl))) (AuxNs4544.of_finset_lem_254 h.1 hs
    (fun l hl => aux_le_lem_7041 (Finset.disjoint_right.1 d) (hft l hl))
    (fun l hl => aux_le_lem_7041 (fun x (hx : x ∈ (↑t : Set ℕ) ∩ {l' | w' l' = w l}) =>
      show k x = k l from (aux_sym_7550 x hx.1).trans ((hx.2 : w' x = w l).trans (aux_sym_1427 l hl).symm)) (hf l hl))
    (h.2 k (hs.trans (aux_le_lem_7041 aux_sym_1427))))

theorem map (h : X.AuxNs5377 w B) (hf : AuxNs3239 f w w') : X.AuxNs5377 w' (B.map f) := by
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  set T := s.biUnion fun l => (f (aux_sym_253 l)).support
  set N := (s ∪ T).sup id + 1
  have lt : ∀ x ∈ s ∪ T, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have h₁ := h.of_finset_lem_190 (f := aux_sym_9758 p m (· + N)) (w' := fun l => w (l - N)) (t := s.image (· + N)) hs
    (Finset.disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      have := lt _ (Finset.mem_union_left T hx); omega)
    fun l hl => by
      rw [aux_eq_lem_4083]
      exact aux_mem_lem_994 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ := h₁.of_finset_lem_190 (f := f ∘ₗ aux_sym_9758 p m (· - N)) (w' := w') (s := s.image (· + N)) (t := T)
    (aux_le_lem_9174 hs fun l hl => Finset.mem_image_of_mem _ hl)
    (Finset.disjoint_left.2 fun x hx h_step_14262 => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := lt _ (Finset.mem_union_right s h_step_14262); omega)
    fun l hl => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
      rw [LinearMap.comp_apply, aux_eq_lem_4083, Nat.add_sub_cancel]
      exact aux_iff_lem_1992.2 ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        Finset.mem_biUnion.2 ⟨y, hy, hx⟩, hf y⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc,
    linear_map_eq_lem_10 (r := (· - N)) (r' := (· + N)) fun l => Nat.add_sub_cancel l N,
    LinearMap.comp_id] at h₂

theorem aux_decl_213 (h : X.AuxNs5377 w B) (h' : X.AuxNs5377 w B') : X.AuxNs5377 w (B ⊔ B') := by
  have g₀ := h.map (aux_lem_16358 (r := (2 * ·)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have g₁ := h'.map (aux_lem_16358 (r := (2 * · + 1)) (w' := fun l => w (l / 2)) fun l =>
    congrArg w (by omega))
  have d : Disjoint (B.map (aux_sym_9758 p m (2 * ·))) (B'.map (aux_sym_9758 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported ((Set.disjoint_left (s := Set.range (2 * ·))
      (t := Set.range (2 * · + 1))).2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => by dsimp only at hi hj; omega)).mono
      (aux_le_lem_9174 (aux_le_lem_4807 B) fun l _ => Set.mem_range_self l)
      (aux_le_lem_9174 (aux_le_lem_4807 B') fun l _ => Set.mem_range_self l)
  have g : X.AuxNs5377 (fun l => w (l / 2)) (B.map (aux_sym_9758 p m (2 * ·)) ⊔ B'.map (aux_sym_9758 p m (2 * · + 1))) :=
    ⟨g₀.1.sup g₁.1, fun k aux_sym_6527 => (g₀.2 k (le_sup_left.trans aux_sym_6527)).aux_decl_213 (.inl g₀.1) (.inl g₁.1) d
      (g₁.2 k (le_sup_right.trans aux_sym_6527))⟩
  have := g.map (f := aux_sym_9758 p m (· / 2)) (w' := w) (aux_lem_16358 fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp,
    linear_map_eq_lem_10 (r := (· / 2)) (r' := (2 * ·)) fun _ => by omega,
    linear_map_eq_lem_10 (r := (· / 2)) (r' := (2 * · + 1)) fun _ => by omega,
    Submodule.map_id, Submodule.map_id] at this

theorem of_finset_lem_103 (s : Finset ℕ) : X.AuxNs5377 w (finsuppDef_45 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [finsuppDef_45] using (aux_decl_417 : X.AuxNs5377 w ⊥)
  | insert a s _ ih =>
    rw [finsuppDef_45, Finset.coe_insert, Finsupp.supported_eq_span_single, Set.image_insert_eq,
      Submodule.span_insert, ← Finsupp.supported_eq_span_single]
    exact (aux_sym_5556 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_994 rfl))).aux_decl_213 ih
end AuxNs5377
end AuxNs2134
end aux_sym_4249.AuxNs4096
