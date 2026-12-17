module

public import Proofs.Submodule.SubmoduleLinearMapZmod5

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

abbrev aux_sym_9758 (p m : ℕ) (r : ℕ → ℕ) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := Finsupp.lmapDomain _ _ r

theorem aux_eq_lem_4083 (r : ℕ → ℕ) (l : ℕ) : aux_sym_9758 p m r (aux_sym_253 l) = aux_sym_253 (r l) := Finsupp.mapDomain_single

theorem aux_eq_lem_8163 (r r' : ℕ → ℕ) : aux_sym_9758 p m r ∘ₗ aux_sym_9758 p m r' = aux_sym_9758 p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem linear_map_eq_lem_10 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : aux_sym_9758 p m r ∘ₗ aux_sym_9758 p m r' = LinearMap.id := by
  rw [aux_eq_lem_8163, show r ∘ r' = id from funext h, aux_sym_9758, Finsupp.lmapDomain_id]

theorem aux_le_lem_9174 {B : aux_sym_10453 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ finsuppDef_45 p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (aux_sym_9758 p m r) ≤ finsuppDef_45 p m T :=
  (Submodule.map_mono hB).trans (le_of_linear_map_zmod_lem fun l hl => aux_eq_lem_4083 r l ▸ aux_mem_lem_994 (h l hl))

theorem aux_le_lem_4807 (B : aux_sym_10453 p m) : B ≤ finsuppDef_45 p m Set.univ := fun _ _ => aux_iff_lem_612.2 fun _ h => absurd trivial h

theorem aux_iff_lem_1992 {S T : Set ℕ} {v : aux_sym_7019 p m} : v ∈ finsuppDef_45 p m (S ∩ T) ↔ v ∈ finsuppDef_45 p m S ∧ v ∈ finsuppDef_45 p m T := by
  rw [finsuppDef_45, Finsupp.supported_inter, Submodule.mem_inf]

def AuxNs3239 (f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (aux_sym_253 l) ∈ finsuppDef_45 p m {l' | w' l' = w l}

theorem aux_lem_16358 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : AuxNs3239 (aux_sym_9758 p m r) w w' :=
  fun l => aux_eq_lem_4083 (p := p) (m := m) r l ▸ aux_mem_lem_994 (h l)

theorem AuxNs3239.aux_sym_60 {f g : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {w w' : ℕ → ℤ} (hf : AuxNs3239 f w w') (hg : AuxNs3239 g w w') :
    AuxNs3239 (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem AuxNs3239.smul {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {w w' : ℕ → ℤ} (hf : AuxNs3239 f w w')
    (c : ZMod (p ^ (m + 1))) : AuxNs3239 (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

namespace AuxNs2134
variable (X) in
def AuxNs5377 (w : ℕ → ℤ) (B : aux_sym_10453 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ finsuppDef_45 p m {l | k l = w l} → X.AuxNs4544 k B

namespace AuxNs5377
variable {w w' : ℕ → ℤ} {B B' : aux_sym_10453 p m} {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}

theorem aux_decl_157 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ finsuppDef_45 p m {l | k l = w l}) (h : X.AuxNs4544 k B) : X.AuxNs5377 w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ aux_sym_6589 =>
    aux_le_lem_7041 (fun _ hl => hl.1.trans hl.2.symm) (aux_iff_lem_1992.2 ⟨e aux_sym_6589, e' aux_sym_6589⟩)⟩

theorem aux_lem_27173 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.AuxNs4544 k B) : X.AuxNs5377 k B :=
  aux_decl_157 hB (fun _ _ => aux_iff_lem_612.2 fun _ hl => absurd rfl hl) h

theorem aux_sym_6376 {k : ℕ →₀ ℤ} (h : X.AuxNs5377 k B) : X.AuxNs4544 k B := h.2 k fun _ _ => aux_iff_lem_612.2 fun _ hl => absurd rfl hl

theorem congr (h : X.AuxNs5377 w B) (e : B ≤ finsuppDef_45 p m {l | w l = w' l}) : X.AuxNs5377 w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ aux_sym_6589 =>
    aux_le_lem_7041 (fun _ hl => hl.1.trans hl.2.symm) (aux_iff_lem_1992.2 ⟨e' aux_sym_6589, e aux_sym_6589⟩)⟩

theorem aux_sym_5556 (hB : B.FG) {c : ℤ} (e : B ≤ finsuppDef_45 p m {l | w l = c}) : X.AuxNs5377 w B :=
  ⟨hB, fun _ e' => .aux_lem_2017 (.inl hB) <| aux_lem_14350 (c := c) fun _ aux_sym_6589 =>
    aux_le_lem_7041 (fun _ hl => hl.1.trans hl.2) (aux_iff_lem_1992.2 ⟨e' aux_sym_6589, e aux_sym_6589⟩)⟩

theorem aux_decl_417 : X.AuxNs5377 w ⊥ := aux_sym_5556 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.AuxNs5377 w B) (h' : X.AuxNs5377 w' B) : X.AuxNs5377 (w + w') B := by
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  obtain ⟨k, hk⟩ := aux_lem_2351 s w
  obtain ⟨k', hk'⟩ := aux_lem_2351 s w'
  refine aux_decl_157 h.1 (hs.trans (aux_le_lem_7041 fun l hl => ?_))
    ((h.2 k (hs.trans (aux_le_lem_7041 hk))).add (h'.2 k' (hs.trans (aux_le_lem_7041 hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem aux_sym_23 (h : X.AuxNs5377 w B) (T : Set ℕ) : X.AuxNs5377 w (B ⊓ finsuppDef_45 p m T) := by
  classical
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  obtain ⟨k, hk⟩ := aux_lem_2351 s w
  have e : B ⊓ finsuppDef_45 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ finsuppDef_45 p m T := by
    refine le_antisymm (fun v aux_sym_6589 => ⟨aux_sym_6589.1, ?_⟩) (inf_le_inf_left _ (aux_le_lem_7041 fun l hl => by simp [hl]))
    refine aux_le_lem_7041 (fun l hl => ?_) (aux_iff_lem_1992.2 ⟨hs aux_sym_6589.1, aux_sym_6589.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact aux_decl_157 (aux_lem_16268 h.1 inf_le_left) (inf_le_left.trans (hs.trans (aux_le_lem_7041 hk)))
    (e ▸ (h.2 k (hs.trans (aux_le_lem_7041 hk))).aux_sym_23 h.1 _)

theorem of_finset_lem_254 (h : X.AuxNs5377 w B) {s t : Finset ℕ} (hs : B ≤ finsuppDef_45 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m (t ∩ {l' | w l' = w l})) : X.AuxNs5377 w (B.map f) := by
  obtain ⟨k, hk⟩ := aux_lem_2351 (s ∪ t) w
  have aux_sym_1427 : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have aux_sym_7550 : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine aux_decl_157 (h.1.map f) ((Submodule.map_mono hs).trans (le_of_linear_map_zmod_lem fun l hl => ?_))
    (AuxNs4544.of_finset_lem_254 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (aux_le_lem_7041 aux_sym_1427))))
  · exact aux_le_lem_7041 (fun l' hl' => aux_sym_7550 l' hl'.1) (hf l hl)
  · exact aux_le_lem_7041 (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact aux_le_lem_7041 (fun l' hl' => (aux_sym_7550 l' hl'.1).trans (hl'.2.trans (aux_sym_1427 l hl).symm)) (hf l hl)

theorem of_finset_lem_190 (h : X.AuxNs5377 w B) {s t : Finset ℕ} (hs : B ≤ finsuppDef_45 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m (t ∩ {l' | w' l' = w l})) : X.AuxNs5377 w' (B.map f) := by
  have h₁ : X.AuxNs5377 (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (aux_le_lem_7041 fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.of_finset_lem_254 hs d fun l hl => aux_le_lem_7041 ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (le_of_linear_map_zmod_lem fun l hl => aux_le_lem_7041 (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.AuxNs5377 w B) (hf : AuxNs3239 f w w') : X.AuxNs5377 w' (B.map f) := by
  obtain ⟨s, hs⟩ := finset_le_lem_25 h.1
  set t := s.biUnion fun l => (f (aux_sym_253 l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.AuxNs5377 (fun l => w (l - N)) (B.map (aux_sym_9758 p m (· + N))) :=
    h.of_finset_lem_190 hs (d s Finset.subset_union_left) fun l hl => aux_eq_lem_4083 (p := p) (m := m) (· + N) l ▸
      aux_mem_lem_994 ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.AuxNs5377 w' ((B.map (aux_sym_9758 p m (· + N))).map (f ∘ₗ aux_sym_9758 p m (· - N))) := by
    refine h₁.of_finset_lem_190 (s := s.image (· + N)) (aux_le_lem_9174 hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, aux_eq_lem_4083, Nat.add_sub_cancel]
    exact aux_iff_lem_1992.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (aux_sym_253 l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, linear_map_eq_lem_10 (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem aux_lem (h : X.AuxNs5377 w B) (h' : X.AuxNs5377 w B') (d : Disjoint B B') : X.AuxNs5377 w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => AuxNs4544.aux_decl_213 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem aux_decl_213 (h : X.AuxNs5377 w B) (h' : X.AuxNs5377 w B') : X.AuxNs5377 w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.AuxNs5377 (fun l => w (l / 2)) (B.map (aux_sym_9758 p m (2 * ·))) := h.map (aux_lem_16358 fun l => by rw [e₀])
  have h₁ : X.AuxNs5377 (fun l => w (l / 2)) (B'.map (aux_sym_9758 p m (2 * · + 1))) := h'.map (aux_lem_16358 fun l => by rw [e₁])
  have d : Disjoint (B.map (aux_sym_9758 p m (2 * ·))) (B'.map (aux_sym_9758 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (aux_le_lem_9174 (aux_le_lem_4807 B) fun l _ => show 2 * l % 2 = 0 by omega)
      (aux_le_lem_9174 (aux_le_lem_4807 B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.aux_lem h₁ d).map (w' := w) (aux_lem_16358 (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, linear_map_eq_lem_10 e₀, linear_map_eq_lem_10 e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem of_finset_lem_103 (s : Finset ℕ) : X.AuxNs5377 w (finsuppDef_45 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [finsuppDef_45] using aux_decl_417
  | insert a s _ ih =>
    have e : finsuppDef_45 p m (insert a s : Finset ℕ) = aux_sym_251 (aux_sym_253 a) ⊔ finsuppDef_45 p m s := by
      rw [finsuppDef_45, finsuppDef_45, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (aux_sym_5556 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_994 rfl))).aux_decl_213 ih
end AuxNs5377
end AuxNs2134
end aux_sym_4249.AuxNs4096
