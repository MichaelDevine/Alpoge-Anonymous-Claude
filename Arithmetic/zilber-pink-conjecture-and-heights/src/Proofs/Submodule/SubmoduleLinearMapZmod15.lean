module

public import Proofs.Measure.MeasureSubmodulePrime2
public import Proofs.Submodule.SubmoduleLinearMapZmodIff2

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

abbrev finsuppDef_45 (p m : ℕ) (S : Set ℕ) : aux_sym_10453 p m := Finsupp.supported _ _ S

theorem aux_iff_lem_612 {S : Set ℕ} {v : aux_sym_7019 p m} : v ∈ finsuppDef_45 p m S ↔ ∀ l, l ∉ S → v l = 0 :=
  Finsupp.mem_supported' _ _

theorem aux_mem_lem_994 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (aux_sym_253 l : aux_sym_7019 p m) ∈ finsuppDef_45 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem aux_le_lem_7041 {S T : Set ℕ} (h : S ⊆ T) : finsuppDef_45 p m S ≤ finsuppDef_45 p m T :=
  Finsupp.supported_mono h

theorem le_of_linear_map_zmod_lem {S : Set ℕ} {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {N : aux_sym_10453 p m}
    (h : ∀ l ∈ S, f (aux_sym_253 l) ∈ N) : (finsuppDef_45 p m S).map f ≤ N := by
  rw [finsuppDef_45, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  exact fun _ ⟨l, hl, e⟩ => e ▸ h l hl

theorem aux_eq_lem_31 {B : aux_sym_10453 p m} {f g : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}
    (h : ∀ v ∈ B, f v = g v) : B.map f = B.map g := by
  ext
  exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

theorem finset_le_lem_25 {B : aux_sym_10453 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ finsuppDef_45 p m s := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v aux_sym_6589 => aux_iff_lem_612.2 fun l hl =>
    Finsupp.notMem_support_iff.1 fun h' => hl (Finset.mem_biUnion.2 ⟨v, aux_sym_6589, h'⟩)⟩

theorem aux_lem_2351 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def aux_decl_445 (S : Set ℕ) [DecidablePred (· ∈ S)] : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem aux_eq_lem_5980 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : aux_sym_7019 p m) (l : ℕ) :
    aux_decl_445 S v l = if l ∈ S then v l else 0 := rfl

theorem aux_eq_lem_15397 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : aux_sym_7019 p m} (h : v ∈ finsuppDef_45 p m S) :
    aux_decl_445 S v = v := by
  ext l
  rw [aux_eq_lem_5980]
  split_ifs with hl
  exacts [rfl, (aux_iff_lem_612.1 h l hl).symm]

theorem aux_eq_zero_lem_1350 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : aux_sym_7019 p m}
    (h : v ∈ finsuppDef_45 p m Sᶜ) : aux_decl_445 S v = 0 := by
  ext l
  rw [aux_eq_lem_5980]
  split_ifs with hl
  exacts [aux_iff_lem_612.1 h l (not_not.2 hl), rfl]

theorem aux_eq_lem_5413 (a : ℕ) (v : aux_sym_7019 p m) (l : ℕ) : aux_sym_3763 a v l = if l = a then 0 else v l := by
  rcases eq_or_ne l a with rfl | h
  · simp [aux_sym_3763]
  · simp [aux_sym_3763, Finsupp.single_apply, h, h.symm]

def aux_sym_7514 (φ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m) (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (aux_sym_253 l) = 0) : aux_sym_2902 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change aux_sym_253 l + φ (aux_sym_253 l) = aux_sym_253 l
      rw [hl, add_zero]⟩

theorem of_linear_map_zmod_lem {φ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (aux_sym_253 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (aux_sym_253 l) ∈ finsuppDef_46 p m k (k l)) :
    AuxNs1569 (aux_sym_7514 φ h2 h0) k k := fun c => by
  have hN : ∀ v ∈ finsuppDef_46 p m k c, φ v ∈ finsuppDef_46 p m k c := fun v aux_sym_6589 =>
    le_of_linear_map_zmod_lem (S := {l | k l = c}) (fun l hl => hl ▸ hk l) (Submodule.mem_map_of_mem aux_sym_6589)
  refine aux_eq_lem_7756 fun v => ⟨fun h => ?_, fun h => add_mem h (hN v h)⟩
  change v + φ v ∈ _ at h
  simpa [h2] using sub_mem h (hN _ h)

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_lem_16268 {N N' : aux_sym_10453 p m} (h : N'.FG) (le : N ≤ N') : N.FG :=
  Submodule.FG.of_le h le

namespace AuxNs2134
namespace AuxNs4544
variable {k k' : ℕ →₀ ℤ} {B : aux_sym_10453 p m}

theorem congr (hB : B.FG) (e : B ≤ finsuppDef_45 p m {l | k l = k' l}) (h : X.AuxNs4544 k B) :
    X.AuxNs4544 k' B := by
  simpa using h.add (aux_lem_2017 (.inl hB) (aux_lem_14350 (c := 0) fun v aux_sym_6589 =>
    aux_iff_lem_519.2 fun l hl => aux_iff_lem_612.1 (e aux_sym_6589) l fun h' => hl (by simp [show k l = k' l from h']))
    : X.AuxNs4544 (k' - k) B)

theorem aux_decl_178 (hB : B.FG) (h : X.AuxNs4544 k B) (s : Finset ℕ) : X.AuxNs4544 k (B.map (aux_decl_445 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    rw [aux_eq_lem_31 (g := LinearMap.id) fun v _ => by ext l; simp [aux_eq_lem_5980], Submodule.map_id]
  | insert a s ha ih =>
    convert (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_ using 1
    · rw [← Submodule.map_comp]
      refine aux_eq_lem_31 fun v _ => ?_
      ext l
      by_cases hl : l = a <;> by_cases hs : l ∈ s <;> simp [aux_eq_lem_5980, aux_eq_lem_5413, hl, hs]
    · rintro _ ⟨v, -, rfl⟩
      refine aux_iff_lem_612.2 fun l hl => ?_
      obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
      simp [aux_eq_lem_5413]

theorem aux_sym_23 (hB : B.FG) (h : X.AuxNs4544 k B) (s : Finset ℕ) : X.AuxNs4544 k (B ⊓ finsuppDef_45 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    have e : B ⊓ finsuppDef_45 p m (↑(insert a s))ᶜ = B ⊓ finsuppDef_45 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, aux_iff_lem_612, aux_iff_lem_1533, Set.mem_compl_iff, not_not,
        Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      exact ⟨fun ⟨aux_sym_6589, h⟩ => ⟨⟨aux_sym_6589, fun l hl => h l (.inr hl)⟩, h a (.inl rfl)⟩,
        fun ⟨⟨aux_sym_6589, h⟩, ha⟩ => ⟨aux_sym_6589, fun l hl => hl.elim (· ▸ ha) (h l)⟩⟩
    rw [e]
    refine (ih.aux_decl_208 (aux_lem_16268 hB inf_le_left) a).congr
      (aux_lem_16268 hB (inf_le_left.trans inf_le_left)) fun v aux_sym_6589 => aux_iff_lem_612.2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun hla => hl (Finsupp.erase_ne hla)
    exact aux_iff_lem_1533.1 aux_sym_6589.2

theorem of_finset_lem_254 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ finsuppDef_45 p m s)
    {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (hf : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m (↑s)ᶜ)
    (hk : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_46 p m k (k l)) (h : X.AuxNs4544 k B) : X.AuxNs4544 k (B.map f) := by
  have fs : ∀ {w : aux_sym_7019 p m}, w ∈ finsuppDef_45 p m s → f w ∈ finsuppDef_45 p m (↑s)ᶜ := fun hw =>
    le_of_linear_map_zmod_lem hf (Submodule.mem_map_of_mem hw)
  have aux_sym_1211 : ∀ w : aux_sym_7019 p m, aux_decl_445 (↑s) w ∈ finsuppDef_45 p m s := fun w =>
    aux_iff_lem_612.2 fun _ hl => if_neg hl
  have h2 : ∀ v, (f ∘ₗ aux_decl_445 (↑s)) ((f ∘ₗ aux_decl_445 (↑s)) v) = 0 := fun v => by
    simp only [LinearMap.comp_apply]
    rw [aux_eq_zero_lem_1350 (fs (aux_sym_1211 v)), map_zero]
  have h0 : ∀ᶠ l in atTop, (f ∘ₗ aux_decl_445 (↑s)) (aux_sym_253 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => by
      rw [LinearMap.comp_apply, aux_eq_zero_lem_1350 (aux_mem_lem_994 (S := (↑s)ᶜ)
        fun h => (Finset.le_sup (f := id) h).not_gt hl), map_zero]
  have hg : AuxNs1569 (aux_sym_7514 _ h2 h0) k k := of_linear_map_zmod_lem h2 h0 fun l => by
    by_cases hl : l ∈ s
    · rw [LinearMap.comp_apply, aux_eq_lem_15397 (aux_mem_lem_994 (S := ↑s) hl)]
      exact hk l hl
    · rw [LinearMap.comp_apply, aux_eq_zero_lem_1350 (aux_mem_lem_994 (S := (↑s)ᶜ) hl), map_zero]
      exact zero_mem _
  convert (h.map hg (.inl hB)).aux_decl_178 (hB.map _) s using 1
  rw [← Submodule.map_comp]
  refine aux_eq_lem_31 fun v aux_sym_6589 => ?_
  have hv' := hs aux_sym_6589
  change f v = aux_decl_445 (↑s)ᶜ (v + (f ∘ₗ aux_decl_445 ↑s) v)
  rw [LinearMap.comp_apply, aux_eq_lem_15397 hv', map_add,
    aux_eq_zero_lem_1350 (by rwa [compl_compl]), zero_add, aux_eq_lem_15397 (fs hv')]
end AuxNs4544
end AuxNs2134
end aux_sym_4249.AuxNs4096
