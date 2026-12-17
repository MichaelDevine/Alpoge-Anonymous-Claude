module

public import Proofs.Measure.MeasureSubmodulePrime
public import Proofs.Submodule.SubmoduleLinearMapZmodIff

@[expose] public section

open Filter Finsupp
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

abbrev finsuppDef_45 (p m : ℕ) (S : Set ℕ) : aux_sym_10453 p m := Finsupp.supported _ _ S

theorem aux_iff_lem_612 {S : Set ℕ} {v : aux_sym_7019 p m} : v ∈ finsuppDef_45 p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem aux_mem_lem_994 {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (aux_sym_253 l : aux_sym_7019 p m) ∈ finsuppDef_45 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem aux_le_lem_7041 {S T : Set ℕ} (h : S ⊆ T) : finsuppDef_45 p m S ≤ finsuppDef_45 p m T := Finsupp.supported_mono h

theorem le_of_linear_map_zmod_lem {S : Set ℕ} {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} {N : aux_sym_10453 p m}
    (h : ∀ l ∈ S, f (aux_sym_253 l) ∈ N) : (finsuppDef_45 p m S).map f ≤ N := by
  rw [finsuppDef_45, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem aux_eq_lem_31 {B : aux_sym_10453 p m} {f g : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem finset_le_lem_25 {B : aux_sym_10453 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ finsuppDef_45 p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v aux_sym_6589 => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support aux_sym_6589))

theorem aux_lem_2351 (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def aux_decl_445 (S : Set ℕ) [DecidablePred (· ∈ S)] : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem aux_eq_lem_5980 (S : Set ℕ) [DecidablePred (· ∈ S)] (v : aux_sym_7019 p m) (l : ℕ) :
    aux_decl_445 S v l = if l ∈ S then v l else 0 := rfl

theorem aux_eq_lem_15397 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : aux_sym_7019 p m} (h : v ∈ finsuppDef_45 p m S) : aux_decl_445 S v = v := by
  ext l
  rw [aux_eq_lem_5980]
  split_ifs with hl
  · rfl
  · exact (aux_iff_lem_612.1 h l hl).symm

theorem aux_eq_zero_lem_1350 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : aux_sym_7019 p m} (h : v ∈ finsuppDef_45 p m Sᶜ) : aux_decl_445 S v = 0 := by
  ext l
  rw [aux_eq_lem_5980]
  split_ifs with hl
  · exact aux_iff_lem_612.1 h l (not_not.2 hl)
  · rfl

theorem aux_eq_lem_5413 (a : ℕ) (v : aux_sym_7019 p m) (l : ℕ) : aux_sym_3763 a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [aux_sym_3763, h]

def aux_sym_7514 (φ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (aux_sym_253 l) = 0) :
    aux_sym_2902 p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change aux_sym_253 l + φ (aux_sym_253 l) = aux_sym_253 l
      rw [hl, add_zero]⟩

theorem of_linear_map_zmod_lem {φ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (aux_sym_253 l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (aux_sym_253 l) ∈ finsuppDef_46 p m k (k l)) :
    AuxNs1569 (aux_sym_7514 φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ finsuppDef_46 p m k c, φ v ∈ finsuppDef_46 p m k c := fun v aux_sym_6589 =>
    le_of_linear_map_zmod_lem (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, aux_sym_6589, rfl⟩
  refine le_antisymm ?_ fun v aux_sym_6589 => ⟨v - φ v, sub_mem aux_sym_6589 (hφ v aux_sym_6589), ?_⟩
  · rintro _ ⟨v, aux_sym_6589, rfl⟩
    exact add_mem aux_sym_6589 (hφ v aux_sym_6589)
  · exact (aux_sym_7514 φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_lem_16268 {N N' : aux_sym_10453 p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace AuxNs2134
namespace AuxNs4544
variable {k k' : ℕ →₀ ℤ} {B : aux_sym_10453 p m}

theorem congr (hB : B.FG) (e : B ≤ finsuppDef_45 p m {l | k l = k' l}) (h : X.AuxNs4544 k B) : X.AuxNs4544 k' B := by
  have h0 : X.AuxNs4544 (k' - k) B := aux_lem_2017 (.inl hB) <| aux_lem_14350 (c := 0) <|
    e.trans <| aux_le_lem_7041 fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem aux_decl_178 (hB : B.FG) (h : X.AuxNs4544 k B) (s : Finset ℕ) : X.AuxNs4544 k (B.map (aux_decl_445 (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (aux_decl_445 (↑(∅ : Finset ℕ))ᶜ : aux_sym_7019 p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [aux_eq_lem_5980]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (aux_decl_445 (↑(insert a s))ᶜ : aux_sym_7019 p m →ₗ[_] _) = aux_sym_3763 a ∘ₗ aux_decl_445 (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [aux_eq_lem_5980, aux_eq_lem_5413, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine aux_iff_lem_612.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [aux_eq_lem_5413, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem aux_sym_23 (hB : B.FG) (h : X.AuxNs4544 k B) (s : Finset ℕ) : X.AuxNs4544 k (B ⊓ finsuppDef_45 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [finsuppDef_45] using h
  | insert a s _ ih =>
    have e : B ⊓ finsuppDef_45 p m (↑(insert a s))ᶜ = B ⊓ finsuppDef_45 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, aux_iff_lem_612, aux_iff_lem_1533, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.aux_decl_208 (aux_lem_16268 hB inf_le_left) a).congr (aux_lem_16268 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, aux_sym_6589⟩
    refine aux_iff_lem_612.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ aux_iff_lem_1533.1 aux_sym_6589
    · exact absurd (Finsupp.erase_ne hla) hl

theorem of_finset_lem_254 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ finsuppDef_45 p m s) {f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m}
    (hf : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_45 p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (aux_sym_253 l) ∈ finsuppDef_46 p m k (k l)) (h : X.AuxNs4544 k B) :
    X.AuxNs4544 k (B.map f) := by
  set φ : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := f ∘ₗ aux_decl_445 (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (aux_sym_253 l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, aux_eq_zero_lem_1350 (aux_mem_lem_994 hl), map_zero]
  have on : ∀ v ∈ finsuppDef_45 p m s, φ v = f v := fun v aux_sym_6589 => by rw [hφ, LinearMap.comp_apply, aux_eq_lem_15397 aux_sym_6589]
  have im : ∀ v, φ v ∈ finsuppDef_45 p m (↑s)ᶜ := fun v =>
    le_of_linear_map_zmod_lem hf ⟨aux_decl_445 (↑s) v, aux_iff_lem_612.2 fun l hl => by rw [aux_eq_lem_5980, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, aux_eq_zero_lem_1350 (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (aux_sym_253 l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (aux_sym_253 l) ∈ finsuppDef_46 p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (aux_mem_lem_994 hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.AuxNs4544 k ((B.map (LinearMap.id + φ)).map (aux_decl_445 (↑s)ᶜ)) :=
    (h.map (of_linear_map_zmod_lem h2 h0 hk') (.inl hB)).aux_decl_178 (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine aux_eq_lem_31 (fun v aux_sym_6589 => ?_) ▸ key
  change aux_decl_445 (↑s)ᶜ (v + φ v) = f v
  rw [map_add, aux_eq_lem_15397 (im v), aux_eq_zero_lem_1350 (by simpa using hs aux_sym_6589), zero_add, on v (hs aux_sym_6589)]
end AuxNs4544
end AuxNs2134
end aux_sym_4249.AuxNs4096
