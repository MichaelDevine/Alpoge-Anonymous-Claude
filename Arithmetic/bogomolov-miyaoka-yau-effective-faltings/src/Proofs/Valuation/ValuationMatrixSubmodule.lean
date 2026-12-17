import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs1254

open AuxNs6291
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def aux_sym_113 (s : ι → F) (l : ι → L) : F := ∑ i, aux_sym_2745 Ω (l i) * s i

lemma aux_sym_10549 (s : ι → F) (l l' : ι → L) : aux_sym_113 Ω s (l + l') = aux_sym_113 Ω s l + aux_sym_113 Ω s l' := by
  simp [aux_sym_113, aux_sym_2745, add_mul, Finset.sum_add_distrib]

lemma aux_sym_9718 (s : ι → F) (c : L) (l : ι → L) : aux_sym_113 Ω s (c • l) = aux_sym_2745 Ω c * aux_sym_113 Ω s l := by
  simp [aux_sym_113, aux_sym_2745, Finset.mul_sum, mul_assoc]

lemma aux_lem_3686 (s : ι → F) (j : ι) : aux_sym_113 Ω s (Pi.single j (1 : L)) = s j := by
  simp [aux_sym_113, aux_sym_2745, Pi.single_apply]

variable (L Ω) in
def submoduleDef_143 (s : ι → F) (P : F → Prop) (h0 : P 0) (aux_sym_1264 : ∀ a b, P a → P b → P (a + b))
    (aux_sym_2955 : ∀ (c : L) a, P a → P (aux_sym_2745 Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (aux_sym_113 Ω s l)}
  zero_mem' := by simpa [aux_sym_113, aux_sym_2745] using h0
  add_mem' := fun {a b} ha hb => by
    show P (aux_sym_113 Ω s (a + b))
    rw [aux_sym_10549]
    exact aux_sym_1264 _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (aux_sym_113 Ω s (c • l))
    rw [aux_sym_9718]
    exact aux_sym_2955 c _ hl

lemma aux_lem_2180 (s : ι → F) (P : F → Prop) (h0 : P 0) (aux_sym_1264 : ∀ a b, P a → P b → P (a + b))
    (aux_sym_2955 : ∀ (c : L) a, P a → P (aux_sym_2745 Ω c * a)) (v : ι → L) (aux_sym_6589 : ¬ P (aux_sym_113 Ω s v)) :
    AuxNs6603 L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := submoduleDef_143 L Ω s P h0 aux_sym_1264 aux_sym_2955) (v := v) aux_sym_6589
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ submoduleDef_143 L Ω s P h0 aux_sym_1264 aux_sym_2955 from hP))

variable (L) in
lemma aux_lem_2689 (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (aux_sym_113 Ω s l)) : AuxNs6603 L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma aux_lem_24616 {s : ι → F} {p p' : F → Prop} (h : AuxNs6603 L Ω s p) (h' : AuxNs6603 L Ω s p') :
    AuxNs6603 L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, aux_sym_5944, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [aux_sym_5944, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma aux_lem_15584 {s : ι → F} {p p' : F → Prop} (h : AuxNs6603 L Ω s p) (hp : ∀ q, p q → p' q) :
    AuxNs6603 L Ω s p' := by
  obtain ⟨Z, aux_sym_5944, h⟩ := h
  exact ⟨Z, aux_sym_5944, fun l hl => hp _ (h l hl)⟩

lemma mem_of_finset_lem_74 {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, AuxNs6603 L Ω s (p V)) : AuxNs6603 L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact aux_lem_2689 L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine aux_lem_15584 (aux_lem_24616 (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def submoduleDef_54 (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma aux_exists_lem_560 [Infinite L] (s : ι → F) (p : F → Prop) (h : AuxNs6603 L Ω s p) :
    ∃ l : ι → L, p (aux_sym_113 Ω s l) := by
  obtain ⟨Z, aux_sym_5944, hp⟩ := h
  have htop : ⊤ ∉ Z.image (submoduleDef_54 L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz aux_sym_5944)
    have hmem : Pi.single j (1 : L) ∈ submoduleDef_54 L z := he ▸ Submodule.mem_top
    exact hj (by simpa [submoduleDef_54, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨submoduleDef_54 L z, Finset.mem_image_of_mem _ hz, h0⟩

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs1254

namespace aux_sym_5167.AuxNs6225.AuxNs18

open AuxNs6291 AuxNs1254
open scoped Classical

theorem aux_sym_10630 : auxDef_5022 := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => aux_exists_lem_560 s p hp, fun hs 𝒱 aux_sym_3171 => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have aux_sym_8036 : AuxNs6603 L Ω s fun q => q ≠ 0 :=
    aux_lem_2180 (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [aux_lem_3686]; exact hj)
  refine aux_lem_15584 (aux_lem_24616 aux_sym_8036 (mem_of_finset_lem_74 s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (aux_sym_2745 Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (aux_sym_3171 V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : AuxNs6603 L Ω s fun q => ¬ V.valuation q < m :=
    aux_lem_2180 s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [aux_lem_3686, ← aux_sym_8999]; exact lt_irrefl _)
  have hle : AuxNs6603 L Ω s fun q => V.valuation q ≤ m :=
    aux_lem_2689 L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact aux_lem_15584 (aux_lem_24616 hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end aux_sym_5167.AuxNs6225.AuxNs18
