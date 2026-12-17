module

public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10020
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem aux_lem_19767 (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ aux_sym_6129 z n) (h₂ : 0 ≤ aux_sym_6129 z n') : aux_sym_5591 n n' z :=
  le_antisymm (aux_le_lem_7342 h z) (add_nonneg h₁ h₂)
theorem aux_le_lem_7823 (h₁ : 0 ≤ aux_sym_6129 z x) (h₂ : 0 ≤ aux_sym_6129 z y) : 0 ≤ aux_sym_6129 z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (aux_lem_27896 z x y)

def AuxNs5286 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, aux_sym_5591 q.1 q.2 z
def AuxNs4442 (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ AuxNs5286 S x ∧ AuxNs5286 S x' ∧ ∀ z, AuxNs5286 S z → aux_sym_5591 x x' z}
structure AuxNs958 (S : Set (X × X)) : Prop where
  aux_sym_2786 : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  aux_sym_10934 : ∀ q ∈ S, AuxNs5286 S q.1 ∧ AuxNs5286 S q.2

theorem AuxNs4442.aux_sym_4773 (hx : x ∈ AuxNs4442 S) : AuxNs5286 S x := hx.choose_spec.2.1
theorem AuxNs4442.aux_lem_27896 (hx : x ∈ AuxNs4442 S) (hy : AuxNs5286 S y) (hz : AuxNs5286 S z) : aux_sym_6129 z (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [aux_sym_7494, aux_sym_5591.aux_lem_27896 o (k y hy) (k z hz), add_comm]
theorem AuxNs4442.aux_lem_58 (hx : x ∈ AuxNs4442 S) (hy : AuxNs5286 S y) (hz : AuxNs5286 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [aux_sym_7494 x (y ⊞₂ z), aux_sym_7494 y z, aux_sym_5591.aux_lem_58 o (k z hz) (k y hy), aux_sym_7494 z, aux_sym_7494 x y]

namespace AuxNs958
variable (h : AuxNs958 S)
include h
theorem aux_sym_208 (hn : (n, n') ∈ S) : n ∈ AuxNs4442 S :=
  ⟨n', h.aux_sym_2786 _ hn, (h.aux_sym_10934 _ hn).1, (h.aux_sym_10934 _ hn).2, fun _ hz => hz _ hn⟩
theorem aux_lem_30270 (hx : AuxNs5286 S x) (hy : AuxNs5286 S y) : AuxNs5286 S (x ⊞₂ y) :=
  fun q hq => aux_sym_5591.box (h.aux_sym_2786 q hq) (hx q hq) (hy q hq)
theorem aux_lem_3518 : AuxNs938 (AuxNs4442 S) where
  zero := ⟨0, aux_sym_4274 0, fun q _ => aux_lem_28813 _ _, fun q _ => aux_lem_28813 _ _, fun z _ => by simp [aux_sym_5591]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', aux_lem_20007 o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).aux_lem_238 a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', h_step_55211, aux_sym_10871, ky', aux_sym_1371⟩ =>
    have sum := aux_lem_24100 h_step_55211 o (aux_sym_1371 x k) (aux_sym_1371 x' k')
    ⟨x' ⊞₂ y', sum.1, h.aux_lem_30270 k aux_sym_10871, h.aux_lem_30270 k' ky', fun z hz => sum.2 z (aux_sym_1371 z hz) (c z hz)⟩
  add _ hx _ hy _ hz := AuxNs4442.aux_lem_27896 hx (AuxNs4442.aux_sym_4773 hy) (AuxNs4442.aux_sym_4773 hz)
theorem aux_eq_zero_lem_1619 (hz : AuxNs5286 S z) : aux_sym_1256.AuxNs5943 {x | x ∈ AuxNs4442 S ∧ aux_sym_6129 z x = 0} where
  zero := ⟨h.aux_lem_3518.zero, aux_eq_zero_lem_235 z⟩
  smul a x hx := ⟨h.aux_lem_3518.smul a x hx.1, by rw [eq_of_nnreal_lem_359, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.aux_lem_3518.box x hx.1 y hy.1, by
    rw [AuxNs4442.aux_lem_27896 hx.1 (AuxNs4442.aux_sym_4773 hy.1) hz, hx.2, hy.2, add_zero]⟩
end AuxNs958

end aux_sym_4249.aux_sym_10020
