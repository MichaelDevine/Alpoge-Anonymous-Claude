import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs490

open CoreArithmeticNs3662
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def polynomial_rings_mem_lem_2 (s : ι → F) (l : ι → L) : F := ∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i

lemma combinatorics_graph_eq_lem_6112 (s : ι → F) (l l' : ι → L) : polynomial_rings_mem_lem_2 Ω s (l + l') = polynomial_rings_mem_lem_2 Ω s l + polynomial_rings_mem_lem_2 Ω s l' := by
  simp [polynomial_rings_mem_lem_2, IsAbelianHeightsLePred24, add_mul, Finset.sum_add_distrib]

lemma convex_measure_eq_of_zmod_lem_578 (s : ι → F) (c : L) (l : ι → L) : polynomial_rings_mem_lem_2 Ω s (c • l) = IsAbelianHeightsLePred24 Ω c * polynomial_rings_mem_lem_2 Ω s l := by
  simp [polynomial_rings_mem_lem_2, IsAbelianHeightsLePred24, Finset.mul_sum, mul_assoc]

lemma combinatorics_graph_eq_lem_618 (s : ι → F) (j : ι) : polynomial_rings_mem_lem_2 Ω s (Pi.single j (1 : L)) = s j := by
  simp [polynomial_rings_mem_lem_2, IsAbelianHeightsLePred24, Pi.single_apply]

variable (L Ω) in
def submoduleDef_314 (s : ι → F) (P : F → Prop) (h0 : P 0) (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b))
    (supp_deg_mem_lem : ∀ (c : L) a, P a → P (IsAbelianHeightsLePred24 Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (polynomial_rings_mem_lem_2 Ω s l)}
  zero_mem' := by simpa [polynomial_rings_mem_lem_2, IsAbelianHeightsLePred24] using h0
  add_mem' := fun {a b} ha hb => by
    show P (polynomial_rings_mem_lem_2 Ω s (a + b))
    rw [combinatorics_graph_eq_lem_6112]
    exact matrix_linear_le_lem_250 _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (polynomial_rings_mem_lem_2 Ω s (c • l))
    rw [convex_measure_eq_of_zmod_lem_578]
    exact supp_deg_mem_lem c _ hl

lemma matrix_linear_eq_lem_888 (s : ι → F) (P : F → Prop) (h0 : P 0) (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b))
    (supp_deg_mem_lem : ∀ (c : L) a, P a → P (IsAbelianHeightsLePred24 Ω c * a)) (v : ι → L) (core_arithmetic_eq_lem_15176 : ¬ P (polynomial_rings_mem_lem_2 Ω s v)) :
    ConvexMeasureNs2124 L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := submoduleDef_314 L Ω s P h0 matrix_linear_le_lem_250 supp_deg_mem_lem) (v := v) core_arithmetic_eq_lem_15176
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ submoduleDef_314 L Ω s P h0 matrix_linear_le_lem_250 supp_deg_mem_lem from hP))

variable (L) in
lemma matrix_linear_eq_lem_1110 (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (polynomial_rings_mem_lem_2 Ω s l)) : ConvexMeasureNs2124 L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma combinatorics_graph_eq_of_prime_lem_84 {s : ι → F} {p p' : F → Prop} (h : ConvexMeasureNs2124 L Ω s p) (h' : ConvexMeasureNs2124 L Ω s p') :
    ConvexMeasureNs2124 L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [IsConvexMeasureExistsPred82, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma witt_subspace_prop_lem_466 {s : ι → F} {p p' : F → Prop} (h : ConvexMeasureNs2124 L Ω s p) (hp : ∀ q, p q → p' q) :
    ConvexMeasureNs2124 L Ω s p' := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, h⟩ := h
  exact ⟨Z, IsConvexMeasureExistsPred82, fun l hl => hp _ (h l hl)⟩

lemma matrix_linear_mem_lem_1724 {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, ConvexMeasureNs2124 L Ω s (p V)) : ConvexMeasureNs2124 L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact matrix_linear_eq_lem_1110 L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine witt_subspace_prop_lem_466 (combinatorics_graph_eq_of_prime_lem_84 (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def submoduleDef_140 (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma matrix_linear_prop_lem_2454 [Infinite L] (s : ι → F) (p : F → Prop) (h : ConvexMeasureNs2124 L Ω s p) :
    ∃ l : ι → L, p (polynomial_rings_mem_lem_2 Ω s l) := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, hp⟩ := h
  have htop : ⊤ ∉ Z.image (submoduleDef_140 L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz IsConvexMeasureExistsPred82)
    have hmem : Pi.single j (1 : L) ∈ submoduleDef_140 L z := he ▸ Submodule.mem_top
    exact hj (by simpa [submoduleDef_140, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨submoduleDef_140 L z, Finset.mem_image_of_mem _ hz, h0⟩

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs490

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open CoreArithmeticNs3662 ArtinGaloisNs490
open scoped Classical

theorem matrix_linear_eq_lem_13552 : IsArtinGaloisEqPred810 := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => matrix_linear_prop_lem_2454 s p hp, fun hs 𝒱 val_fld_1804 => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have coeff_ne_zero_of_val_lem : ConvexMeasureNs2124 L Ω s fun q => q ≠ 0 :=
    matrix_linear_eq_lem_888 (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [combinatorics_graph_eq_lem_618]; exact hj)
  refine witt_subspace_prop_lem_466 (combinatorics_graph_eq_of_prime_lem_84 coeff_ne_zero_of_val_lem (matrix_linear_mem_lem_1724 s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (IsAbelianHeightsLePred24 Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (val_fld_1804 V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : ConvexMeasureNs2124 L Ω s fun q => ¬ V.valuation q < m :=
    matrix_linear_eq_lem_888 s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [combinatorics_graph_eq_lem_618, ← matrix_linear_eq_zero_lem_1390]; exact lt_irrefl _)
  have hle : ConvexMeasureNs2124 L Ω s fun q => V.valuation q ≤ m :=
    matrix_linear_eq_lem_1110 L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact witt_subspace_prop_lem_466 (combinatorics_graph_eq_of_prime_lem_84 hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end Arithmetic2.Parshin.ArtinGaloisNs2
