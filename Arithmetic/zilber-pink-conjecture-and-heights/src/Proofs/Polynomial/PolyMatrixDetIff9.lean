module
public import Proofs.Polynomial.PolyMatrixDet55

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : AuxNs4727 M}

theorem aux_iff_lem_1234 {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.aux_decl_164 g z R j).aux_sym_241 ↔ ∃ x ∈ (𝔟.aux_sym_3864 g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (aux_sym_212 z (R - i + if i < j then 1 else 0)).aux_sym_241) ∧
        w - x j ∈ (aux_sym_212 z (R - j + 1)).aux_sym_241 := by
  unfold AuxNs4727.aux_decl_164
  simp only [aux_iff_lem_1491, iff_of_matrix_lem_36, aux_iff_lem_49, aux_iff_lem_857, aux_iff_lem_1499, aux_eq_lem_2388, aux_sym_212, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem le_of_matrix_lem_198 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    aux_sym_212 z (R - j + 1) ≤ 𝔟.aux_decl_164 g z R j := by
  unfold AuxNs4727.aux_decl_164
  simp only [aux_sym_212, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem aux_le_lem_5037 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.aux_decl_164 g z R j ≤ aux_sym_212 z (R - j) := by
  refine aux_le_lem_9455 fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := aux_iff_lem_1234.1 hw
  have h := add_mem (by simpa using hx j)
      (aux_lem_11169 (aux_lem_13597 z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem i_sup_eq_of_matrix_lem_2 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j)) := by
  unfold AuxNs4727.auxDef_6872
  congr 1
  funext j
  rw [aux_sym_212]
  congr 2
  push_cast
  ring

variable {c : AuxNs66 M}

theorem aux_iff_lem_755 {w : M.W} : w ∈ (aux_sym_124 𝔟 g c).aux_sym_241 ↔ ∃ x ∈ (𝔟.aux_sym_3864 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (aux_sym_212 c.z (c.R - i)).aux_sym_241) ∧ sumDef_129 c _ c.R x = w := by
  unfold aux_sym_124
  rw [aux_iff_lem_1583 (aux_le_lem_6196 𝔟 (aux_sym_212 c.z))]
  simp only [aux_decl_349, aux_iff_lem_49, aux_lem_5941]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem aux_le_lem_3100 (j : Fin (2 * c.R + 1)) :
    𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j)) ≤ (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) := by
  rw [i_sup_eq_lem_53]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (aux_le_lem_9455 fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := aux_iff_lem_830.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := aux_iff_lem_1234.1 hwc
  have aux_sym_8976 : ∀ i : Fin (2 * c.R + 1), x i ∈ (aux_sym_212 c.z (c.R - i)).aux_sym_241 := fun i =>
    aux_lem_11169 (aux_lem_13597 c.z (by split_ifs <;> omega)) (hi i)
  have aux_sym_6589 : sumDef_129 c _ c.R x ∈ (aux_sym_212 c.z' (-(c.R - j))).aux_sym_241 := by
    unfold sumDef_129
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (aux_sym_212 c.z (c.R - i + 1)).aux_sym_241 := by simpa [hij] using hi i
      rw [aux_iff_lem_744.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact aux_lem_11169 (aux_lem_13597 c.z' (by omega)) (aux_mem_lem_2584 c _ _)
  have h_step_40064 : aux_sym_297 c (c.R - j) (sumDef_129 c _ c.R x) = w := by
    have h := aux_iff_lem_744.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [aux_lem_16842, ← h, aux_eq_lem_15767 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hwc) hw']
  have hd : w - sumDef_129 c _ c.R x ∈ (aux_sym_212 c.z' (-((c.R : ℤ) - j - 1))).aux_sym_241 := by
    have h := neg_mem (aux_mem_lem_848 aux_sym_6589)
    rwa [h_step_40064, neg_sub (sumDef_129 c _ c.R x)] at h
  refine aux_iff_lem_830.2 ⟨aux_iff_lem_1491.2 ⟨_, aux_iff_lem_830.2 ⟨aux_iff_lem_755.2 ⟨x, hx, aux_sym_8976, rfl⟩, aux_sym_6589⟩, ?_⟩, ?_⟩
  · show _ ∈ (aux_sym_212 c.z' _).aux_sym_241
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (aux_sym_212 c.z _).aux_sym_241
    rw [neg_neg]
    exact aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hwc

private theorem aux_le_lem_6578 : (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) ≤ 𝔟.auxDef_6872 g c := by
  rw [i_sup_eq_lem_53, i_sup_eq_of_matrix_lem_2]
  refine iSup_le fun m => ?_
  show ((aux_sym_124 𝔟 g c ⊓ aux_sym_212 c.z' m) ⊔ aux_sym_212 c.z' (m + 1)) ⊓ aux_sym_212 c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [aux_eq_lem_14655 c.aux_sym_3811 hm, aux_eq_lem_14655 c.aux_sym_3811 (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [aux_eq_lem_14655 c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (aux_le_lem_9455 fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := aux_iff_lem_830.1 hw
  obtain ⟨v, aux_sym_6589, hwv⟩ := aux_iff_lem_1491.1 hw
  obtain ⟨h_step_28090, h_step_27208⟩ := aux_iff_lem_830.1 aux_sym_6589
  obtain ⟨x, hx, aux_sym_8976, rfl⟩ := aux_iff_lem_755.1 h_step_28090
  have h_step_15546 : sumDef_129 c _ c.R x ∈ (aux_sym_212 c.z' (-(c.R - j))).aux_sym_241 := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine aux_iff_lem_830.2 ⟨aux_iff_lem_1234.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : aux_sym_297 c (c.R - i) (x i) = 0 := by
        rw [← aux_lem_16842 (c := c) (N := c.R) x i]
        exact aux_iff_lem_1702.1 h_step_15546 _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using aux_mem_lem_1949 (aux_sym_8976 i)
    · simpa using aux_sym_8976 i
  · refine aux_iff_lem_744.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [aux_iff_lem_744.1 hwz l (by omega), aux_iff_lem_744.1 (aux_sym_8976 j) l hl]
    · have h1 := aux_iff_lem_1702.1 (show w - sumDef_129 c _ c.R x ∈ (aux_sym_212 c.z' (-((c.R : ℤ) - j - 1))).aux_sym_241 by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, aux_lem_16842] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem h_step_27208 (aux_lem_11169 (aux_lem_13597 c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem aux_mem_lem_1279 (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.auxDef_6872 g c).aux_sym_241) :
    aux_sym_297 c (c.R - j) w ∈ (𝔟.aux_decl_164 g c.z c.R j).aux_sym_241 := by
  rw [i_sup_eq_of_matrix_lem_2] at hw
  refine aux_lem_11169 ?_ (aux_iff_lem_1848.2 ⟨w, hw, aux_eq_lem_2423 c _ w⟩)
  refine (Sub.aux_lem_23800 _).l_le (iSup_le fun i => (Sub.aux_lem_23800 _).le_u (aux_le_lem_9455 fun u hu => ?_))
  obtain ⟨v, aux_sym_6589, rfl⟩ := aux_iff_lem_1848.1 hu
  obtain ⟨hvc, hv'⟩ := aux_iff_lem_830.1 aux_sym_6589
  have aux_sym_6294 := aux_eq_lem_15767 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z i) hvc) hv'
  rw [aux_eq_lem_2423]
  by_cases hij : i = j
  · subst hij
    rwa [aux_sym_6294]
  · rw [← aux_sym_6294, aux_eq_zero_lem_1608 c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem eq_of_matrix_lem_95 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c = (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) :=
  le_antisymm (by rw [i_sup_eq_of_matrix_lem_2]; exact iSup_le aux_le_lem_3100) aux_le_lem_6578

theorem aux_eq_lem_5322 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M) : aux_sym_3844.aux_sym_6360 (𝔟.auxDef_6872 g c) = 𝔟.aux_sym_332 := by
  rw [eq_of_matrix_lem_95, AuxNs66.aux_eq_lem_15836, aux_eq_lem_6577 𝔟 hg]

theorem aux_lem_4314 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    aux_sym_6440.AuxNs6352 c.z c.z' (𝔟.auxDef_6872 g c) := by
  rw [eq_of_matrix_lem_95]
  exact aux_iff_lem_555.1 ((swap c).aux_lem_19189 _)

theorem aux_eq_lem_6542 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.auxDef_6872 g c ⊓ aux_sym_212 c.z (c.R - j)) ⊔ aux_sym_212 c.z (c.R - j + 1) = 𝔟.aux_decl_164 g c.z c.R j := by
  refine le_antisymm (sup_le (aux_le_lem_9455 fun w hw => ?_) (le_of_matrix_lem_198 𝔟 g c.z c.R j))
      (aux_le_lem_9455 fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := aux_iff_lem_830.1 hw
    have h := add_mem (aux_mem_lem_1279 j hw) (aux_lem_11169 (le_of_matrix_lem_198 𝔟 g c.z c.R j) (aux_mem_lem_1949 hwz))
    rwa [add_sub_cancel] at h
  · have hs := aux_mem_lem_1949 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hw)
    refine aux_iff_lem_1491.2 ⟨aux_sym_297 c (c.R - j) w, aux_iff_lem_830.2 ⟨?_, aux_mem_lem_2020 c _ w⟩, hs⟩
    rw [i_sup_eq_of_matrix_lem_2]
    refine aux_lem_11169 (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.aux_decl_164 g c.z c.R i ⊓ aux_sym_212 c.z' (-(c.R - i)))
        j) (aux_iff_lem_830.2 ⟨?_, aux_mem_lem_2584 c _ w⟩)
    have h := sub_mem hw (aux_lem_11169 (le_of_matrix_lem_198 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end aux_sym_10033.AuxNs1315
end aux_sym_4249
