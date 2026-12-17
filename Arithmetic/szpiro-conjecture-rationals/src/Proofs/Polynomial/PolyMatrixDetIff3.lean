module

public import Proofs.Polynomial.PolyMatrixDet23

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
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      aux_sym_212 z (R - i + if i < j then 1 else 0) := fun i => aux_eq_lem_10181 z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [AuxNs4727.aux_decl_164, aux_eq_lem_10181 z (m := R - j + 1) (by simp), aux_iff_lem_1491]
  simp only [e, iff_of_matrix_lem_36, aux_eq_lem_2388]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (aux_iff_lem_857 _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (aux_iff_lem_857 _ x).2 hx'⟩, rfl⟩, h⟩

theorem le_of_matrix_lem_198 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    aux_sym_212 z (R - j + 1) ≤ 𝔟.aux_decl_164 g z R j := (aux_eq_lem_10181 z (by simp)).ge.trans le_sup_right

theorem aux_le_lem_5037 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.aux_decl_164 g z R j ≤ aux_sym_212 z (R - j) := aux_le_lem_9455 fun w hw => by
  obtain ⟨x, -, hx, h⟩ := aux_iff_lem_1234.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (aux_lem_11169 (aux_lem_13597 z (by omega)) h) (by simpa using hx j)

theorem i_sup_eq_of_matrix_lem_2 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [aux_eq_lem_10181 c.z' (m := -(c.R - j)) (by simp)]

variable {c : AuxNs66 M}

theorem aux_iff_lem_755 {w : M.W} : w ∈ (aux_sym_124 𝔟 g c).aux_sym_241 ↔ ∃ x ∈ (𝔟.aux_sym_3864 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (aux_sym_212 c.z (c.R - i)).aux_sym_241) ∧ sumDef_129 c _ c.R x = w :=
  (aux_iff_lem_1583 (aux_le_lem_6196 _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, aux_lem_5941.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, aux_lem_5941.2 hx'⟩, e⟩⟩

private theorem aux_le_lem_10634 (j : Fin (2 * c.R + 1)) :
    𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j)) ≤ (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) := by
  rw [i_sup_eq_lem_53]
  refine le_iSup_of_le (-(c.R - j)) (aux_le_lem_9455 fun w hw => ?_)
  have hw₀ : w ∈ (aux_sym_212 c.z (c.R - j)).aux_sym_241 := aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := aux_iff_lem_1234.1 hw.1
  have ht : sumDef_129 c _ c.R x ∈ (aux_sym_212 c.z' (-(c.R - j))).aux_sym_241 := aux_iff_lem_1702.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact aux_sym_6552 hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [aux_lem_16842]
      exact aux_iff_lem_744.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : aux_sym_297 c (c.R - j) (sumDef_129 c _ c.R x) = w := by
    rw [aux_lem_16842, ← aux_eq_lem_15767 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact aux_iff_lem_744.1 h _ (by omega)
  refine aux_iff_lem_830.2 ⟨aux_iff_lem_1491.2 ⟨_, aux_iff_lem_830.2 ⟨aux_iff_lem_755.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact aux_lem_11169 (aux_lem_13597 _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact aux_mem_lem_848 ht
  · rwa [neg_neg]

private theorem aux_le_lem_8033 : (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) ≤ 𝔟.auxDef_6872 g c := by
  rw [i_sup_eq_lem_53, i_sup_eq_of_matrix_lem_2]
  refine iSup_le fun m => aux_le_lem_9455 fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := aux_iff_lem_1491.1 hw.1
  have hw₀ : w ∈ (aux_sym_212 c.z m).aux_sym_241 := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (aux_sym_212 c.z' (-m)).aux_sym_241 := ht.2
  replace h : w - t ∈ (aux_sym_212 c.z' (-(m - 1))).aux_sym_241 := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241 := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (aux_lem_11169 (aux_lem_13597 _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← aux_eq_lem_15767 hw₀ hw₁, hm.elim (aux_sym_8864 · w) (aux_sym_6552 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := aux_iff_lem_755.1 ht.1
  refine aux_lem_11169 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j))) j)
    (aux_iff_lem_830.2 ⟨aux_iff_lem_1234.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := aux_mem_lem_1949 (hx' i)
      rwa [← aux_lem_16842, aux_iff_lem_1702.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : aux_sym_297 c (c.R - j) (x j) = w := by
      rw [← aux_lem_16842, ← aux_eq_lem_15767 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact aux_iff_lem_1702.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact aux_mem_lem_1949 (hx' j)

theorem eq_of_matrix_lem_95 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    𝔟.auxDef_6872 g c = (swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c) :=
  le_antisymm ((i_sup_eq_of_matrix_lem_2 𝔟 g c).trans_le (iSup_le aux_le_lem_10634)) aux_le_lem_8033

theorem aux_eq_lem_5322 (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M) : aux_sym_3844.aux_sym_6360 (𝔟.auxDef_6872 g c) = 𝔟.aux_sym_332 := by
  rw [eq_of_matrix_lem_95, AuxNs66.aux_eq_lem_15836, aux_eq_lem_6577 𝔟 hg]

theorem aux_lem_4314 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) :
    aux_sym_6440.AuxNs6352 c.z c.z' (𝔟.auxDef_6872 g c) := by
  rw [eq_of_matrix_lem_95]
  exact aux_iff_lem_555.1 ((swap c).aux_lem_19189 _)

theorem aux_eq_lem_6542 (𝔟 : AuxNs4727 M) (g : Matrix (Fin 2) (Fin 2) K) (c : AuxNs66 M) (j : Fin (2 * c.R + 1)) :
    (𝔟.auxDef_6872 g c ⊓ aux_sym_212 c.z (c.R - j)) ⊔ aux_sym_212 c.z (c.R - j + 1) = 𝔟.aux_decl_164 g c.z c.R j := by
  have part : 𝔟.auxDef_6872 g c ≤ (𝔟.aux_decl_164 g c.z c.R j).linearMapComapDef_2 (aux_decl_110 c (c.R - j)) := by
    rw [i_sup_eq_of_matrix_lem_2]
    refine iSup_le fun i => aux_le_lem_9455 fun w hw => aux_iff_lem_1065.2 ?_
    rw [aux_eq_lem_2423, ← aux_eq_lem_15767 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [aux_eq_lem_2514, aux_eq_lem_15767 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [aux_eq_zero_lem_1608 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (aux_le_lem_9455 fun w hw => ?_) (le_of_matrix_lem_198 𝔟 g c.z c.R j)) (aux_le_lem_9455 fun w hw => ?_)
  · rw [← sub_add_cancel w (aux_sym_297 c (c.R - j) w)]
    exact Submodule.add_mem _ (aux_lem_11169 (le_of_matrix_lem_198 𝔟 g c.z c.R j) (aux_mem_lem_1949 hw.2)) (aux_lem_11169 part hw.1)
  · have h := aux_mem_lem_1949 (aux_lem_11169 (aux_le_lem_5037 𝔟 g c.z j) hw)
    refine aux_iff_lem_1491.2 ⟨_, aux_iff_lem_830.2 ⟨?_, aux_mem_lem_2020 c _ w⟩, h⟩
    rw [i_sup_eq_of_matrix_lem_2]
    refine aux_lem_11169 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.aux_decl_164 g c.z c.R j ⊓ aux_sym_212 c.z' (-(c.R - j))) j)
      (aux_iff_lem_830.2 ⟨?_, aux_mem_lem_2584 c _ w⟩)
    rw [← sub_sub_cancel w (aux_sym_297 c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (aux_lem_11169 (le_of_matrix_lem_198 𝔟 g c.z c.R j) h)

end aux_sym_10033.AuxNs1315
end aux_sym_4249
