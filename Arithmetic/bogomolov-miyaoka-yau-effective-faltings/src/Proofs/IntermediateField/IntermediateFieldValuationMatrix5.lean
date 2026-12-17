import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHomLe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs3500
open scoped NNReal Classical

theorem aux_sym_5192 : auxDef_3625 := by
  intro k aux_sym_3262 L Ω _ _ _ t hB r ν P a hν ha
  have aux_sym_6281 := k.aux_sym_5298 hB
  obtain ⟨N, r', e, h_step_26873, aux_sym_8683, -⟩ := hν.2
  obtain ⟨k₀, hk⟩ := aux_sym_3262.fld_2839 L Ω t hB (Fin (r + 1) → Ω) ν ⊤ hν
  obtain ⟨A, hA⟩ := hk k₀ le_rfl
  have aux_sym_8282 : ∀ v : Fin (r + 1) → Ω, ∃ α : Fin r' → Ω, ∑ i, α i • e i = v := fun v =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (h_step_26873 ▸ Submodule.mem_top)
  choose co aux_sym_8282 using aux_sym_8282
  obtain ⟨N', hNN', hN'⟩ : ∃ N' : AuxNs345 L t, N.1 ≤ N'.1 ∧ ∀ v ∈ A ∪ P, ∀ i, co v i ∈ N'.1 := by
    obtain ⟨N', h1, h2, -⟩ := aux_sym_6281.level N ((A ∪ P).biUnion fun v => Finset.univ.image (co v))
    exact ⟨N', h1, fun v aux_sym_6589 i => h2 _ (Finset.mem_biUnion.2 ⟨v, aux_sym_6589, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
  obtain ⟨s, hs⟩ := aux_sym_6281.finite N' (fun b => b.1 a = 1) ⟨a, ha, fun b hb => hb⟩
  obtain ⟨b₀⟩ := k.aux_lem_18890 hB
  have aux_sym_9449 : t ≠ 0 := hB.trans.ne_zero
  let τ : aux_sym_3292 L t → Ω := fun b => if b.1 t ≤ 1 then 1 else t ^ k₀
  have h_step_31128 : ∀ b, τ b ≠ 0 := fun b => by
    dsimp only [τ]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ aux_sym_9449
  have hτ : ∀ b : aux_sym_3292 L t, b.1 (τ b) = max 1 (b.1 t) ^ k₀ := fun b => by
    dsimp only [τ]
    split_ifs with h
    · simp [max_eq_left h]
    · rw [map_pow, max_eq_right (not_le.1 h).le]
  have hpos : ∀ b : aux_sym_3292 L t, 0 < max 1 (b.1 t) ^ k₀ := fun b =>
    pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hQ : ∀ (b : aux_sym_3292 L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1 := fun b q => by
    rw [aux_lem_143 (hν.1 b), map_inv₀, hτ, inv_mul_le_iff₀ (hpos b), mul_one]
    exact ((hA b).1 q q.2).2
  have hgen : ∀ (b : aux_sym_3292 L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) := by
    intro b v aux_sym_6589
    obtain ⟨c, hc, h_step_8070⟩ := (hA b).2 (τ b • v) Submodule.mem_top
      (by rw [aux_lem_143 (hν.1 b), hτ]; exact mul_le_of_le_one_right' aux_sym_6589)
    refine ⟨fun q => c q, fun q => hc q, ?_⟩
    have hv' : v = (τ b)⁻¹ • (τ b • v) := by rw [smul_smul, inv_mul_cancel₀ (h_step_31128 b), one_smul]
    rw [hv', h_step_8070, Finset.smul_sum, Finset.sum_coe_sort A (fun q => c q • ((τ b)⁻¹ • q))]
    exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
  have hunit : ∀ (b : aux_sym_3292 L t) (p : Fin (r + 1) → Ω), p ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ ν b (c • p) = 1 :=
    fun b p hp => aux_lem_47 (hν.1 b) hp
  choose! cn h_step_47034 aux_sym_7077 using hunit
  have h_step_13455 : (Pi.single 0 1 : Fin (r + 1) → Ω) ≠ 0 := by
    intro h
    simpa using congr_fun h 0
  let Con : Finset (aux_sym_3292 L t × (Fin (r + 1) → Ω)) :=
    insert (b₀, cn b₀ (Pi.single 0 1) • Pi.single 0 1)
      ((s ×ˢ P.filter (· ≠ 0)).image fun x => (x.1, cn x.1 x.2 • x.2))
  have h_step_23767 : ∀ x ∈ Con, ν x.1 x.2 = 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact aux_sym_7077 b₀ _ h_step_13455
    · obtain ⟨⟨b, p⟩, hmem, rfl⟩ := Finset.mem_image.1 hx
      exact aux_sym_7077 b p (Finset.mem_filter.1 (Finset.mem_product.1 hmem).2).2
  obtain ⟨h, hη, h_step_2341⟩ := aux_lem_3207 k hB hν.1 e N' A co aux_sym_8282 (fun v aux_sym_6589 => hN' v (Finset.mem_union_left _ aux_sym_6589))
    τ hQ hgen Con h_step_23767 r le_rfl
  have hli : LinearIndependent Ω h := by
    have h1 := (h_step_2341 _ (Finset.mem_insert_self _ _)).lin_indep_lem
    have h2 : LinearIndependent Ω (fun j => (τ b₀)⁻¹ • h j) := by
      simpa using h1.comp Fin.succ (Fin.succ_injective _)
    have h3 := h2.units_smul (fun _ => Units.mk0 (τ b₀) (h_step_31128 b₀))
    convert h3 using 1
    funext j
    simp [Units.smul_def, smul_smul, h_step_31128 b₀]
  have aux_sym_8036 : Submodule.span Ω (Set.range h) ≠ ⊤ := by
    intro htop
    have h1 : finrank Ω (Submodule.span Ω (Set.range h)) ≤ r := by
      simpa [Set.finrank] using finrank_range_le_card (R := Ω) h
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span Ω (Set.range h) := by
    by_contra hc
    exact aux_sym_8036 (eq_top_iff.2 fun x _ => not_not.1 fun hx => hc ⟨x, hx⟩)
  refine ⟨Matrix.of (Fin.snoc h w), ?_, ?_⟩
  · have h_step_21558 : LinearIndependent Ω (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) :=
      linearIndependent_finSnoc.2 ⟨hli, hw⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of (Fin.snoc h w))).1 h_step_21558)).ne_zero
  intro b' hb' p hp v aux_sym_6589
  have h_step_16847 : (fun i : Fin r => Matrix.of (Fin.snoc h w) i.castSucc) = h := by
    funext i
    show (Fin.snoc h w : Fin (r + 1) → Fin (r + 1) → Ω) i.castSucc = h i
    simp
  rw [h_step_16847] at aux_sym_6589
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 aux_sym_6589
  obtain ⟨b, hbs, h_step_44515⟩ := (hs b').resolve_left hb'
  obtain ⟨γ, hγ⟩ := aux_sym_6281.conj N' b b' fun x hx => (h_step_44515 x hx).symm
  have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have aux_sym_4717 := aux_sym_8683 (aux_decl_171 hNN' γ) b b' fun x => by rw [eq_of_alg_hom_lem_133]; exact hγ x
  choose η h_step_5579 h_step_19185 using hη
  have h_step_13302 : ∀ n, co p n ∈ N'.1 := hN' p (Finset.mem_union_right _ hp)
  have h_step_31584 : ∀ d' : Fin r → Ω, p + ∑ j, d' j • h j = ∑ n, (co p n + ∑ j, d' j * η j n) • e n := by
    intro d'
    simp only [h_step_19185, add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, Finset.smul_sum, aux_sym_8282 p]
    rw [Finset.sum_comm]
  have e1 : ν b' p = ν b p := by
    conv_lhs => rw [← aux_sym_8282 p]
    rw [aux_sym_4717]
    congr 1
    conv_rhs => rw [← aux_sym_8282 p]
    exact Finset.sum_congr rfl fun n _ => by rw [eq_of_alg_hom_lem_133, hfix _ (h_step_13302 n)]
  have e2 : ν b' (p + ∑ j, d j • h j) = ν b (p + ∑ j, γ (d j) • h j) := by
    rw [h_step_31584 d, aux_sym_4717, h_step_31584 fun j => γ (d j)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [eq_of_alg_hom_lem_133, map_add, map_sum, map_mul, hfix _ (h_step_13302 n), hfix _ (h_step_5579 _ n)]
  rw [e1, e2]
  by_cases hp0 : p = 0
  · rw [hp0, aux_eq_zero_lem_1423 (hν.1 b)]
    exact zero_le
  have hx : (b, cn b p • p) ∈ Con := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(b, p), Finset.mem_product.2 ⟨hbs, Finset.mem_filter.2 ⟨hp, hp0⟩⟩, rfl⟩)
  have hmem : cn b p • ∑ j, γ (d j) • h j ∈ Submodule.span Ω (Set.range fun j => (τ b)⁻¹ • h j) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    have : h j = τ b • ((τ b)⁻¹ • h j) := by rw [smul_smul, mul_inv_cancel₀ (h_step_31128 b), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h4 := AuxNs3500.AuxNs3290.le_of_submodule_lem_55 (h_step_2341 _ hx) hmem
  rw [← smul_add, aux_lem_143 (hν.1 b), aux_lem_143 (hν.1 b)] at h4
  exact le_of_mul_le_mul_left h4 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_step_47034 b p hp0)))

end aux_sym_5167.AuxNs6225.AuxNs18
