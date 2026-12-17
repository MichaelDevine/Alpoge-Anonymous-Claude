import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq5
import Proofs.IntermediateField.IntermediateFieldMatrixDet9

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs1243

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem eq_of_nnreal_lem_63 {ρ : ℕ} {ν : V → ℝ≥0} {e : Fin ρ → V} (he : AuxNs3290 b ν e) (i : Fin ρ) (z : Ω) :
    ν (z • e i) = b z := by
  have h := he (Pi.single i z)
  have hs : ∑ j, (Pi.single i z : Fin ρ → Ω) j • e j = z • e i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hs] at h
  rw [h]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup_of_le (Finset.mem_univ i) (by simp))
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

end AuxNs1243

theorem aux_sym_3162 : auxDef_2919 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs
    hd y hy
  classical
  have hpre := hP.model.pre
  have hR := o.aux_sym_3262.rings L Ω F t hB E.X b S M hpre
  have h_step_31245 := o.k.aux_sym_5632
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_step_54569 : ∀ β (z : Ω), b.1 z ≤ 1 → algebraMap Ω F z ∈ M.AuxStruct4 β := fun β z hz =>
    ((hR.2 β).2.2.1 _).2 fun V hV _ => hV z hz
  have h_step_2143 : ∀ β, ∀ a ∈ M.AuxStruct4 β, ∀ a' ∈ M.AuxStruct4 β, a * a' ∈ M.AuxStruct4 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => mul_mem (hV a ha) (hV a' ha')
  have h_step_51658 : ∀ β, ∀ a ∈ M.AuxStruct4 β, ∀ a' ∈ M.AuxStruct4 β, a - a' ∈ M.AuxStruct4 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sub_mem (hV a ha) (hV a' ha')
  have h_step_18564 : ∀ β (g : Fin ρ → F), (∀ j, g j ∈ M.AuxStruct4 β) → ∑ j, g j ∈ M.AuxStruct4 β := fun β g hg =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sum_mem fun j _ => hV _ (hg j)
  have h_step_37616 : ∀ j, η j ∈ E.X.R 2 0 := fun j => hE.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have h1 : aux_sym_5384 E.X 2 b.1 ((w i)⁻¹ • η i) = 1 := by simpa using AuxNs1243.eq_of_nnreal_lem_63 hA.on i 1
    have h_step_44196 : aux_sym_5384 E.X 2 b.1 0 = 0 := by simpa using AuxNs1243.eq_of_nnreal_lem_63 hA.on i 0
    rw [h0, inv_zero, zero_smul, h_step_44196] at h1
    exact zero_ne_one h1
  have aux_sym_7077 : ∀ i (z : Ω), aux_sym_5384 E.X 2 b.1 (z • η i) = b.1 (z * w i) := by
    intro i z
    have h := AuxNs1243.eq_of_nnreal_lem_63 hA.on i (z * w i)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one] at h
  have h_step_16797 : ∀ j, la j ≠ 0 := fun j h0 => by
    have := hs.size j
    rw [h0, map_zero] at this
    exact absurd this (by simp)
  have h_step_25479 : ∀ β ∈ P, la (io β) * w (io β) = ω := by
    intro β hβ
    have h := hs.node β hβ
    rw [hA.width β hβ, Algebra.smul_def, ← map_mul] at h
    exact (algebraMap Ω F).injective h
  have h_step_49023 : ∀ j, (∃ β ∈ P, io β = j) ∨ (la j = 1 ∧ w j = 1) := by
    intro j
    by_cases h : ∃ β ∈ P, io β = j
    · exact Or.inl h
    · push_neg at h
      exact Or.inr ⟨hs.one j h, hA.one j h⟩
  have h_step_39888 : ∀ β ∈ P, b.1 ω ≤ 1 := by
    intro β hβ
    have h := (hk.pow β hβ).2
    have h1 : M.v (S.aux_sym_2786 β).1 (M.par β) ≤ 1 := (hpre.par β).1.2.2
    have h3 : b.1 ω ^ N ≤ 1 := h ▸ pow_le_one' h1 _
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 h3
  have h_step_47721 : ∀ j, b.1 (la j * w j) ≤ 1 := by
    intro j
    rcases h_step_49023 j with ⟨β, hβ, rfl⟩ | ⟨h1, h_step_48525⟩
    · rw [h_step_25479 β hβ]; exact h_step_39888 β hβ
    · simp [h1, h_step_48525]
  set η₂ : Fin ρ → F := fun j => la j • η j with hη₂
  have hind : LinearIndependent Ω η₂ := by
    have := hE.ind.units_smul (fun j => Units.mk0 (la j) (h_step_16797 j))
    convert this using 1
    ext j
    simp [hη₂]
  have aux_sym_7472 : ∀ j, η₂ j ∈ algHomFinsetDef E.X b.1 M P ω := by
    intro j
    refine ⟨Submodule.smul_mem _ _ (h_step_37616 j), (aux_sym_7077 j (la j)).le.trans (h_step_47721 j), fun β hβ => ?_⟩
    obtain ⟨a, ha, a', ha', aux_sym_6589⟩ := hA.value β hβ j
    have hw' : algebraMap Ω F (w j) ≠ 0 := (map_ne_zero _).2 (hw0 j)
    refine ⟨if j = io β then la j * w j else 0, ?_, algebraMap Ω F (la j * w j) * a,
      h_step_2143 _ _ (h_step_54569 _ _ (h_step_47721 j)) _ ha, algebraMap Ω F (la j * w j) * a', h_step_2143 _ _ (h_step_54569 _ _ (h_step_47721 j)) _ ha', ?_⟩
    · split_ifs with hj
      · subst hj; rw [h_step_25479 β hβ]
      · simp
    · have e1 : η₂ j * M.gen E.X β ^ 2 - algebraMap Ω F (if j = io β then la j * w j else 0) =
          algebraMap Ω F (la j * w j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2 - if j = io β then 1 else 0) := by
        simp only [hη₂, Algebra.smul_def, map_mul, map_inv₀]
        split_ifs <;> simp only [map_mul, map_zero, sub_zero] <;> field_simp <;> ring
      rw [e1, aux_sym_6589]
      ring
  have hcov : ∀ q ∈ algHomFinsetDef E.X b.1 M P ω, ∃ aux_sym_4684 : Fin ρ → Ω, (∀ i, b.1 (aux_sym_4684 i) ≤ 1) ∧ q = ∑ i, aux_sym_4684 i • η₂ i := by
    rintro q ⟨hq, hn, h_step_22709⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range η)
      by rw [hE.span]; exact hq)
    have hsum : ∑ i, a i • η i = ∑ i, (a i * w i) • ((w i)⁻¹ • η i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one]
    have hb1 : ∀ i, b.1 (a i * w i) ≤ 1 := fun i => by
      have h := hA.on (fun i => a i * w i)
      rw [← hsum] at h
      exact (Finset.le_sup (f := fun i => b.1 (a i * w i)) (Finset.mem_univ i)).trans (h ▸ hn)
    have hai : ∀ i, b.1 (a i) ≤ b.1 (la i) := by
      intro i
      rcases h_step_49023 i with ⟨β, hβ, rfl⟩ | ⟨h1, h_step_48525⟩
      ·
        obtain ⟨e, he, a1, aux_sym_4153, a2, aux_sym_2090, h_step_12378⟩ := h_step_22709 β hβ
        choose A1 hA1 A2 hA2 aux_sym_6589 using fun j => hA.value β hβ j
        set α : Fin ρ → Ω := fun j => a j * w j with hα
        have h_step_50855 : ∀ j, algebraMap Ω F (α j) ∈ M.AuxStruct4 β := fun j => h_step_54569 β _ (hb1 j)
        have aux_sym_4200 : (∑ i, a i • η i) * M.gen E.X β ^ 2 - algebraMap Ω F (α (io β)) =
            M.par β * ∑ j, algebraMap Ω F (α j) * A1 j + M.par (S.aux_sym_2786 β) * ∑ j, algebraMap Ω F (α j) * A2 j := by
          have e1 : (∑ i, a i • η i) * M.gen E.X β ^ 2 =
              ∑ j, algebraMap Ω F (α j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2) := by
            rw [hsum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hα, Algebra.smul_def, map_mul]
            ring
          have e2 : algebraMap Ω F (α (io β)) = ∑ j, algebraMap Ω F (α j) * (if j = io β then 1 else 0) := by
            simp [mul_ite]
          rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, aux_sym_6589 j]
          ring
        have hd : algebraMap Ω F (α (io β) - e) = M.par β * (a1 - ∑ j, algebraMap Ω F (α j) * A1 j) +
            M.par (S.aux_sym_2786 β) * (a2 - ∑ j, algebraMap Ω F (α j) * A2 j) := by
          rw [map_sub]
          linear_combination h_step_12378 - aux_sym_4200
        have hbe : b.1 (α (io β) - e) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hb1 _) (he.trans (h_step_39888 β hβ)))
        obtain ⟨aux_sym_2778, y2, -, -, -, -, hiff, -⟩ :=
          o.mean L Ω F t hB E.X b S M hpre β (hP.sub hβ) (w (io β)) (hA.width β hβ)
        have hm := (hiff _ (h_step_54569 β _ hbe)).1 ⟨_, h_step_51658 β _ aux_sym_4153 _ (h_step_18564 β _ fun j => h_step_2143 β _ (h_step_50855 j) _ (hA1 j)),
          _, h_step_51658 β _ aux_sym_2090 _ (h_step_18564 β _ fun j => h_step_2143 β _ (h_step_50855 j) _ (hA2 j)), hd⟩
        rw [aux_sym_2778.alg_hom_eq_lem_71 h_step_31245.aux_sym_7194 h_step_31245.aux_sym_3120 h_step_31245.fld_124 h_step_31245.aux_sym_7926,
          y2.alg_hom_eq_lem_71 h_step_31245.aux_sym_7194 h_step_31245.aux_sym_3120 h_step_31245.fld_124 h_step_31245.aux_sym_7926, ← two_mul, map_mul, h2, one_mul] at hm
        have h_step_16876 : b.1 (w (io β)) ≤ b.1 ω := by
          rw [← h_step_25479 β hβ, map_mul]
          exact le_mul_of_one_le_left zero_le (hs.size _)
        have h_step_48737 : b.1 (α (io β)) ≤ b.1 ω := by
          have : α (io β) = (α (io β) - e) + e := by ring
          rw [this]
          exact (Valuation.map_add _ _ _).trans (max_le (hm.trans h_step_16876) he)
        have h_step_22472 : 0 < b.1 (w (io β)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hw0 _))
        rw [← h_step_25479 β hβ, hα] at h_step_48737
        simp only [map_mul] at h_step_48737
        exact le_of_mul_le_mul_right h_step_48737 h_step_22472
      · have := hb1 i
        rw [h_step_48525, mul_one] at this
        rw [h1, map_one]
        exact this
    refine ⟨fun i => a i / la i, fun i => ?_, ?_⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hai i) zero_le
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hη₂, smul_smul, div_mul_cancel₀ _ (h_step_16797 i)]
  have h_step_2341 : AuxNs3290 b.1 (aux_sym_156 b.1 (algHomFinsetDef E.X b.1 M P ω)) η₂ :=
    AuxNs3227.of_lin_indep_sum_lem b.1 _ η₂ hind aux_sym_7472 hcov
  have h_step_30996 : Submodule.span Ω (Set.range η₂) = E.X.R 2 0 := by
    rw [← hE.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have : η j = (la j)⁻¹ • η₂ j := by simp [hη₂, smul_smul, inv_mul_cancel₀ (h_step_16797 j)]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set ν := aux_sym_156 b.1 (algHomFinsetDef E.X b.1 M P ω) with hν
  set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
  have hN := o.k.fld_761.norm Ω F Ω b.1
  have h1 : AuxNs420 b.1 ν (E.X.R 2 0) := ⟨ρ, η₂, h_step_30996, h_step_2341⟩
  have h2' : AuxNs420 b.1 μ (E.X.R 2 0) :=
    AuxNs1300.finset_of_submodule_linear_map_lem (o.k.fld_761.norm Ω (F × (Fin r → Ω)) Ω b.1) h_step_2341 h_step_30996 ξ
  obtain ⟨r', e, cc, aux_sym_7598, h_step_22326, h_step_55586, h_step_31071⟩ := hN.common ν μ _ h1 h2'
  obtain rfl : ρ = r' := (AuxNs420.finrank_eq_lem h_step_2341 h_step_30996).symm.trans (AuxNs420.finrank_eq_lem h_step_22326 aux_sym_7598)
  have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η₂) := fun i => by
    rw [h_step_30996, ← aux_sym_7598]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose m hm using fun i => AuxNs3290.aux_sym_143 (e := η₂) _ (hmem i)
  have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
    have h3 := h_step_55586.apply i
    rw [h0, zero_smul, h_step_55586.aux_eq_zero_lem_15] at h3
    exact zero_ne_one h3
  have aux_sym_6395 : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
    have h3 := hN.aux_sym_3275 ν ρ η₂ m h_step_2341
    have h4 := hN.aux_sym_3275 ν ρ e (Matrix.diagonal cc) h_step_22326
    have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η₂ j := by
      funext i
      rw [← hm i]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
  have h_step_5008 : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
    have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← aux_sym_6395, h0, map_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
    exact hcc i ((Valuation.zero_iff _).1 hi)
  have h_step_27451 : Matrix.det (Matrix.diagonal la) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h_step_16797 j
  obtain ⟨hc1, aux_sym_2136⟩ := hd.aux_sym_8325
  have aux_sym_10077 : Set.range (Matrix.diagonal la) = Set.range fun j : Fin ρ => (Pi.single j (la j) : Fin ρ → Ω) := by
    congr 1
    funext j i
    simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have h_step_52573 : Submodule.span b.1.integer (aux_sym_4847 d : Set (Fin ρ → Ω)) =
      Submodule.span b.1.integer (Set.range (Matrix.diagonal la)) := by
    rw [aux_sym_2136, Submodule.span_insert_zero, aux_sym_10077]
  refine ⟨Matrix.diagonal la, Matrix.of m * Matrix.diagonal la, fun v aux_sym_6589 => ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 (show (0 : Fin ρ → Ω) ∈ aux_sym_4847 d from by
      have : (0 : Fin ρ → Ω) ∈ (aux_sym_4847 d : Set (Fin ρ → Ω)) := aux_sym_2136 ▸ Set.mem_insert _ _
      exact this)
    have := aux_sym_6589 i₀ hi₀
    rw [hc1 i₀ hi₀, one_smul, h_step_52573] at this
    exact this
  · intro i hi
    rw [hc1 i hi, one_smul, h_step_52573]
    have hint : ∀ l, b.1 (m j l) ≤ 1 := fun l => by
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (h_step_55586.apply j).le
      have h_step_21241 : ν (∑ i, m j i • η₂ i) = Finset.univ.sup fun i => b.1 (m j i) := h_step_2341 (m j)
      rw [hm j, h_step_21241] at h7
      exact (Finset.le_sup (f := fun l => b.1 (m j l)) (Finset.mem_univ l)).trans h7
    have hrw : (Matrix.of m * Matrix.diagonal la) j =
        ∑ l, (⟨m j l, hint l⟩ : b.1.integer) • Matrix.diagonal la l := by
      ext x
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
      rfl
    rw [hrw]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h7 : b.1 (ξ a (cc j • e j)) ≤ 1 :=
      (le_sup_of_le_right (Finset.le_sup (f := fun a => b.1 (ξ a (cc j • e j))) (Finset.mem_univ a))).trans
        (h_step_55586.apply j).le
    convert h7 using 2
    rw [hm j, map_sum]
    simp only [Matrix.mulVec, dotProduct, hE.aux_sym_4531, map_smul, smul_eq_mul, hη₂, Matrix.mul_diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Matrix.det_mul]
    exact mul_ne_zero h_step_5008 h_step_27451
  · rw [Matrix.det_mul, map_mul, show (Matrix.of m).det = Matrix.det m from rfl,
      aux_lem_10854 ((Valuation.ne_zero_iff b.1).2 h_step_5008) ((Valuation.ne_zero_iff b.1).2 h_step_27451),
      add_sub_cancel_right, aux_sym_6395, sum_prod_eq_of_nnreal_lem _ _ fun i _ => (Valuation.ne_zero_iff b.1).2 (hcc i), ← h_step_31071]
    exact hy

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
