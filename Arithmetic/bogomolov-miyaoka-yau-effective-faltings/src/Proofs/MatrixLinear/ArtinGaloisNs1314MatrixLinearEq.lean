import Proofs.ArtinGalois.ArtinGaloisNs1314SuppIff4
import Proofs.MatrixLinear.ArtinGaloisNs2NormsMatrixLinearEq
import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearEqPart3

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

namespace MatrixLinearNs456

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem matrix_linear_eq_lem_1590 {ρ : ℕ} {ν : V → ℝ≥0} {e : Fin ρ → V} (he : MatrixLinearNs1310 b ν e) (i : Fin ρ) (z : Ω) :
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

end MatrixLinearNs456

theorem matrix_linear_eq_lem_3814 : IsArtinGaloisEqPred468 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs
    hd y hy
  classical
  have hpre := hP.model.pre
  have hR := o.abs_exists_lem_148.rings L Ω F t hB E.X b S M hpre
  have h_step_hyp_35444 := o.k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_step_hyp_61662 : ∀ β (z : Ω), b.1 z ≤ 1 → algebraMap Ω F z ∈ M.CoreArithmeticNs16 β := fun β z hz =>
    ((hR.2 β).2.2.1 _).2 fun V hV _ => hV z hz
  have h_mem_hyp_190 : ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, ∀ a' ∈ M.CoreArithmeticNs16 β, a * a' ∈ M.CoreArithmeticNs16 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => mul_mem (hV a ha) (hV a' ha')
  have h_step_hyp_58366 : ∀ β, ∀ a ∈ M.CoreArithmeticNs16 β, ∀ a' ∈ M.CoreArithmeticNs16 β, a - a' ∈ M.CoreArithmeticNs16 β := fun β a ha a' ha' =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sub_mem (hV a ha) (hV a' ha')
  have h_step_hyp_20986 : ∀ β (g : Fin ρ → F), (∀ j, g j ∈ M.CoreArithmeticNs16 β) → ∑ j, g j ∈ M.CoreArithmeticNs16 β := fun β g hg =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => sum_mem fun j _ => hV _ (hg j)
  have h_mem_hyp_2894 : ∀ j, η j ∈ E.X.R 2 0 := fun j => hE.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i h0
    have h1 : IsAbsExistsPred188 E.X 2 b.1 ((w i)⁻¹ • η i) = 1 := by simpa using MatrixLinearNs456.matrix_linear_eq_lem_1590 hA.on i 1
    have h_step_hyp_49946 : IsAbsExistsPred188 E.X 2 b.1 0 = 0 := by simpa using MatrixLinearNs456.matrix_linear_eq_lem_1590 hA.on i 0
    rw [h0, inv_zero, zero_smul, h_step_hyp_49946] at h1
    exact zero_ne_one h1
  have core_arithmetic_mem_lem_832 : ∀ i (z : Ω), IsAbsExistsPred188 E.X 2 b.1 (z • η i) = b.1 (z * w i) := by
    intro i z
    have h := MatrixLinearNs456.matrix_linear_eq_lem_1590 hA.on i (z * w i)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one] at h
  have h_ne_zero_hyp_586 : ∀ j, la j ≠ 0 := fun j h0 => by
    have := hs.size j
    rw [h0, map_zero] at this
    exact absurd this (by simp)
  have h_step_hyp_28838 : ∀ β ∈ P, la (io β) * w (io β) = ω := by
    intro β hβ
    have h := hs.node β hβ
    rw [hA.width β hβ, Algebra.smul_def, ← map_mul] at h
    exact (algebraMap Ω F).injective h
  have h_mem_hyp_3830 : ∀ j, (∃ β ∈ P, io β = j) ∨ (la j = 1 ∧ w j = 1) := by
    intro j
    by_cases h : ∃ β ∈ P, io β = j
    · exact Or.inl h
    · push_neg at h
      exact Or.inr ⟨hs.one j h, hA.one j h⟩
  have h_le_hyp_11146 : ∀ β ∈ P, b.1 ω ≤ 1 := by
    intro β hβ
    have h := (hk.pow β hβ).2
    have h1 : M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) ≤ 1 := (hpre.par β).1.2.2
    have h3 : b.1 ω ^ N ≤ 1 := h ▸ pow_le_one' h1 _
    exact (pow_le_one_iff_of_nonneg zero_le hN.ne').1 h3
  have h_step_hyp_53916 : ∀ j, b.1 (la j * w j) ≤ 1 := by
    intro j
    rcases h_mem_hyp_3830 j with ⟨β, hβ, rfl⟩ | ⟨h1, h_eq_hyp_8490⟩
    · rw [h_step_hyp_28838 β hβ]; exact h_le_hyp_11146 β hβ
    · simp [h1, h_eq_hyp_8490]
  set η₂ : Fin ρ → F := fun j => la j • η j with hη₂
  have hind : LinearIndependent Ω η₂ := by
    have := hE.ind.units_smul (fun j => Units.mk0 (la j) (h_ne_zero_hyp_586 j))
    convert this using 1
    ext j
    simp [hη₂]
  have core_arithmetic_prop_lem_2620 : ∀ j, η₂ j ∈ IsAbsExistsPred42 E.X b.1 M P ω := by
    intro j
    refine ⟨Submodule.smul_mem _ _ (h_mem_hyp_2894 j), (core_arithmetic_mem_lem_832 j (la j)).le.trans (h_step_hyp_53916 j), fun β hβ => ?_⟩
    obtain ⟨a, ha, a', ha', core_arithmetic_eq_lem_15176⟩ := hA.value β hβ j
    have hw' : algebraMap Ω F (w j) ≠ 0 := (map_ne_zero _).2 (hw0 j)
    refine ⟨if j = io β then la j * w j else 0, ?_, algebraMap Ω F (la j * w j) * a,
      h_mem_hyp_190 _ _ (h_step_hyp_61662 _ _ (h_step_hyp_53916 j)) _ ha, algebraMap Ω F (la j * w j) * a', h_mem_hyp_190 _ _ (h_step_hyp_61662 _ _ (h_step_hyp_53916 j)) _ ha', ?_⟩
    · split_ifs with hj
      · subst hj; rw [h_step_hyp_28838 β hβ]
      · simp
    · have e1 : η₂ j * M.gen E.X β ^ 2 - algebraMap Ω F (if j = io β then la j * w j else 0) =
          algebraMap Ω F (la j * w j) * ((w j)⁻¹ • η j * M.gen E.X β ^ 2 - if j = io β then 1 else 0) := by
        simp only [hη₂, Algebra.smul_def, map_mul, map_inv₀]
        split_ifs <;> simp only [map_mul, map_zero, sub_zero] <;> field_simp <;> ring
      rw [e1, core_arithmetic_eq_lem_15176]
      ring
  have hcov : ∀ q ∈ IsAbsExistsPred42 E.X b.1 M P ω, ∃ mvpoly_poly_det_exists_lem_2 : Fin ρ → Ω, (∀ i, b.1 (mvpoly_poly_det_exists_lem_2 i) ≤ 1) ∧ q = ∑ i, mvpoly_poly_det_exists_lem_2 i • η₂ i := by
    rintro q ⟨hq, hn, h_step_hyp_25696⟩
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
      rcases h_mem_hyp_3830 i with ⟨β, hβ, rfl⟩ | ⟨h1, h_eq_hyp_8490⟩
      ·
        obtain ⟨e, he, a1, polynomial_rings_lt_lem_106, a2, matrix_linear_eq_lem_2406, h_step_hyp_14030⟩ := h_step_hyp_25696 β hβ
        choose A1 hA1 A2 hA2 core_arithmetic_eq_lem_15176 using fun j => hA.value β hβ j
        set α : Fin ρ → Ω := fun j => a j * w j with hα
        have h_step_hyp_57460 : ∀ j, algebraMap Ω F (α j) ∈ M.CoreArithmeticNs16 β := fun j => h_step_hyp_61662 β _ (hb1 j)
        have matrix_linear_eq_lem_5150 : (∑ i, a i • η i) * M.gen E.X β ^ 2 - algebraMap Ω F (α (io β)) =
            M.par β * ∑ j, algebraMap Ω F (α j) * A1 j + M.par (S.matrix_linear_eq_lem_3368 β) * ∑ j, algebraMap Ω F (α j) * A2 j := by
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
          rw [← mul_sub, core_arithmetic_eq_lem_15176 j]
          ring
        have hd : algebraMap Ω F (α (io β) - e) = M.par β * (a1 - ∑ j, algebraMap Ω F (α j) * A1 j) +
            M.par (S.matrix_linear_eq_lem_3368 β) * (a2 - ∑ j, algebraMap Ω F (α j) * A2 j) := by
          rw [map_sub]
          linear_combination h_step_hyp_14030 - matrix_linear_eq_lem_5150
        have hbe : b.1 (α (io β) - e) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (hb1 _) (he.trans (h_le_hyp_11146 β hβ)))
        obtain ⟨core_arithmetic_le_lem_1694, y2, -, -, -, -, hiff, -⟩ :=
          o.mean L Ω F t hB E.X b S M hpre β (hP.sub hβ) (w (io β)) (hA.width β hβ)
        have hm := (hiff _ (h_step_hyp_61662 β _ hbe)).1 ⟨_, h_step_hyp_58366 β _ polynomial_rings_lt_lem_106 _ (h_step_hyp_20986 β _ fun j => h_mem_hyp_190 β _ (h_step_hyp_57460 j) _ (hA1 j)),
          _, h_step_hyp_58366 β _ matrix_linear_eq_lem_2406 _ (h_step_hyp_20986 β _ fun j => h_mem_hyp_190 β _ (h_step_hyp_57460 j) _ (hA2 j)), hd⟩
        rw [core_arithmetic_le_lem_1694.val_iff_lem_102 h_step_hyp_35444.val_eq_lem_308 h_step_hyp_35444.artinGaloisDef_482 h_step_hyp_35444.val_fld_270 h_step_hyp_35444.val_fld_4816,
          y2.val_iff_lem_102 h_step_hyp_35444.val_eq_lem_308 h_step_hyp_35444.artinGaloisDef_482 h_step_hyp_35444.val_fld_270 h_step_hyp_35444.val_fld_4816, ← two_mul, map_mul, h2, one_mul] at hm
        have h_eq_hyp_2932 : b.1 (w (io β)) ≤ b.1 ω := by
          rw [← h_step_hyp_28838 β hβ, map_mul]
          exact le_mul_of_one_le_left zero_le (hs.size _)
        have h_step_hyp_55050 : b.1 (α (io β)) ≤ b.1 ω := by
          have : α (io β) = (α (io β) - e) + e := by ring
          rw [this]
          exact (Valuation.map_add _ _ _).trans (max_le (hm.trans h_eq_hyp_2932) he)
        have h_lt_hyp_888 : 0 < b.1 (w (io β)) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hw0 _))
        rw [← h_step_hyp_28838 β hβ, hα] at h_step_hyp_55050
        simp only [map_mul] at h_step_hyp_55050
        exact le_of_mul_le_mul_right h_step_hyp_55050 h_lt_hyp_888
      · have := hb1 i
        rw [h_eq_hyp_8490, mul_one] at this
        rw [h1, map_one]
        exact this
    refine ⟨fun i => a i / la i, fun i => ?_, ?_⟩
    · rw [map_div₀]
      exact div_le_one_of_le₀ (hai i) zero_le
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hη₂, smul_smul, div_mul_cancel₀ _ (h_ne_zero_hyp_586 i)]
  have h_step_hyp_2712 : MatrixLinearNs1310 b.1 (expDef_2 b.1 (IsAbsExistsPred42 E.X b.1 M P ω)) η₂ :=
    MatrixLinearMatrixNs.matrix_linear_prop_of_lin_indep_sum_lem_4 b.1 _ η₂ hind core_arithmetic_prop_lem_2620 hcov
  have h_submodule_hyp_40 : Submodule.span Ω (Set.range η₂) = E.X.R 2 0 := by
    rw [← hE.span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have : η j = (la j)⁻¹ • η₂ j := by simp [hη₂, smul_smul, inv_mul_cancel₀ (h_ne_zero_hyp_586 j)]
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set ν := expDef_2 b.1 (IsAbsExistsPred42 E.X b.1 M P ω) with hν
  set μ : F → ℝ≥0 := ν ⊔ fun q => Finset.univ.sup fun a => b.1 (ξ a q) with hμ
  have hN := o.k.val_fld_1726.norm Ω F Ω b.1
  have h1 : AbelianHeightsNs22 b.1 ν (E.X.R 2 0) := ⟨ρ, η₂, h_submodule_hyp_40, h_step_hyp_2712⟩
  have h2' : AbelianHeightsNs22 b.1 μ (E.X.R 2 0) :=
    MatrixLinearNormsNs.matrix_linear_eq_of_submodule_lem_68 (o.k.val_fld_1726.norm Ω (F × (Fin r → Ω)) Ω b.1) h_step_hyp_2712 h_submodule_hyp_40 ξ
  obtain ⟨r', e, cc, artin_galois_eq_lem_7136, h_eq_hyp_3950, h_step_hyp_62798, h_step_hyp_35236⟩ := hN.common ν μ _ h1 h2'
  obtain rfl : ρ = r' := (AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_2712 h_submodule_hyp_40).symm.trans (AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_3950 artin_galois_eq_lem_7136)
  have hmem : ∀ i, cc i • e i ∈ Submodule.span Ω (Set.range η₂) := fun i => by
    rw [h_submodule_hyp_40, ← artin_galois_eq_lem_7136]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose m hm using fun i => MatrixLinearNs1310.submodule_mem_lem_4 (e := η₂) _ (hmem i)
  have hcc : ∀ i, cc i ≠ 0 := fun i h0 => by
    have h3 := h_step_hyp_62798.apply i
    rw [h0, zero_smul, h_step_hyp_62798.core_arithmetic_eq_zero_lem_6] at h3
    exact zero_ne_one h3
  have diff_det_eq_of_matrix_lem_6 : b.1 (Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω)) = ∏ i, b.1 (cc i) := by
    have h3 := hN.matrix_prod_eq_lem_10 ν ρ η₂ m h_step_hyp_2712
    have h4 := hN.matrix_prod_eq_lem_10 ν ρ e (Matrix.diagonal cc) h_eq_hyp_3950
    have h5 : (fun i => ∑ j, Matrix.diagonal cc i j • e j) = fun i => ∑ j, m i j • η₂ j := by
      funext i
      rw [← hm i]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [← h3, ← h5, h4, Matrix.det_diagonal, map_prod]
  have h_matrix_det_eq_zero_hyp : Matrix.det (m : Matrix (Fin ρ) (Fin ρ) Ω) ≠ 0 := fun h0 => by
    have h3 : ∏ i, b.1 (cc i) = 0 := by rw [← diff_det_eq_of_matrix_lem_6, h0, map_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
    exact hcc i ((Valuation.zero_iff _).1 hi)
  have h_step_hyp_31108 : Matrix.det (Matrix.diagonal la) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h_ne_zero_hyp_586 j
  obtain ⟨hc1, core_arithmetic_eq_lem_4516⟩ := hd.submodule_eq_lem_354
  have artin_galois_le_lem_3434 : Set.range (Matrix.diagonal la) = Set.range fun j : Fin ρ => (Pi.single j (la j) : Fin ρ → Ω) := by
    congr 1
    funext j i
    simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  have h_submodule_hyp_66 : Submodule.span b.1.integer (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) =
      Submodule.span b.1.integer (Set.range (Matrix.diagonal la)) := by
    rw [core_arithmetic_eq_lem_4516, Submodule.span_insert_zero, artin_galois_le_lem_3434]
  refine ⟨Matrix.diagonal la, Matrix.of m * Matrix.diagonal la, fun v core_arithmetic_eq_lem_15176 => ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · obtain ⟨i₀, hi₀, -⟩ := Finset.mem_image.1 (show (0 : Fin ρ → Ω) ∈ sum_eq_lem_1098 d from by
      have : (0 : Fin ρ → Ω) ∈ (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := core_arithmetic_eq_lem_4516 ▸ Set.mem_insert _ _
      exact this)
    have := core_arithmetic_eq_lem_15176 i₀ hi₀
    rw [hc1 i₀ hi₀, one_smul, h_submodule_hyp_66] at this
    exact this
  · intro i hi
    rw [hc1 i hi, one_smul, h_submodule_hyp_66]
    have hint : ∀ l, b.1 (m j l) ≤ 1 := fun l => by
      have h7 : ν (cc j • e j) ≤ 1 := le_sup_left.trans (h_step_hyp_62798.apply j).le
      have h_dvd_hyp_98 : ν (∑ i, m j i • η₂ i) = Finset.univ.sup fun i => b.1 (m j i) := h_step_hyp_2712 (m j)
      rw [hm j, h_dvd_hyp_98] at h7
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
        (h_step_hyp_62798.apply j).le
    convert h7 using 2
    rw [hm j, map_sum]
    simp only [Matrix.mulVec, dotProduct, hE.forms, map_smul, smul_eq_mul, hη₂, Matrix.mul_diagonal, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · rw [Matrix.det_mul]
    exact mul_ne_zero h_matrix_det_eq_zero_hyp h_step_hyp_31108
  · rw [Matrix.det_mul, map_mul, show (Matrix.of m).det = Matrix.det m from rfl,
      artin_galois_le_lem_1172 ((Valuation.ne_zero_iff b.1).2 h_matrix_det_eq_zero_hyp) ((Valuation.ne_zero_iff b.1).2 h_step_hyp_31108),
      add_sub_cancel_right, diff_det_eq_of_matrix_lem_6, sum_prod_mem_lem_42 _ _ fun i _ => (Valuation.ne_zero_iff b.1).2 (hcc i), ← h_step_hyp_35236]
    exact hy

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
