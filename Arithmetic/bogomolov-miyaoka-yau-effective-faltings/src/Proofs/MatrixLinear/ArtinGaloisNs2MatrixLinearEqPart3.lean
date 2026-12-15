import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.ArtinGalois.MatrixLinearMatrixNsMatrixLinearEq

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem matrix_linear_eq_lem_552 : IsMatrixLinearEqPred880 := by
  intro matrix_linear_eq_lem_7804 _ h_eq_hyp_8354 L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η h_mem_hyp_2074 hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have h_le_hyp_11598 : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← h_mem_hyp_2074]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have h_step_hyp_7594 := MatrixLinearMatrixNs.polynomial_rings_ne_zero_of_matrix_abs_lem matrix_linear_eq_lem_7804 hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← h_mem_hyp_2074, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.CoreArithmeticNs3758, ∃ (c : Ω) (y y' : Place Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c ∧ ∀ a ∈ M.CoreArithmeticNs16 β, ((∃ a' ∈ M.CoreArithmeticNs16 β, ∃ a'' ∈ M.CoreArithmeticNs16 β,
        a = M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := h_eq_hyp_8354 L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.core_arithmetic_le_of_exp_norm_lem β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' h_mem_hyp_4048 using hch
  let mu : S.CoreArithmeticNs3758 → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have h_step_hyp_62552 : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [MatrixLinearMatrixNs.sum_mem_lem_4 matrix_linear_eq_lem_7804 hB hM (hy β) _ a q hq, MatrixLinearMatrixNs.sum_mem_lem_4 matrix_linear_eq_lem_7804 hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have h_step_hyp_47462 : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using h_step_hyp_62552 β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have h_mem_hyp_50 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := h_step_hyp_62552 β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have h_mem_hyp_1696 : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := h_step_hyp_62552 β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have h_mem_hyp_1164 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ IsAbsExistsPred188 X 2 b.1 q :=
    fun β q hq => MatrixLinearMatrixNs.polynomial_rings_le_lem_14 matrix_linear_eq_lem_7804 hB hM h_step_hyp_7594 hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, IsAbsExistsPred188 X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.CoreArithmeticNs16 β, ∃ a'' ∈ M.CoreArithmeticNs16 β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (h_mem_hyp_4048 β hβ).2.2.2 _ (MatrixLinearMatrixNs.core_arithmetic_iff_lem_306 matrix_linear_eq_lem_7804 hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have abs_exists_lem_488 : ∀ β ∈ P, ∃ m, (en m : S.CoreArithmeticNs3758) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have h_supp_mem_hyp_54 : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ IsAbsExistsPred188 X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, core_arithmetic_eq_lem_15176⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := MatrixLinearMatrixNs.core_arithmetic_iff_lem_306 matrix_linear_eq_lem_7804 hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have h_step_hyp_50286 : ((en j : S.CoreArithmeticNs3758) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [core_arithmetic_eq_lem_15176 (en j) (en j).2] at e1 e2
    simp only [h_step_hyp_50286] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ h_mem_hyp_384 h_step_hyp_31066 h_step_hyp_6570 using h_supp_mem_hyp_54
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ h_le_hyp_11598]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact h_step_hyp_6570 i j
  have h_le_hyp_14222 : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (MatrixLinearMatrixNs.matrix_det_le_lem_20 b.1 i j))
  have diff_det_eq_of_matrix_lem_6 := MatrixLinearMatrixNs.det_eq_of_matrix_lem_174 b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at diff_det_eq_of_matrix_lem_6; exact zero_ne_one diff_det_eq_of_matrix_lem_6
  have hinv := MatrixLinearMatrixNs.witt_subspace_le_of_fin_place_matrix_lem b.1 G h_le_hyp_14222 diff_det_eq_of_matrix_lem_6
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have h_le_hyp_1800 : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_mem_hyp_384 j)
  have h_le_hyp_810 : ∀ i, IsAbsExistsPred188 X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (MatrixLinearMatrixNs.log_card_sum_le_lem_2 b.1 h_step_hyp_7594 _ _ fun j => Submodule.smul_mem _ _ (h_mem_hyp_384 j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [MatrixLinearMatrixNs.matrix_iff_lem b.1 h_step_hyp_7594 _ (h_mem_hyp_384 j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (h_step_hyp_31066 j)
  have h_step_hyp_26116 : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [h_step_hyp_62552 _ _ _ h_mem_hyp_384]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [h_mem_hyp_50 β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using h_step_hyp_47462 β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [h_step_hyp_47462 β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have h_le_hyp_6330 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', artin_galois_eq_lem_7136, -, h_step_hyp_2712⟩ :=
    (matrix_linear_eq_lem_7804.val_fld_1726.norm Ω F F b.1).sub (IsAbsExistsPred188 X 2 b.1) (X.R 2 0) W' h_step_hyp_7594 h_le_hyp_6330
  have he := MatrixLinearMatrixNs.matrix_linear_prop_lem_1202 b.1 h_step_hyp_2712
  have h_step_hyp_45142 : ∀ l, e l ∈ W' := fun l => artin_galois_eq_lem_7136 ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have h_step_hyp_11556 : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using h_le_hyp_1800 i
    | right l => simpa [h] using (h_step_hyp_45142 l).1
  have h_step_hyp_46074 : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [h_step_hyp_62552 _ _ _ h_step_hyp_11556, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, h_step_hyp_26116, (h_step_hyp_45142 _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have h_step_hyp_35280 : MatrixLinearNs1310 b.1 (IsAbsExistsPred188 X 2 b.1) h := by
    refine MatrixLinearMatrixNs.matrix_linear_prop_of_sum_lem_32 b.1 h_step_hyp_7594 h h_step_hyp_11556 (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using h_le_hyp_810 i
      | right l => simp [h, he.apply l]
    · have core_arithmetic_eq_lem_15176 : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_step_hyp_11556 j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ IsAbsExistsPred188 X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := h_mem_hyp_1164 (en m) _ core_arithmetic_eq_lem_15176
        rwa [h_step_hyp_46074, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have h_exp_le_hyp_114 : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_le_hyp_1800 m)
        have matrix_linear_eq_zero_lem_1192 : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (MatrixLinearMatrixNs.sum_le_lem_1390 b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [matrix_linear_eq_zero_lem_1192]
        refine (MatrixLinearMatrixNs.combinatorics_graph_le_lem_32 b.1 h_step_hyp_7594 core_arithmetic_eq_lem_15176 h_exp_le_hyp_114).trans (max_le le_rfl ?_)
        refine (MatrixLinearMatrixNs.log_card_sum_le_lem_2 b.1 h_step_hyp_7594 _ _ fun m => Submodule.smul_mem _ _ (h_le_hyp_1800 m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [MatrixLinearMatrixNs.matrix_iff_lem b.1 h_step_hyp_7594 _ (h_le_hyp_1800 m)]
        exact (mul_le_of_le_one_right zero_le (h_le_hyp_810 m)).trans (hleft m)
  have h_submodule_hyp_6 : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 h_step_hyp_11556)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (h_le_hyp_1800 m)
      have h_step_hyp_5242 : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := abs_exists_lem_488 β hβ
        rw [h_mem_hyp_1696 _ _ _ hq hsum, h_step_hyp_62552 _ _ _ h_le_hyp_1800]
        simp only [h_step_hyp_26116]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← artin_galois_eq_lem_7136] at h_step_hyp_5242
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub h_step_hyp_5242) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have h_card_hyp_132 : ρ = P.card + r := by
    rw [← hρ]
    exact AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_35280 h_submodule_hyp_6
  have hpos : 0 < P.card + r := h_card_hyp_132 ▸ hρ ▸ MatrixLinearMatrixNs.finrank_lt_of_deg_lem matrix_linear_eq_lem_7804 hg
  subst h_card_hyp_132
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.CoreArithmeticNs3758 → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.matrix_linear_eq_lem_3368 β ∈ P then Fin.castAdd r (en.symm ⟨S.matrix_linear_eq_lem_3368 β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (h_mem_hyp_4048 _ (en m).2).1
  have h_eq_hyp_6672 : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have h_lin_indep_hyp_90 : LinearIndependent Ω η' := by
    have := h_step_hyp_35280.nat_deg_eq_of_lin_indep_deriv_lem.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have h_mem_hyp_220 : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (h_le_hyp_1800 m)
    | right l => simpa [η'] using (h_step_hyp_45142 l).1
  have h_step_hyp_22554 : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, h_det_ne_zero_hyp_50, hm⟩ := MatrixLinearMatrixNs.matrix_exists_lem_84 η η' hind h_lin_indep_hyp_90 fun i => h_mem_hyp_2074 ▸ h_mem_hyp_220 i
  refine ⟨m, w, io, h_det_ne_zero_hyp_50, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, MatrixLinearMatrixNs.core_arithmetic_eq_lem_258 matrix_linear_eq_lem_7804 hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_eq_hyp_6672]
    exact h_step_hyp_35280
  · refine MatrixLinearMatrixNs.matrix_linear_prop_of_lin_indep_sum_lem_4 b.1 _ η' h_lin_indep_hyp_90 (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : IsAbsExistsPred188 X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [MatrixLinearMatrixNs.matrix_iff_lem b.1 h_step_hyp_7594 _ (h_le_hyp_1800 m)]
          exact (mul_le_of_le_one_right zero_le (h_le_hyp_810 m)).trans (h_mem_hyp_4048 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (h_le_hyp_1800 m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (h_le_hyp_1800 m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := abs_exists_lem_488 β hβ
        rw [h_step_hyp_47462 _ _ _ (h_le_hyp_1800 m), h_step_hyp_26116]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(h_step_hyp_45142 l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (h_step_hyp_45142 l).1 (he.apply l).le).2 ?_⟩
        rw [(h_step_hyp_45142 l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, h_step_hyp_25696⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [h_submodule_hyp_6]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (MatrixLinearMatrixNs.sum_le_lem_1390 b.1 h_step_hyp_35280 a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (h_step_hyp_25696 _ (en m).2)
        rwa [h_step_hyp_46074, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := MatrixLinearMatrixNs.core_arithmetic_eq_lem_258 matrix_linear_eq_lem_7804 hB hM hP β hβ
      have h_supp_eq_hyp_58 : S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P := by rw [S.prop_fld_1118]; exact hβ
      simp only [io, hβ, hβ', h_supp_eq_hyp_58, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.prop_fld_1118 β)
    · by_cases hβ' : S.matrix_linear_eq_lem_3368 β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.prop_fld_1118]
  · intro β hβ β' hβ' h_le_hyp_2316
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at h_le_hyp_2316
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ h_le_hyp_2316))
  · intro β hβ
    obtain ⟨m, rfl⟩ := abs_exists_lem_488 β hβ
    rw [h_step_hyp_22554]
    simpa [w] using (h_mem_hyp_4048 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (h_step_hyp_22554 m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := abs_exists_lem_488 β hβ
    rw [congrFun h_eq_hyp_6672 j, h_step_hyp_22554]
    have h_mem_hyp_3294 := MatrixLinearMatrixNs.core_arithmetic_iff_lem_306 matrix_linear_eq_lem_7804 hB hM (h_step_hyp_11556 j) (h_step_hyp_35280.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.CoreArithmeticNs16 (en m) := by
      split_ifs
      · exact MatrixLinearMatrixNs.artin_galois_mem_lem_578 matrix_linear_eq_lem_7804 h_mem_hyp_3294 (MatrixLinearMatrixNs.artin_galois_mem_lem_1374 matrix_linear_eq_lem_7804 _)
      · rw [sub_zero]
        exact h_mem_hyp_3294
    refine ((h_mem_hyp_4048 _ (en m).2).2.2.2 _ hz).2 ?_
    have h_step_hyp_48700 : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, h_step_hyp_26116]
      | right l =>
        simp only [h, Fin.append_right, (h_step_hyp_45142 l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have core_arithmetic_eq_lem_15176 : ∀ x : Place Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.artin_galois_mem_lem_14 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem (h_mem_hyp_3294.1 x hx) ((MatrixLinearMatrixNs.artin_galois_mem_lem_1374 matrix_linear_eq_lem_7804 _).1 x hx), x.tensor_liouville_eq_zero_lem_2 matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem]
      · rw [sub_zero, sub_zero]
    rw [core_arithmetic_eq_lem_15176 _ (hy _), core_arithmetic_eq_lem_15176 _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := h_step_hyp_48700
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end Arithmetic2.Parshin.ArtinGaloisNs2
