import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

namespace aux_sym_5167.AuxNs6291.IntermediateFieldValuationNs25

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem sum_eq_of_matrix_lem_14 {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_27 {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, sum_eq_of_matrix_lem_14 hQ]
  simp [Matrix.mul_apply]

theorem matrix_sum_eq_lem_12 {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem eq_of_matrix_lin_indep_lem {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem matrix_sum_eq_of_submodule_lem {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem det_ne_zero_lem {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := matrix_sum_eq_of_submodule_lem hf
  have h1 : M * M' = 1 := eq_of_matrix_lin_indep_lem he fun i => by rw [← sum_eq_of_matrix_lem_27 hM hM' i, matrix_sum_eq_lem_12]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem of_valuation_matrix_lem_3 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : AuxNs3290 b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : AuxNs3290 b ν e := by
  intro a
  rw [sum_eq_of_matrix_lem_14 hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section auxDef_12271

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem aux_le_lem_8023 (x : Ω) : AuxNs1717 (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem aux_lem_19815 (hB : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → aux_sym_3292 L t → Prop) (h : ∀ i, AuxNs1717 (p i)) :
    AuxNs1717 fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, AuxNs1717 fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem eq_of_alg_hom_nnreal_lem_17 {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : aux_sym_309 N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : aux_sym_3292 L t} (hm : b.AuxNs3684 γ b') :
    aux_sym_10069 Ω (ν b') e = aux_sym_10069 Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc aux_sym_10069 Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold aux_sym_10069
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = aux_sym_10069 Ω (ν b) e := σ.iInf_comp

theorem of_matrix_nnreal_lem {N N' : AuxNs345 L t} (hle : N.1 ≤ N'.1) {ν : aux_sym_3292 L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : aux_sym_309 N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (h_step_7475 : ∀ i j, c i j ∈ N'.1) : aux_sym_309 N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, h_step_7475 i j⟩
  rw [sum_eq_of_matrix_lem_14 hc, sum_eq_of_matrix_lem_14 hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem exists_of_valuation_lin_indep_lem (hN : ∀ b : Valuation Ω ℝ≥0, aux_decl_590 Ω V V b) (hM : GaloisFinrankAlgHomStruct L t)
    {ν : aux_sym_3292 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : AuxNs1126 ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, aux_sym_309 N ν e) ∧ (AuxNs1717 fun b => AuxNs3290 b.1 (ν b) e) ∧ AuxNs46 fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := matrix_sum_eq_of_submodule_lem (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := matrix_sum_eq_of_submodule_lem (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := eq_of_matrix_lin_indep_lem he fun i => by rw [← sum_eq_of_matrix_lem_27 hc hd i, matrix_sum_eq_lem_12]
  obtain ⟨N', hle, aux_sym_7472, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have h_step_7475 : ∀ i j, c i j ∈ N'.1 := fun i j => aux_sym_7472 _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : aux_sym_309 N' ν e := of_matrix_nnreal_lem hle hr hc h_step_7475
  have h_step_2341 : AuxNs1717 fun b => AuxNs3290 b.1 (ν b) e := by
    have h1 := aux_lem_19815 hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => aux_le_lem_8023 _
    have h2 := aux_lem_19815 hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => aux_le_lem_8023 _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, aux_sym_1538⟩ := hp b hb
    exact of_valuation_matrix_lem_3 hu hc hcd (fun i j => hc1 (i, j)) fun i j => aux_sym_1538 (i, j)
  refine ⟨⟨N', hR⟩, h_step_2341, ⟨N', fun b b' h_step_44515 => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' h_step_44515
    show aux_sym_6360 (aux_sym_10069 Ω (ν b) e) = aux_sym_6360 (aux_sym_10069 Ω (ν b') e)
    rw [eq_of_alg_hom_nnreal_lem_17 hR γ hm]
  · obtain ⟨x, hx, hp⟩ := h_step_2341
    refine ⟨x, hx, fun b hb => ?_⟩
    show aux_sym_6360 (aux_sym_10069 Ω (ν b) e) = 0
    have h1 := (hN b.1).aux_sym_3275 (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (matrix_sum_eq_lem_12 e)] at h1
    rw [h1, Matrix.det_one, map_one, aux_sym_1385]

theorem ne_zero_of_valuation_submodule_lem (hN : ∀ b : Valuation Ω ℝ≥0, aux_decl_590 Ω V V b) {ν : aux_sym_3292 L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : aux_sym_3292 L t, AuxNs420 b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (aux_sym_7598 : Submodule.span Ω (Set.range e) = W)
    (aux_sym_9274 : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : aux_sym_3292 L t, aux_sym_6360 (aux_sym_10069 Ω (ν b) e) = aux_sym_6360 (b.1 x) + aux_sym_6360 (aux_sym_10069 Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [aux_sym_7598] at h1
    rw [aux_sym_9274] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [aux_sym_7598, ← aux_sym_9274]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := matrix_sum_eq_of_submodule_lem (u := f) fun i => by rw [aux_sym_9274, ← aux_sym_7598]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, det_ne_zero_lem he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, aux_sym_10045, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [aux_sym_9274, AuxNs420.finrank_eq_lem hu aux_sym_10045] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := matrix_sum_eq_of_submodule_lem (u := u) fun i => by rw [aux_sym_10045, ← aux_sym_9274]; exact Submodule.subset_span ⟨i, rfl⟩
  have h_step_17208 : Q.det ≠ 0 := det_ne_zero_lem hf hQ fun i => by
    rw [aux_sym_9274, ← aux_sym_10045]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).aux_sym_3275 (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).aux_sym_3275 (ν b) _ u Q hu
  rw [← funext (sum_eq_of_matrix_lem_27 hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, aux_lem_10854 ((b.1.ne_zero_iff).mpr (det_ne_zero_lem he hM hfe))
    ((b.1.ne_zero_iff).mpr h_step_17208)]

end auxDef_12271

end aux_sym_5167.AuxNs6291.IntermediateFieldValuationNs25

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal

theorem aux_lem_3975 : auxDef_6209 := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have h_step_44478 : ∀ b : Valuation Ω ℝ≥0, aux_decl_590 Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, aux_sym_2720⟩ := submodule_lin_indep_eq_lem_5 (Submodule.span Ω (Set.range e))
  obtain ⟨h_step_52087, h_step_13515, h_step_35753⟩ := IntermediateFieldValuationNs25.exists_of_valuation_lin_indep_lem h_step_44478 hML hA he
  obtain ⟨-, -, h_step_24276⟩ := IntermediateFieldValuationNs25.exists_of_valuation_lin_indep_lem h_step_44478 hML (aux_sym_2720 ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := IntermediateFieldValuationNs25.ne_zero_of_valuation_submodule_lem h_step_44478 hA.1 he hi rfl aux_sym_2720
  have hp := hML.product x hx
  have h_step_55675 : (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) =
      (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 x)) + fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) (aux_sym_363 (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨h_step_35753, ?_, h_step_52087, h_step_13515⟩
  unfold aux_sym_2348
  rw [h_step_55675, hML.fld_1035.add _ _ hp.1 h_step_24276, hp.2, zero_add]

end aux_sym_5167.AuxNs6291
