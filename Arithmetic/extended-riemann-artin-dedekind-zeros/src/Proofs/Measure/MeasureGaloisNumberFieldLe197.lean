module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sqrt_le_lem_2 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (F : ℕ → AuxNs3964.AuxNs2220 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r F → ∀ (cF : ℕ) (K : AlgHomStruct3 E m r F cF),
      dist (E.S.aux_sym_27 (finsetDef_332 E.ℛ K.G K.C.aux_sym_8338))
          (E.S.aux_sym_27 (E.finsetDef_88 (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.aux_sym_8338 (K.G.n - i.1.1))
            (fun i => K.G.aux_sym_10933 i.1.1) fun i => K.G.X i.1.1)) ≤
        Real.sqrt (aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r))) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 2, ?_⟩
  intro E hE m r F hm1 h_step_38147 hmn hr1 h_step_25315 hch cF K
  classical
  set G := K.G with h_step_15761
  set n := G.n with h_step_53776
  have hn : n = r := K.n_eq
  have hnpos : 0 < n := by omega
  set aux_sym_6884 : ℕ → E.w.W.M.F := fun j => E.ℛ.aux_sym_3555 (K.C.aux_sym_8338 (n - j)) (G.aux_sym_10933 j) (G.X j) with h_step_18367
  have h_step_31216 : ∀ j, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (K.C.aux_sym_8338 (n - j)) := fun j => K.aux_sym_939 _ (Nat.sub_le _ _)
  have h_step_22776 : AuxNs2909 fun o (j : Fin n) => G.X j o := by
    have h0 := G.aux_sym_4795.comp (aux_lem_30302 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  obtain ⟨hu, hI⟩ := (aux_iff_lem_1763 (E := fun j : Fin n => G.X j)).1 h_step_22776
  have aux_sym_1012 : ∀ j : Fin n, aux_sym_7570 E.w E.sc m (G.aux_sym_10933 j) := fun j => (K.adm j j.2).1
  haveI := E.w.toExt.aux_lem_6289
  obtain ⟨𝒦, hK, h_step_15471, -⟩ := aux_mem_lem_1470 (W := E.w.W) hI (x := fun j : Fin n => aux_sym_6884 j)
    (fun j => ⟨E.ℛ.aux_sym_3123 _ (h_step_31216 j) (aux_sym_1012 j) (hu j), E.ℛ.fix _ (h_step_31216 j) (aux_sym_1012 j) (hu j)⟩)
  have h_step_28814 : ∀ j < n, aux_sym_6884 j ∈ 𝒦 := fun j hj => h_step_15471 ⟨j, hj⟩
  let emb : {j : Fin n // 1 ≤ j.1} ↪ ℕ := ⟨fun i => i.1.1, fun i i' h => Subtype.ext (Fin.ext h)⟩
  set s : Finset ℕ := (Finset.univ : Finset {j : Fin n // 1 ≤ j.1}).map emb with hs
  have h0s : (0 : ℕ) ∉ s := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    have : 1 ≤ i.1.1 := i.2
    have hi' : i.1.1 = 0 := hi
    omega
  have hrange : Finset.range n = insert 0 s := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    constructor
    · intro hj
      by_cases h0 : j = 0
      · exact Or.inl h0
      · refine Or.inr (Finset.mem_map.2 ⟨⟨⟨j, hj⟩, Nat.one_le_iff_ne_zero.2 h0⟩, Finset.mem_univ _, rfl⟩)
    · rintro (h0 | h)
      · omega
      · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
        rw [← hi]
        exact i.1.2
  have hsplit : finsetDef_332 E.ℛ G K.C.aux_sym_8338 = aux_sym_6884 0 ⊞₂ aux_sym_4518 s aux_sym_6884 := by
    show aux_sym_4518 (Finset.range n) aux_sym_6884 = _
    rw [hrange]
    exact aux_sym_4249.aux_sym_1256.eq_of_finset_lem_289 hK h0s fun j hj => h_step_28814 j (by
      rw [← hrange] at hj
      exact Finset.mem_range.1 hj)
  have h_step_12352 : E.finsetDef_88 (fun i : {j : Fin n // 1 ≤ j.1} => K.C.aux_sym_8338 (n - i.1.1)) (fun i => G.aux_sym_10933 i.1.1)
      (fun i => G.X i.1.1) = aux_sym_4518 s aux_sym_6884 := by
    rw [hs, aux_sym_4249.aux_sym_1256.aux_sym_4366.eq_of_finset_lem_98 hK emb (fun i _ => h_step_28814 _ i.1.2)]
    rfl
  rw [h_step_12352, hsplit]
  refine (aux_sym_9833.Field.aux_sym_5890.dist_le_lem_162 E.S.res _ _).trans ?_
  have aux_sym_903 : dist (aux_sym_6884 0 ⊞₂ aux_sym_4518 s aux_sym_6884) (aux_sym_4518 s aux_sym_6884) ≤ aux_sym_2804 (aux_sym_6884 0) := by
    have h := dist_lem_19 (aux_sym_6884 0) (aux_sym_4518 s aux_sym_6884) 0 (aux_sym_4518 s aux_sym_6884)
    rw [aux_sym_3680, dist_self, add_zero] at h
    exact h
  refine aux_sym_903.trans ?_
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have hP : K.C.aux_sym_8338 (n - 0) = E.aux_sym_205 (F r) := by
    rw [Nat.sub_zero, K.fld_2869 n le_rfl, hn]
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) aux_sym_514 (h_step_31216 0) (h_step_31216 0) (aux_sym_1012 ⟨0, hnpos⟩)
    (hu ⟨0, hnpos⟩)
  rw [aux_sym_10020.aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  change aux_sym_2804 (aux_sym_6884 0) ≤ _
  have h2 : aux_sym_2804 (aux_sym_6884 0) ^ 2 - aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r)) ≤ E.sc.e * E.sc.T ^ 2 := by
    have h3 : aux_sym_2804 (aux_sym_6884 0) ^ 2 - aux_sym_10827 m (K.C.aux_sym_8338 (n - 0)) (K.C.aux_sym_8338 (n - 0)) ≤ E.sc.e * E.sc.T ^ 2 := h_step_48525
    rwa [hP] at h3
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.sc.T := by
    have h2 : E.Z ^ (2 * k + 2) ≤ E.sc.T := hE.2.1
    have h3 : E.Z ≤ E.Z ^ (2 * k + 2) := le_self_pow₀ aux_sym_5944 (by omega)
    linarith
  have h_step_41466 : 0 < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_45489 : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos aux_sym_5944) k
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have h_step_13241 : 0 < E.sc.T ^ E.aux_sym_2847 := pow_pos h_step_41466 _
    have h_step_41695 : 0 < (E.Z ^ k) ^ 2 := pow_pos h_step_45489 2
    have hle : E.sc.T ^ 2 * (E.Z ^ k) ^ 2 ≤ E.sc.T ^ E.aux_sym_2847 := by
      have a1 : (E.Z ^ k) ^ 2 ≤ (E.sc.T ^ k) ^ 2 :=
        pow_le_pow_left₀ h_step_45489.le (pow_le_pow_left₀ (by linarith) hZT k) 2
      have a2 : E.sc.T ^ 2 * (E.sc.T ^ k) ^ 2 = E.sc.T ^ (2 * k + 2) := by ring
      have a3 : E.sc.T ^ (2 * k + 2) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hE.1
      nlinarith [pow_pos h_step_41466 2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = E.sc.T ^ 2 / E.sc.T ^ E.aux_sym_2847 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ ((E.Z ^ k) ^ 2)⁻¹ := by
          rw [div_le_iff₀ h_step_13241, inv_mul_eq_div, le_div_iff₀ h_step_41695]
          exact hle
      _ = ((E.Z ^ k)⁻¹) ^ 2 := (inv_pow _ _).symm
  set g := aux_sym_10827 m (E.aux_sym_205 (F r)) (E.aux_sym_205 (F r))
  set ε := (E.Z ^ k)⁻¹
  have hε : 0 ≤ ε := inv_nonneg.2 h_step_45489.le
  have hsq : aux_sym_2804 (aux_sym_6884 0) ^ 2 ≤ (Real.sqrt g + ε) ^ 2 := by
    have hg : g ≤ Real.sqrt g ^ 2 := by
      rcases le_or_gt 0 g with h | h
      · rw [Real.sq_sqrt h]
      · nlinarith [sq_nonneg (Real.sqrt g)]
    nlinarith [Real.sqrt_nonneg g, h2, h_step_14050]
  exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (add_nonneg (Real.sqrt_nonneg g) hε) two_ne_zero).1 hsq

end aux_sym_10207.AuxNs1752

end
