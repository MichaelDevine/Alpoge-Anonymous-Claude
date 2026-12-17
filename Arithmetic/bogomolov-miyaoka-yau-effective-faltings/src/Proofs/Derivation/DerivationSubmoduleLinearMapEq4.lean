import Proofs.Derivation.DerivationMatrixDet33
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationSubmoduleNs3

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem linear_map_eq_lem_56 (X : Frame k F) (n : ℤ) (z : F) (P : aux_sym_9762 k F) (i : ℤ)
    (h1 : ∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g)
    (h2 : ∀ i (c : k) f, P.aux_decl_4 z i (c • f) = c * P.aux_decl_4 z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = aux_decl_138 X n z P i q :=
  ⟨{ toFun := aux_decl_138 X n z P i
     map_add' := fun f g => by simp only [aux_decl_138, add_div, h1]
     map_smul' := fun c f => by simp only [aux_decl_138, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [AuxNs699 k F]

theorem aux_lem_20476 (hC : AuxNs2638) (P : aux_sym_9762 k F) {m : ℤ} (c : k) {f : F} (hf : P.aux_decl_218 m f) :
    P.aux_decl_218 m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.aux_sym_10205 m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 hc]; exact hf)

theorem of_finsupp_lem_2 (hC : AuxNs2638) (X : Frame k F) (n : ℤ) {x P : aux_sym_9762 k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.aux_decl_218 (-(n * X.K P)) f := by
  rw [Frame.R, hC.aux_sym_3971 k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem aux_exists_lem_327 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (X : Frame k F) {n : ℤ} (hg : 2 ≤ aux_sym_2928 k F)
    (hn : 2 ≤ n) (P : aux_sym_9762 k F) (z : F) (hz : P.aux_sym_61 z = 1) : ∃ e, AuxNs157 X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h_step_256, -⟩ := h_step_46992 k F X P z hz
  have hDz : X.D z ≠ 0 := X.aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 P hz
  have aux_sym_1561 := fun (i : ℤ) (f : F) => (h_step_256 n i f).trans (h5 i _)
  have aux_sym_6647 : X.R 1 (-(n • X.K)) = ⊥ := by
    show aux_sym_2217 k _ = ⊥
    refine hC.fld_544 k F _ ?_
    have hg' : (2 : ℤ) ≤ aux_sym_2928 k F := by exact_mod_cast hg
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_eq_lem_6122, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692, hC.fld_1093 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, aux_decl_138 X n z P (aux_sym_6568 i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.aux_sym_982 k F X (n • X.K) {P} fun _ => z ^ aux_sym_6568 j * X.D z ^ n).mpr (by
    intro q hq
    rw [aux_sym_6647, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.fld_2548 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, aux_sym_1561] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ aux_sym_6568 j * X.D z ^ n) / X.D z ^ n + z ^ aux_sym_6568 j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have h_step_36023 : ∀ l < 0, P.aux_decl_4 z l (f / X.D z ^ n) = if l = aux_sym_6568 j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.aux_sym_3971 k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - aux_sym_6568 j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, aux_sym_6568]
        ring
      rw [hE, show -(n * X.K P - aux_sym_6568 j) = aux_sym_6568 j - n * X.K P by ring, aux_sym_1561]
      intro l hl
      rw [h_step_36023 l (by unfold aux_sym_6568 at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.aux_decl_4 z (aux_sym_6568 i) (f / X.D z ^ n) = _
    rw [h_step_36023 _ (by unfold aux_sym_6568; omega)]
    by_cases hij : i = j <;> simp [hij, aux_sym_6568]

theorem aux_lem_190 (hC : AuxNs2638) (h_step_46992 : algHomDef_52) (hL : derivationDef_15) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (aux_sym_9762 k F)} {z : aux_sym_9762 k F → F} {N : ℕ}
    {e : aux_sym_9762 k F → ℕ → F} (hl : AuxNs1031 d a) (hp : AuxNs1001 a D z N) (he : ∀ P ∈ D, AuxNs157 X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    aux_decl_27 X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.aux_sym_3971 k F] at hh ⊢
  have hE : ∀ P : aux_sym_9762 k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, h_step_13302⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, h_step_256, -⟩ := h_step_46992 k F X P (z P) hz
    have aux_sym_1561 := fun (i : ℤ) (f : F) => (h_step_256 n i f).trans (h5 i _)
    have aux_sym_8976 := ((hLP P (z P) hz).1 N h_step_13302 (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, aux_sym_1561] at aux_sym_8976
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, aux_sym_1561]
    intro l h_step_17229
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = aux_sym_6568 j' := ⟨(-l - 1).toNat, by unfold aux_sym_6568; omega⟩
    obtain ⟨φ, hφ⟩ := linear_map_eq_lem_56 X n (z P) P (aux_sym_6568 j') h1 h2
    change aux_decl_138 X n (z P) P (aux_sym_6568 j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact aux_sym_8976 _ (by rw [Finset.mem_range, not_lt] at hj; unfold aux_sym_6568; omega)
    · have h0 := of_finsupp_lem_2 hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, aux_sym_1561] at h0
      rw [show aux_decl_138 X n (z P) P (aux_sym_6568 j') (e x j) = 0 from h0 _ (by unfold aux_sym_6568; omega), mul_zero]
  · have hz := P.aux_eq_lem_12895 hC.fld_1474
    have h_step_8297 := (((hLP P P.aux_sym_350 hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h_step_8297 (P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun x hx =>
      P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun j _ => aux_lem_20476 hC P _ ?_)
    exact of_finsupp_lem_2 hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end DerivationSubmoduleNs3

theorem aux_lem_673 : auxDef_10250 := by
  intro hC h_step_46992 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => DerivationSubmoduleNs3.aux_exists_lem_327 hC h_step_46992 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      aux_decl_27 X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine DerivationSubmoduleNs3.aux_lem_190 hC h_step_46992 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end aux_sym_5167.AuxNs6291.AuxNs253
