import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHomEq2
import Proofs.Matrix.MatrixLinearMapSubgroupNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq2

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix aux_sym_4240 aux_sym_4240.aux_sym_7528

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem sum_eq_of_linear_map_lem_4 (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) {φ : ι → aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)}
    (linear : ∀ i, matrixComplexDef_58 Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      matrixLinearMapComplexDef_7 Ω W T.toLinearMap ∧ ∀ a, T (aux_sym_152 a) = aux_sym_152 (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := eq_of_linear_map_lem_2 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (aux_sym_1873 h_step_54887) (aux_sym_1873 hW)
  obtain ⟨M, hM⟩ := (s.aux_sym_378 t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.aux_sym_378 t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => aux_lem_32952.induction_on (p := fun x => aux_sym_5201 W (T x) = M *ᵥ aux_sym_5201 Ω x) x
    (isClosed_eq (by unfold aux_sym_5201 aux_sym_822; fun_prop) (by unfold aux_sym_5201 aux_sym_822; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem AuxNs3983.aux_lem_18517 (X : AuxNs3983 g k Γ) (hW : aux_sym_4990 W) {φ : ι → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)}
    (linear : ∀ i, matrixComplexDef_58 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, aux_sym_4960 (φ i a) (φ i b) = aux_sym_4960 a b)
    (aux_sym_1139 : ∀ x : ι → aux_sym_9092 (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ AuxStruct291 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ AuxStruct291 _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : AuxNs3983 h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (aux_sym_1139 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_8208 X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.aux_decl_258 hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem aux_lem_32981 (hr : 2 ≤ r) : numberFieldMatrixRingHomDef r := fun K _ e g k X p _ ι nd aux_sym_4978 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := sum_eq_lem_210 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ AuxNs4571 (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5808
  obtain ⟨W, w, lin⟩ : ∃ W, aux_sym_4990 W ∧ matrixComplexDef_58 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_61 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem_2 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_152 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (aux_sym_1873 w) (aux_sym_1873 block)
  have back : matrixComplexDef_58 _ W T.symm.toLinearMap := (s'.aux_sym_378 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.aux_sym_378 s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (aux_sym_3763 i ∘ₗ T.toLinearMap) ∘ₗ aux_sym_816 q.symm
  let ψ (i : Fin 8) := aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aux_sym_816 q (T.symm a)) = aux_sym_3763 i a :=
    congrArg (aux_sym_3763 i) ((congrArg T (aux_eq_lem_9121 q.symm _)).trans (T.apply_symm_apply a))
  have aux_sym_2944 (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ AuxStruct291 _ := by
    simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q (z.low (aux_sym_816 q.symm a) o)
  have isometry (a b) : ∑ i, aux_sym_4960 (φ i a) (φ i b) = aux_sym_4960 a b :=
    ((sum_eq_lem_182 _ _).symm.trans (z.sp _ _)).trans (aux_eq_lem_918 q.symm a b)
  have reindex : matrixComplexDef_58 (W.submatrix q q) W (aux_sym_816 q.symm) := by simpa using of_matrix_complex_lem_116 q.symm (W.submatrix q q)
  have down (i) : matrixComplexDef_58 _ _ (φ i) := of_matrix_linear_map_lem_5 reindex (of_matrix_linear_map_lem_5 lin (aux_lem_31260 i))
  have up (i) : matrixComplexDef_58 _ _ (ψ i) := of_matrix_linear_map_lem_5 (of_matrix_linear_map_lem_5 (aux_lem_32734 (W := fun _ : Fin 8 => X.Ω) i) back) (of_matrix_complex_lem_116 q W)
  obtain ⟨Y, hY, fix⟩ := X.aux_lem_18517 (aux_lem_14191 q w) down isometry (fun x => ⟨_, fun i => pi i (aux_sym_229 x)⟩) low z.ne
    fun a o i => z.up _ (aux_mem_lem_990 q.symm o) i
  obtain ⟨κ, bal⟩ := aux_lem_23498 hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (aux_sym_4978 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, aux_sym_9056, hN⟩ := sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_14191 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', h_step_15863, hQ'⟩ := sum_eq_of_linear_map_lem_4 X.aux_sym_5808 (aux_lem_14191 q w) up d
  obtain ⟨Q, aux_sym_6863, hQ⟩ := sum_eq_of_linear_map_lem_4 (aux_lem_14191 q w) X.aux_sym_5808 down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [aux_sym_2944, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨aux_lem_14191 q w, ⟨aux_sym_9056, h_step_15863, aux_sym_6863⟩,
    fun x => aux_lem_32952.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ AuxNs4764.aux_iff_lem_1106.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (aux_mem_lem_990 q.symm
      (aux_mem_lem_1041 m)), aux_eq_lem_2621 m ▸ hQ _⟩, one_ne_zero,
    aux_lem_32952.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (aux_lem_32952.prodMap aux_lem_32952).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => aux_lem_32952.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, aux_sym_2944, Pi.single_apply, d₁]
  · simp only [hN, aux_eq_lem_2617, ← isometry, part]
    simp [Pi.single_apply, aux_eq_lem_8131, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', aux_eq_lem_2617, ← isometry, part]
    simp [aux_eq_lem_8131, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_14763]
    rw [← natCast_zsmul]
    simp

end AuxNs4304
