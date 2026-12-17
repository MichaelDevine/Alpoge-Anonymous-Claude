import Proofs.NumberField.NumberFieldMatrixFinrank7

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module
noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs1558

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_sum_iff_lem {L : AddSubgroup (aux_sym_9092 n)} (h : L ≤ aux_sym_1701.AuxStruct291 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ aux_sym_1701.AuxStruct291 n, m • a ∈ L) : ∃ T l, aux_sym_5085 L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ aux_sym_1701.AuxStruct291 (AuxNs4571 n) ↔ ∀ i : Fin 4, aux_sym_574 L (aux_sym_3763 (i.castAdd 4) (T a)) ∧
        aux_sym_3763 (i.natAdd 4) (T a) - ∑ j, A i j • aux_sym_3763 (j.castAdd 4) (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_eq_lem_279 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : aux_sym_9092 (AuxNs4571 n) →ₗ[ℚ] Fin 4 → aux_sym_9092 n := LinearMap.pi fun i => aux_sym_3763 (σ (.inl i))
  let q : aux_sym_9092 (AuxNs4571 n) →ₗ[ℚ] Fin 4 → aux_sym_9092 n := LinearMap.pi fun i => aux_sym_3763 (σ (.inr i))
  have all : ∀ {P : aux_sym_9092 n → Prop} {a : aux_sym_9092 (AuxNs4571 n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (aux_sym_3763 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have aux_sym_6786 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨aux_sym_229 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, aux_sym_4960 a b = linearMapSumDef_10 (p a) (p b) + linearMapSumDef_10 (q a) (q b) := fun a b => by
    rw [sum_eq_lem_182, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_436, sum_eq_lem_436]
    rfl
  let r := q - matrixLinearMapSumDef_2 A ∘ₗ p
  let L' : AddSubgroup (aux_sym_9092 (AuxNs4571 n)) :=
    { carrier := {a | (∀ i, p a i ∈ auxDef_7380 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ auxDef_7380 L := fun a p b q => aux_eq_lem_3110 (h p) (h q)
  have low : ∀ a, (∀ i, aux_sym_3763 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (mem_of_matrix_lem_46 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • aux_sym_3763 i a ∈ aux_sym_1701.AuxStruct291 n := fun a x =>
    all (P := fun y => m • y ∈ aux_sym_1701.AuxStruct291 n) (fun i => aux_mem_lem_971 k (x.1 i)) fun i => aux_mem_lem_971 k (by
      have := add_mem (le (x.2 i)) (mem_of_matrix_lem_46 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AuxNs3292 (M := ⊥) 1 m L' := ⟨m0, fun a => (iff_of_matrix_lem_40 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := aux_sym_6786 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => aux_iff_lem_672.2 fun i => map_nsmul (aux_sym_3763 i) m a ▸ up a x i, fun g a a' x y => by
      have := aux_iff_lem_672.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (aux_sym_3763 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AuxStruct297) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ aux_sym_4014)) }
  obtain ⟨T, t₁, t₂⟩ := st.aux_decl_210
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (aux_sym_3763 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixLinearMapSumDef_2 A _ i = y (_ - matrixLinearMapSumDef_2 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_73, sum_eq_of_matrix_lem_73, map_sum]
  simp only [map_zsmul]
  rfl

end AuxNs1558

theorem aux_lem_25544 : AuxNs1558 := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := AuxNs1558.matrix_sum_iff_lem h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ AuxNs4571 (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, aux_sym_4990 W ∧ matrixComplexDef_58 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_61 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem_2 (aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5355.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_152 a) :)⟩
  have rr : ∀ a, aux_sym_816 q.symm (aux_sym_816 q a) = a := aux_eq_lem_9121 q.symm
  let φ (i : Fin 8) := (aux_sym_3763 i ∘ₗ T.toLinearMap) ∘ₗ aux_sym_816 q.symm
  have pi : ∀ i a, φ i (aux_sym_816 q (T.symm a)) = aux_sym_3763 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ aux_sym_1701.AuxStruct291 _ := fun a o => by
    simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q (z.low (aux_sym_816 q.symm a) o)
  have up : ∀ a ∈ aux_sym_1701.AuxStruct291 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (aux_mem_lem_990 q.symm k) i
  have l1 : matrixComplexDef_58 (W.submatrix q q) W (aux_sym_816 q.symm) := by
    simpa using of_matrix_complex_lem_116 q.symm (W.submatrix q q)
  have iso : AuxNs199 (W.submatrix q q) X.Ω φ l := ⟨fun i => of_matrix_linear_map_lem_5 l1 (of_matrix_linear_map_lem_5 lin (aux_lem_31260 i)),
    fun a b => ((sum_eq_lem_182 _ _).symm.trans (z.sp _ _)).trans (aux_eq_lem_918 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have la : ∀ b, b ∈ aux_sym_1701.AuxStruct291 _ ↔ aux_sym_816 q.symm b ∈ aux_sym_1701.AuxStruct291 _ := fun b =>
    ⟨aux_mem_lem_990 q.symm, fun o => by simpa only [aux_eq_lem_9121] using aux_mem_lem_990 q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, aux_lem_14191 q w, iso, fun x => ⟨_, fun i => pi i (aux_sym_229 x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_36 (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ aux_sym_816 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, eq_of_linear_map_lem_47]
    rfl
  · have := aux_mem_lem_990 q (k N U d u (aux_sym_816 q.symm a) (by rw [← map_nsmul]; exact aux_mem_lem_990 q.symm o))
    rwa [map_sub, aux_eq_lem_9121] at this

end aux_sym_5167.aux_sym_6953.Dual
