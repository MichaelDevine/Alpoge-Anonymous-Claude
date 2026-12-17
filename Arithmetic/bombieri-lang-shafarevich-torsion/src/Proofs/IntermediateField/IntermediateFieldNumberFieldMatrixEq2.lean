import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixMem2

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem sum_eq_lem_210 {L : AddSubgroup (aux_sym_9092 n)} (h : L ≤ aux_sym_1701.AuxStruct291 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ aux_sym_1701.AuxStruct291 n, m • a ∈ L) : ∃ T l, aux_sym_5085 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ aux_sym_1701.AuxStruct291 _, ∑ j, c j • aux_sym_3763 j (T a) ∈ L := by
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
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrixLinearMapSumDef_2 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_73]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixLinearMapSumDef_2 A _ i = y (_ - matrixLinearMapSumDef_2 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_73, sum_eq_of_matrix_lem_73, map_sum]
  simp only [map_zsmul]
  rfl

theorem aux_lem_6728 (h : aux_sym_3305 A X π) (q : n ≃ AuxNs4571 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → aux_sym_9092 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] aux_sym_9092 (Fin g)), aux_sym_3254 X π W φ l ∧ (∀ γ, aux_sym_4831 A ε γ → aux_sym_10258 ε π φ γ) ∧ matrixComplexDef_58 X.Ω W ψ ∧
      matrixComplexDef_58 W X.Ω χ ∧ (∀ a ∈ aux_sym_1701.AuxStruct291 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ aux_sym_1701.AuxStruct291 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := sum_eq_lem_210 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, aux_sym_4990 W ∧ matrixComplexDef_58 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_61 z.sp
    obtain ⟨-, s, w₂⟩ := det_ne_zero_of_linear_map_lem_2 (aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5355.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_152 a) :)⟩
  obtain ⟨P, J, i, s⟩ := aux_sym_1873 w
  obtain ⟨P', J', i', s'⟩ := aux_sym_1873 (aux_lem_22501 fun _ : Fin 8 => X.aux_sym_5355.sg)
  have li : matrixComplexDef_58 _ W T.symm.toLinearMap := (s'.aux_sym_378 s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.aux_sym_378 s').1 lin z a).symm]
    simp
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
  have id : ∀ a, (∑ j, d j • φ j) (aux_sym_816 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, aux_eq_lem_11936, Pi.single_apply, d₁]
  have aux_sym_638 : ∀ a ∈ aux_sym_1701.AuxStruct291 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (aux_mem_lem_990 q.symm o)
  refine ⟨W.submatrix q q, φ, l, aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, aux_lem_14191 q w, iso, fun x => ⟨_, fun i => pi i (aux_sym_229 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    of_matrix_linear_map_lem_5 (of_matrix_linear_map_lem_5 (aux_lem_32734 (W := fun _ : Fin 8 => X.Ω) i₀) li) (of_matrix_complex_lem_116 q W), ?_, aux_sym_638, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ aux_sym_638 _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aux_sym_816 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_36 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aux_sym_816 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, eq_of_linear_map_lem_47]
      rfl
    · have := aux_mem_lem_990 q (k N U d u (aux_sym_816 q.symm a) (by rw [← map_nsmul]; exact aux_mem_lem_990 q.symm o))
      rwa [map_sub, aux_eq_lem_9121] at this
  · obtain ⟨_, _, _, s₁⟩ := aux_sym_1873 (aux_lem_14191 q w)
    obtain ⟨_, _, _, s₂⟩ := aux_sym_1873 X.aux_sym_5355.sg
    exact (s₁.aux_sym_378 s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.aux_sym_378 s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, aux_eq_lem_11936]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrix_complex_iff_of_linear_map_lem (h : aux_sym_3305 A X π) {W : Matrix n n ℂ} (w : aux_sym_4990 W) {ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 n}
    {χ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 (Fin g)} (l₁ : matrixComplexDef_58 X.Ω W ψ) (l₂ : matrixComplexDef_58 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ aux_sym_1701.AuxStruct291 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ aux_sym_1701.AuxStruct291 _) {U} {t : Fin g → _} {u : _ →+ AuxStruct232 A e} (hu : RingHomComplexDerivStruct (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, aux_sym_3759, q⟩, p⟩ := h.aux_sym_5420
  have o : ⊤ ≤ (u 0).aux_decl_92 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (AuxNs372.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (aux_sym_5868.aux_decl_21 x).2.2 _ u _ (aux_sym_5868.aux_lem_1969 hu) (differentiableAt_pi.2 fun i =>
      (hu.aux_sym_5811 U' (t' i)).2.differentiableAt ((hu.aux_sym_5811 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  obtain ⟨P', hP'⟩ := w.aux_lem_29120
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have aux_sym_1850 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => aux_lem_32952.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (aux_sym_5846 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', AuxNs2092.K.aux_sym_5201]
    congr 1
  have z0 : ∀ b, j (aux_sym_152 b) = 0 ↔ ψ b ∈ aux_sym_1701.AuxStruct291 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (injective_of_ring_hom_lem_3 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).aux_decl_92 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (AuxNs372.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (aux_sym_5868.aux_decl_21 hu).2.2 _ u' _ (aux_sym_5868.aux_lem_1969 x) (differentiableAt_pi.2 fun i =>
      (x.aux_sym_5811 U (t i)).2.differentiableAt ((x.aux_sym_5811 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, aux_sym_1850, ha, mulVec_mulVec, mul_nonsing_inv _ aux_sym_3759.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := AuxNs4764.aux_eq_lem_13947 (aux_sym_6445.aux_lem_4014 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (AuxNs4764.aux_iff_lem_1106.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ aux_sym_3759.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := aux_eq_lem_1763 one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := AuxNs4764.aux_iff_lem_1106.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := AuxNs4764.aux_eq_lem_13947 (aux_sym_6445.aux_lem_4014 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = aux_sym_152 (χ b) := P.injective (by rw [hN', ← o, aux_sym_1850])
    rw [← hN] at o
    exact (z0 _).2 (AuxNs4764.aux_iff_lem_1106.2 ⟨_, (P'.injective o).trans r⟩)

end aux_sym_4240.aux_sym_7528

end
