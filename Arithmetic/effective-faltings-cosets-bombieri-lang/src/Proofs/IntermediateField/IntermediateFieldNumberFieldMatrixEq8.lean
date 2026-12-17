import Proofs.NumberField.NumberFieldMatrixFinrankEq22
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly56
import Proofs.NumberField.NumberFieldMatrixDet22

section

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem sum_eq_lem_786 {L : AddSubgroup (auxDef_12653 n)}
    (h : L ≤ auxDef_6338 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ auxDef_6338 n, m • a ∈ L) : ∃ T l, AuxNs582 L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ auxDef_6338 _, ∑ j,
        c j • linearMapDef_21 j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_eq_lem_253 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : auxDef_12653 (auxDef_8038 n) →ₗ[ℚ] Fin 4 → auxDef_12653 n :=
    LinearMap.pi fun i => linearMapDef_21 (σ (.inl i))
  let q : auxDef_12653 (auxDef_8038 n) →ₗ[ℚ] Fin 4 → auxDef_12653 n :=
    LinearMap.pi fun i => linearMapDef_21 (σ (.inr i))
  have all : ∀ {P : auxDef_12653 n → Prop} {a : auxDef_12653 (auxDef_8038 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (linearMapDef_21 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have aux_sym_6786 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨auxDef_7158 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, auxDef_2073 a b = linearMapSumDef_4 (p a) (p b) + linearMapSumDef_4 (q a) (q b) :=
    fun a b => by
    rw [sum_eq_lem_471, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_903,
      sum_eq_lem_903]
    rfl
  let r := q - matrixLinearMapSumDef A ∘ₗ p
  let L' : AddSubgroup (auxDef_12653 (auxDef_8038 n)) :=
    { carrier := {a | (∀ i, p a i ∈ auxDef_7210 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ auxDef_7210 L :=
    fun a p b q => aux_eq_lem_8726 (h p) (h q)
  have low : ∀ a, (∀ i, linearMapDef_21 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (mem_of_matrix_lem_48 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • linearMapDef_21 i a ∈ auxDef_6338 n := fun a x =>
    all (P := fun y => m • y ∈ auxDef_6338 n) (fun i =>
      aux_mem_lem_2708 k (x.1 i)) fun i =>
        aux_mem_lem_2708 k (by
      have := add_mem (le (x.2 i)) (mem_of_matrix_lem_48 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AuxNs1178 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (iff_of_matrix_lem_46 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := aux_sym_6786 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => aux_iff_lem_824.2 fun i => map_nsmul (linearMapDef_21 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := aux_iff_lem_824.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (linearMapDef_21 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediateFieldDef_80) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ auxDef_6726)) }
  obtain ⟨T, t₁, t₂⟩ := st.linear_map_iff_lem_6
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (linearMapDef_21 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - matrixLinearMapSumDef A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sum_eq_of_matrix_lem_43]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixLinearMapSumDef A _ i = y (_ - matrixLinearMapSumDef A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_43, sum_eq_of_matrix_lem_43, map_sum]
  simp only [map_zsmul]
  rfl

theorem matrix_linear_map_iff_lem (h : AuxNs872 A X π) (q : n ≃ auxDef_8038 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → auxDef_12653 n →ₗ[ℚ] _) (l : ℕ)
    (ψ : auxDef_12653 (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] auxDef_12653 (Fin g)), AuxNs6550 X π W φ l ∧
      (∀ γ, auxDef_1408 A ε γ → linearMapDef_119 ε π φ γ) ∧ matrixComplexDef_184 X.Ω W ψ ∧
      matrixComplexDef_184 W X.Ω χ ∧ (∀ a ∈ auxDef_6338 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ auxDef_6338 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := sum_eq_lem_786 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, AuxNs628 W ∧ matrixComplexDef_184 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := eq_of_linear_map_lem_17 z.sp
    obtain ⟨-, s, w₂⟩ :=
      det_ne_zero_of_linear_map_lem (aux_lem_16229 fun _ : Fin 8 =>
      X.aux_sym_5355.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (aux_sym_10426 a) :)⟩
  obtain ⟨P, J, i, s⟩ := aux_sym_2309 w
  obtain ⟨P', J', i', s'⟩ :=
    aux_sym_2309 (aux_lem_16229 fun _ : Fin 8 => X.aux_sym_5355.sg)
  have li : matrixComplexDef_184 _ W T.symm.toLinearMap := (s'.iff_of_linear_map_lem s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.iff_of_linear_map_lem s').1 lin z a).symm]
    simp
  have rr : ∀ a, linearMapDef_72 q.symm (linearMapDef_72 q a) = a := aux_eq_lem_4699 q.symm
  let φ (i : Fin 8) := (linearMapDef_21 i ∘ₗ T.toLinearMap) ∘ₗ linearMapDef_72 q.symm
  have pi : ∀ i a, φ i (linearMapDef_72 q (T.symm a)) = linearMapDef_21 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ auxDef_6338 _ := fun a o => by
    simpa only [aux_eq_lem_4699] using aux_mem_lem_509 q
      (z.low (linearMapDef_72 q.symm a) o)
  have up : ∀ a ∈ auxDef_6338 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (aux_mem_lem_509 q.symm k) i
  have l1 : matrixComplexDef_184 (W.submatrix q q) W (linearMapDef_72 q.symm) := by
    simpa using of_matrix_complex_lem_27 q.symm (W.submatrix q q)
  have iso : AuxNs2145 (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => of_matrix_linear_map_lem_9 l1 (of_matrix_linear_map_lem_9 lin (aux_lem_20010 i)),
    fun a b => ((sum_eq_lem_471 _ _).symm.trans (z.sp _ _)).trans
      (aux_eq_lem_12145 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (linearMapDef_72 q (T.symm (linearMapDef_60 (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, aux_eq_lem_703, Pi.single_apply, d₁]
  have aux_sym_638 : ∀ a ∈ auxDef_6338 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (aux_mem_lem_509 q.symm o)
  refine ⟨W.submatrix q q, φ, l, linearMapDef_72 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_60
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, aux_lem_26622 q w, iso, fun x =>
      ⟨_, fun i => pi i (auxDef_7158 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    of_matrix_linear_map_lem_9 (of_matrix_linear_map_lem_9 (aux_lem_6587 (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (of_matrix_complex_lem_27 q W), ?_, aux_sym_638, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ aux_sym_638 _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.linear_map_ne_zero_lem_2 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨linearMapDef_72 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapDef_40 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ linearMapDef_72 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, eq_of_linear_map_lem_35]
      rfl
    · have := aux_mem_lem_509 q (k N U d u (linearMapDef_72 q.symm a) (by
        rw [← map_nsmul]; exact aux_mem_lem_509 q.symm o))
      rwa [map_sub, aux_eq_lem_4699] at this
  · obtain ⟨_, _, _, s₁⟩ := aux_sym_2309 (aux_lem_26622 q w)
    obtain ⟨_, _, _, s₂⟩ := aux_sym_2309 X.aux_sym_5355.sg
    exact (s₁.iff_of_linear_map_lem s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.iff_of_linear_map_lem s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, aux_eq_lem_703]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrix_complex_iff_of_linear_map_lem_2 (h : AuxNs872 A X π) {W : Matrix n n ℂ}
    (w : AuxNs628 W) {ψ : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 n}
    {χ : auxDef_12653 n →ₗ[ℚ] auxDef_12653 (Fin g)} (l₁ : matrixComplexDef_184 X.Ω W ψ)
      (l₂ : matrixComplexDef_184 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ auxDef_6338 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ auxDef_6338 _) {U} {t : Fin g → _} {u : _ →+ ringHomAlgHomComplexDef_26 A e}
      (hu : complex_deriv_aux (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, aux_sym_3759, q⟩, p⟩ := h.aux_sym_5420
  have o : ⊤ ≤ (u 0).schemeRingHomDef ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (auxDef_14242 A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (submodule_ring_hom_eq_lem x).2.2 _ u _ (of_complex_lem_622 hu)
      (differentiableAt_pi.2 fun i =>
      (hu.aux_sym_5811 U' (t' i)).2.differentiableAt ((hu.aux_sym_5811 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.complex_eq_lem_496
  obtain ⟨P', hP'⟩ := w.complex_eq_lem_496
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have aux_sym_1850 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => aux_lem_33020.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (aux_sym_1429 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', matrixComplexDef_131]
    congr 1
  have z0 : ∀ b, j (aux_sym_10426 b) = 0 ↔ ψ b ∈ auxDef_6338 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (injective_of_ring_hom_lem_10 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).schemeRingHomDef ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (auxDef_14242 A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (submodule_ring_hom_eq_lem hu).2.2 _ u' _ (of_complex_lem_622 x)
      (differentiableAt_pi.2 fun i =>
      (x.aux_sym_5811 U (t i)).2.differentiableAt ((x.aux_sym_5811 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, aux_sym_1850, ha, mulVec_mulVec, mul_nonsing_inv _ aux_sym_3759.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      aux_eq_lem_14696 (aux_lem_18651 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (aux_iff_lem_353.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ aux_sym_3759.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := aux_eq_lem_4794 one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := aux_iff_lem_353.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      aux_eq_lem_14696 (aux_lem_18651 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = aux_sym_10426 (χ b) := P.injective (by rw [hN', ← o, aux_sym_1850])
    rw [← hN] at o
    exact (z0 _).2 (aux_iff_lem_353.2 ⟨_, (P'.injective o).trans r⟩)

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open NumberField Module Real

theorem computable_lem_25 : Computable auxDef_6245 := by
  have hc : Computable AuxNs5712.auxDef_743 := by
    unfold AuxNs5712.auxDef_743
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (AuxNs5712.computable_lem_507.comp hc)

theorem AuxNs1855.le {g M n B : ℕ} {C : ℕ → ℕ} (h : AuxNs1855 g M C) (hB : ∀ k ≤ auxDef_6245 n,
    C k ≤ B) {L : intermediateFieldDef_80}
    [NumberField L] (y : AuxNs4635 g M L) (deg : finrank ℚ L ≤ AuxNs5712.auxDef_743 n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (aux_sym_8326 : log |(discr L : ℝ)| ≤ AuxNs5712.auxDef_5311 (AuxNs5712.auxDef_743 n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (auxDef_6245 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ AuxNs5712.auxDef_743 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, auxDef_6245, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (AuxNs5712.auxDef_743 n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem aux_sym_555 : AuxNs4722 := by
  refine ⟨_, computable_lem_25, ?_⟩
  rintro _ M d B C hM h_step_21241 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : auxDef_6726 →+* ℂ, e.comp (algebraMap K auxDef_6726) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K auxDef_6726 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : auxDef_6726 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, ρ, k⟩ :=
    AuxNs4048.number_field_exists_lem_5 (g := auxDef_10826 A) (AuxNs4048.auxDef_3296 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_step_5260, h_step_8834, h_step_11454⟩ :=
    AuxNs4048.matrix_linear_map_iff_lem (n := Fin (8 * auxDef_10826 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    AuxNs4048.matrix_complex_iff_of_linear_map_lem_2 k z.sg z₂ z₃ h_step_8834 h_step_5260 h_step_11454 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, aux_sym_8326⟩ :=
    number_field_finrank_le_of_matrix_lem_4 (n := auxDef_10826 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) aux_sym_8326⟩

theorem aux_lem_14706 : computableDef_99 := by
  refine ⟨_, computable_lem_25, ?_⟩
  rintro _ M d m B C hM h_step_21241 hm h hB K _ A S σ U t u Ω N hK rfl good x h_step_54887 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    AuxNs4048.number_field_alg_hom_eq_zero_of_matrix_lem (A := AuxNs4048.auxDef_3296 A) (g := auxDef_10826 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN hm ker exp
  obtain ⟨L, _, y, e, deg, aux_sym_8326⟩ :=
    number_field_finrank_le_of_matrix_lem_4 (n := auxDef_10826 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_step_21241 good (b.aux_lem_18994 hm q) (by omega) hm (by
      omega) fun _ => b.aux_lem_16211 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) aux_sym_8326⟩

end AuxNs4304

end
