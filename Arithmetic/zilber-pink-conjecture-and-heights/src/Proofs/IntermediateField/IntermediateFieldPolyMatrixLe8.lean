import Proofs.Matrix.MatrixTraceFinrank15
import Proofs.Matrix.MatrixDetSubgroupDefs
import Proofs.Matrix.MatrixComplexFinsetNeZero3

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs4500
open Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_6662
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 auxDef_6)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 AuxNs474 Le aux_sym_8277 aux_decl_399)
open aux_sym_2832.B (aux_sym_10135 aux_sym_1403 aux_sym_6534 aux_decl_24 aux_sym_3459)

variable {g r M : ℕ}

theorem finrank_le_of_complex_lem (k : AuxStruct297) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : AuxStruct297,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem aux_decl_49 {ι : Type} (k : AuxStruct297) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : AuxStruct297), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AuxStruct297, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : AuxStruct297, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem aux_lem_490 (h1 : AuxNs474) {x : κ → ℂ} {y : κ' → ℂ} (hy : aux_sym_9507 y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : aux_sym_9507 x ∧ complexDef_631 x ≤ complexDef_631 y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem aux_lem_11204 (h0 : auxDef_6) {k : AuxStruct297} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : aux_sym_9152 k x) (x0 : x ≠ 0) : aux_sym_9507 x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem le_of_complex_lem_21 (h0 : auxDef_6) {x : κ → ℂ} (h : aux_sym_9507 x) : 0 ≤ complexDef_631 x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem aux_decl_96 (h1 : AuxNs474) {ι : Type} {x : κ → ℂ} (hx : aux_sym_9507 x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, aux_sym_9507 ![1, γ p] ∧ complexDef_631 ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    aux_sym_9507 (fun i => x i * ∏ p ∈ s, e p i) ∧ complexDef_631 (fun i => x i * ∏ p ∈ s, e p i) ≤ complexDef_631 x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_lem_490 h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨aux_sym_1323, aux_sym_1492.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (aux_sym_9946 : auxDef_13014) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) :
    T + aux_sym_161 g S ∈ aux_sym_10858 g r ∧ aux_sym_358 (T + aux_sym_161 g S) = aux_sym_358 T ∧ aux_sym_4028 (T + aux_sym_161 g S) = aux_sym_4028 T ∧
      aux_sym_9323 (T + aux_sym_161 g S) = aux_sym_9323 T + S ∧ ∀ k : aux_sym_3063 g r M, co M (T + aux_sym_161 g S) k = co M T k * ex (aux_sym_10135 S k.1 / 2) := by
  obtain ⟨-, a2, -, aux_sym_6438⟩ := (aux_sym_9946 g r).1 T hT
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ (a2.add hS)
  rw [aux_sym_6438]
  refine ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, fun ⟨o, c⟩ => ?_⟩
  rw [B.aux_eq_lem_12489 aux_sym_8407, B.aux_eq_lem_12489 hT, aux_sym_6691, aux_sym_5404, aux_sym_9087, B.aux_eq_lem_11177, add_div, B.aux_lem_32162, mul_assoc]

theorem eq_of_complex_lem_217 (t : aux_sym_6554 r → ℂ) (h : t none = 0) : ∃ S : aux_sym_3628 r, S.IsSymm ∧ ∀ o, aux_sym_10135 S o = t o := by
  obtain ⟨S, s1, s2, aux_sym_7098⟩ : ∃ S : aux_sym_3628 r, S.IsSymm ∧ (∀ i, S i i = t (B.aux_sym_92 i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.aux_sym_92 i) + t (B.aux_sym_92 j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.aux_sym_92 i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.aux_sym_92 i) + t (B.aux_sym_92 j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.aux_sym_92 j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [aux_sym_10135, h, dotProduct, aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [aux_sym_10135, show aux_decl_24 (aux_sym_1403 (some ⟨(i, i), h'⟩)) = _ from B.aux_eq_lem_12207 i]) (s2 i)
  · have e' : i < j := e
    have : aux_decl_24 (aux_sym_1403 (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, a, e'.ne]
      · by_cases b : k = j
        · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, b, e'.ne']
        · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, a, b]
    have h2 : aux_sym_10135 S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [aux_sym_10135, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, aux_sym_7098 i j e']
    ring

theorem aux_lem_21752 : auxDef_14050 := by
  intro X h0 h1 aux_sym_4253 hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := aux_sym_4253 r
  have aux_sym_9946 := X.aux_sym_2765.2.2.1
  have aux_sym_8036 : ∀ {g : ℕ}, ∀ T ∈ aux_sym_10858 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (aux_sym_358 T) hT.2).1 (aux_sym_4028 T *ᵥ aux_sym_1403 o))
    exact ⟨i, by rw [B.aux_eq_lem_12489 hT]; exact mul_ne_zero hi (B.aux_ne_zero_lem_866 _)⟩
  have aux_sym_1930 : ∀ {g : ℕ}, ∀ T ∈ aux_sym_10858 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := aux_sym_8036 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, aux_sym_10896⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (aux_sym_3063 g₁ r M) * Fintype.card (aux_sym_3063 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ ⟨⟨_, h_step_53533, h_step_23122, tb⟩, _, sU, aux_sym_829⟩ ad aux_sym_6589 => ?_⟩
  choose c hc using aux_sym_8036 T₁ t₁
  obtain ⟨S₁, h_step_49459, q₁⟩ := eq_of_complex_lem_217 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) aux_sym_9946 t₀ h_step_49459.neg
  obtain ⟨u₁, aux_sym_8753, aux_sym_10939, u4, h_step_45198⟩ := shift (M := M) aux_sym_9946 t₁ h_step_49459
  have aux_sym_3994 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ h_step_49459.neg
  rw [neg_neg] at aux_sym_3994
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [aux_sym_3994] at hz
  have hη : ∀ o, co M (T₁ + aux_sym_161 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_step_45198, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← aux_sym_8753] at ad
  rw [← aux_sym_10939] at aux_sym_6589
  have aux_sym_5940 := hc none
  clear aux_sym_8753 aux_sym_10939 h_step_45198 q₁ aux_sym_3994 hc
  generalize co M T₁ (none, c none) = η at hη aux_sym_5940
  generalize T₁ + aux_sym_161 g₁ S₁ = T at u₁ u4 hz hη ad aux_sym_6589
  have hj : ∀ o x y, ∃ j, co M (T₀ + aux_sym_161 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (aux_sym_4711 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + aux_sym_161 g₀ (-S₁)) i = co M (aux_sym_4711 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = aux_sym_638 (co M (aux_sym_4711 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := aux_sym_8036 _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [aux_sym_638, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := aux_lem_11204 h0 aux_sym_9236 (aux_sym_1930 _ aux_sym_5336)
  have z0 := le_of_complex_lem_21 h0 az
  obtain ⟨aux_sym_3354, aux_sym_3843⟩ := aux_lem_490 h1 az (aux_sym_1930 _ u₀) aux_sym_5940 hx
  obtain ⟨ar, pr⟩ := aux_sym_2832.aux_sym_2594.I.aux_lem_13630 h1 az z0
  obtain ⟨ay, aux_sym_10818⟩ := aux_lem_490 h1 ar (aux_sym_1930 _ u₁) (inv_ne_zero aux_sym_5940) hy
  obtain ⟨h_step_21207, aux_sym_7211⟩ := aux_sym_2832.aux_sym_2594.I.aux_lem_13630 h1 ay (le_of_complex_lem_21 h0 ay)
  have aux_sym_10513 : aux_sym_9152 k (co M (T₀ + aux_sym_161 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ aux_sym_5940, e, e']; exact aux_sym_9236 j j'
  have ry : aux_sym_9152 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero aux_sym_5940), e, e']; exact div_mem (aux_sym_9236 _ _) (aux_sym_9236 _ _)
  obtain ⟨D, χ, aux_sym_1531, D1, hχ, hL⟩ := ho L Y h_step_53533 aux_sym_829
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_1531.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : aux_sym_3628 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * aux_sym_9323 T).trace := ⟨_, rfl⟩
  have h_step_48035 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have aux_sym_4170 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [aux_sym_10896, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) aux_sym_4170
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have aux_sym_1305 : aux_sym_4062 (aux_sym_8277 1 (0 : aux_sym_2832.aux_sym_8656 g₁ r ℤ)) = 0 := by ext i j; simp [aux_sym_4062, aux_sym_8277]
  have step : ∀ (p : Fin r × Fin r) (K : AuxStruct297), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AuxStruct297, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      aux_sym_9507 ![1, ex (S₂ p.1 p.2 / 2)] ∧ complexDef_631 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (complexDef_631 (aux_sym_638 (co M T)) + 1) := by
    intro p K aux_sym_4889 h_step_55577
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, aux_sym_4889, h_step_55577 aux_sym_3657, fun i j => h_step_55577 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos aux_sym_4170))
      (sU.trans (Submodule.span_mono fun w ⟨aux_sym_3055, Z, aux_sym_2416, aux_sym_9490⟩ => ⟨aux_sym_3055, Z, fun i j => (aux_sym_2416 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), aux_sym_9490⟩))
      (fun w hw => by
        have := ad.2.2
        generalize aux_sym_822 (aux_sym_358 T) = aux_sym_5531 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, h_step_23122 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [aux_sym_1305, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have aux_sym_4847 : aux_decl_399 T (aux_sym_8277 1 0) = aux_sym_9323 T := by
      rw [aux_decl_399, aux_sym_1305]; ext i j; simp [aux_sym_6869, aux_sym_267]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * aux_decl_399 T (aux_sym_8277 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.aux_lem_4512, aux_sym_4847, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have aux_sym_3759 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finrank_le_of_complex_lem K₁ aux_sym_3759 m₁
    have h_step_35934 : aux_sym_9507 ![1, ex (S₂ p.1 p.2 / 2)] := aux_lem_11204 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_step_35934, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_step_35934).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (le_of_complex_lem_21 h0 h_step_35934) (Nat.one_le_cast.2 aux_sym_3759)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [le_of_complex_lem_21 h0 h_step_21207]))))
  obtain ⟨K, aux_sym_4889, h_step_55577, aux_sym_7216, aux_sym_2718⟩ := aux_decl_49 k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → aux_sym_3063 g₀ r M → ℂ := fun p i => ex (aux_decl_24 (aux_sym_1403 i.1) p.1 * (S₂ p.1 p.2 * aux_decl_24 (aux_sym_1403 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, aux_decl_24 (aux_sym_1403 i.1) j = 0 ∨ aux_decl_24 (aux_sym_1403 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534]
      · simp only [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.aux_eq_lem_5043]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.aux_eq_lem_5043]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, aux_sym_3314⟩ := shift (M := M) aux_sym_9946 t₀ (h_step_49459.neg.add h_step_48035)
  have aux_sym_8790 : co M (T₀ + aux_sym_161 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + aux_sym_161 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [aux_sym_3314, (shift aux_sym_9946 t₀ h_step_49459.neg).2.2.2.2, B.aux_eq_lem_11177, add_div, B.aux_lem_32162, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, aux_sym_10135, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have h_step_46605 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, h_step_49459.neg.add h_step_48035, ?_, h_step_55577, aux_sym_7216.trans ?_, ⟨v₀, aux_sym_4889, h_step_55577 aux_sym_3657, fun i j => ?_⟩, ?_⟩
  · have := (aux_sym_9204 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (aux_sym_9323 T) ((aux_sym_9946 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [h_step_46605, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right aux_sym_4170 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, aux_sym_2718 p hp]
    rw [aux_sym_8790, mul_div_mul_comm]
    exact mul_mem (h_step_55577 (aux_sym_10513 i j)) (div_mem (m i) (m j))
  · rw [aux_sym_8790]
    refine (aux_decl_96 h1 aux_sym_3354 (aux_sym_1930 _ u₀) (fun p => (step p k aux_sym_5555 le_rfl).elim fun _ h => h.2) (fun _ _ => B.aux_ne_zero_lem_866 _) he
      Finset.univ).2.trans ?_
    have aux_sym_3055 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have aux_sym_2416 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have aux_sym_9490 := one_le_pow₀ (n := a) aux_sym_3055
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right aux_sym_2416 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ aux_sym_3055 (Nat.le_add_left _ _)))) (by linarith))
    have aux_sym_4648 := aux_sym_7211.trans (mul_le_mul_of_nonneg_left (aux_sym_10818.trans pr) (Nat.cast_nonneg _))
    rw [h_step_46605, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at aux_sym_4648
    generalize Fintype.card (aux_sym_3063 g₁ r M) * Fintype.card (aux_sym_3063 (g₀ + g₁) r M) = q at aux_sym_4648 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at aux_sym_9490 ⊢
    have h_step_39768 : complexDef_631 (aux_sym_638 (co M T)) + 1 ≤ ((q : ℝ) + 1) * (complexDef_631 (co M (aux_sym_4711 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_step_39768 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans aux_sym_9490)),
      mul_le_mul_of_nonneg_right aux_sym_9490 z0]

end aux_sym_2832.AuxNs4500
