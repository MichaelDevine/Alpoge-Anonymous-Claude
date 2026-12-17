import Proofs.NumberField.NumberFieldMvpolyMatrixEq39

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_3096
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 E Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418)
open aux_sym_2832.aux_sym_7288.aux_sym_2880

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem aux_sym_7703 {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : aux_sym_10817 Y' κ' x ≤ aux_sym_10817 Y κ x :=
  fun _ h => aux_mem_lem_242 h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem aux_sym_1168 (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem aux_sym_74 (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem finrank_eq_lem_44 [CharZero F] {y : Φ → F} (h : AuxStruct23 X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ aux_sym_10817 (aux_sym_8248 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (aux_sym_10817 (aux_sym_8248 4 X) κ (Sum.elim x y)) = Module.finrank F (aux_sym_10817 (aux_sym_8248 4 X) κ x) := by
  have r : ∀ v ∈ aux_sym_10817 (aux_sym_8248 4 X) κ (Sum.elim x y), v ∘ .inl ∈ aux_sym_10817 (aux_sym_8248 4 X) κ x := fun v h => by
    have := aux_mem_lem_242 h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : aux_sym_10817 (aux_sym_8248 4 X) κ (Sum.elim x y) →ₗ[F] aux_sym_10817 (aux_sym_8248 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.aux_mem_lem_2447 w.2
    exact ⟨⟨_, aux_sym_7703 h.le subset_rfl a⟩, rfl⟩
end

theorem aux_sym_2842 {X K j K' : ℕ} {h S B : ℝ} (hX : aux_sym_6058 X) (a : h ≤ aux_sym_8248 K (aux_sym_8248 j X) * S) (b : S ≤ aux_sym_8248 3 X * B) (aux_sym_9577 : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ aux_sym_8248 K' X * B := by
  have : aux_sym_8248 K (aux_sym_8248 j X) * aux_sym_8248 3 X ≤ aux_sym_8248 K' X := ((Le.mul (j := K + j + 3) (fun _ => (aux_sym_3620.aux_eq_lem_8616 _ _ _).trans_le
    (aux_sym_3620.aux_le_lem_2757 (by omega) X)) fun _ => aux_sym_3620.aux_le_lem_2757 (by omega) X) hX).trans (aux_sym_3620.aux_le_lem_2757 l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) aux_sym_9577

theorem eq_zero_of_finrank_submodule_lem {g r M n : ℕ} {k : AuxStruct297} {X α : Type} [Fintype X] {D : AuxStruct232 g r M k X α} {W : Submodule k (D.aux_sym_7350 → k)}
    {d : Fin n → D.aux_sym_7350 → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.AuxNs2654 d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.aux_sym_1797 v (I j), fun _ _ => funext fun j => by
    simp [AuxStruct232.aux_sym_1797, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [AuxStruct232.aux_sym_1797, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, AuxStruct232.aux_sym_1797, h0]))

attribute [local irreducible] aux_sym_3620.E aux_sym_3620.aux_sym_8248 in
theorem aux_sym_216 (aux_sym_9137 : H.numberFieldPlaceMvpolyDef_36 (aux_sym_8248 20)) (t0 : auxDef_10400) (aux_sym_4725 : cardDef_59) (t2 : complexSumDef_10) (en : auxDef_11421) (aux_sym_6198 : aux_sym_10207) (aux_sym_6682 : auxDef_4493) : auxDef_11668 := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := aux_lem_24013 k hW
  have aux_sym_838 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.aux_sym_7269
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.aux_sym_7350 :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (aux_sym_3063 g r M) + Fintype.card X ≤ Fintype.card D.aux_sym_7350 :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have aux_sym_10146 : Fintype.card (α ⊕ Option (Fin 4 × aux_sym_6119 g M)) ≤ Fintype.card (α ⊕ AuxNs4034 g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = aux_sym_8248 9 N := ⟨_, rfl⟩
  have aux_sym_9563 : N ≤ n := hn ▸ aux_sym_3620.aux_le_lem_8309 9 N
  have aux_sym_8744 : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (finrankLogDef_3 k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ aux_sym_8248 9 N * B →
      a + b + (finrankLogDef_3 k + t + Module.finrank ℚ k) ≤ aux_sym_8248 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ aux_sym_8248 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .aux_lem_283 (by omega)) ((hN.mono aux_sym_9563).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.auxDef_206 ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (aux_sym_10817 P κ D.x) < ρ →
      ht D.x ≤ aux_sym_8248 (aux_sym_8248 (99 * ρ) n) P * (ht κ + (finrankLogDef_3 k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ h_step_16219 aux_sym_8061 rk
    rw [Nat.succ_mul] at h_step_16219
    have aux_sym_2268 := aux_sym_3620.aux_le_lem_8309 (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← aux_sym_3620.aux_eq_lem_8616]
    generalize aux_sym_8248 (99 * ρ) n = a at ih aux_sym_2268 ⊢
    generalize ρ * (2 * N) = m at ih h_step_16219
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.auxDef_206 ⊆ Set.range κ →
        Set.range (D.aux_sym_1797 δ) ∪ Set.range (D.aux_decl_181 δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → aux_sym_10817 P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.aux_sym_6854 δ Δ →
        (∀ φ, Sum.elim δ φ ∈ aux_sym_10817 P κ (Sum.elim D.x (D.aux_sym_5926 δ)) → φ = φ₀) →
        ht D.x ≤ aux_sym_8248 (a + 4 + 44 * 2 ^ n) P * (ht κ + (finrankLogDef_3 k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 un
      have cc : Fintype.card (γ ⊕ D.aux_sym_7350 ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, aux_sym_9368, s⟩ := aux_sym_212 (Sum.elim κ (Sum.elim D.x (D.aux_sym_5926 δ))) 0 ((hN.mono aux_sym_9563).mono h4) (cc.trans h4)
      have l := x1.trans (aux_sym_3620.aux_le_lem_8309 4 X)
      rcases ((aux_sym_7703 l subset_rfl).trans aux_sym_10106).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.aux_mem_lem_2447 (e.ge h7)
        obtain rfl := un φ (aux_sym_7703 l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s h_step_256 h2 b) h_step_21241
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [aux_sym_9449 κ]))
        rw [aux_sym_3620.aux_eq_lem_8616, ← aux_sym_3620.aux_eq_lem_8616 (a + 4)]
        exact aux_sym_3620.aux_lem_19385 _ (aux_sym_9368.trans (aux_sym_3620.aux_le_lem_2757 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have aux_sym_1303 : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have aux_sym_10046 : Fintype.card (γ ⊕ D.aux_sym_7350) ≤ n := by rw [Fintype.card_sum]; omega
    refine (aux_decl_771 aux_sym_9137 hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono aux_sym_9563).mono aux_sym_8061) aux_sym_10046 aux_sym_8061
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (aux_sym_3620.aux_le_lem_2757 ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .aux_decl_256 le_rfl | exact .aux_decl_256 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .aux_lem_283 (by omega)) ((hN.mono aux_sym_9563).mono aux_sym_2268)) P)) (by linarith [aux_sym_9449 κ]))
    have aux_sym_10766 := aux_sym_8061.trans x1
    have l := aux_sym_3620.aux_le_lem_8309 4 X
    have aux_sym_10729 : ht κ + 1 ≤ B := by linarith
    have aux_sym_9577 : 0 ≤ B := by linarith [aux_sym_9449 κ]
    replace rk := (Submodule.finrank_mono (aux_sym_7703 (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have aux_sym_5630 := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (aux_sym_9563.trans aux_sym_10766) s
    by_cases z : aux_sym_10817 (aux_sym_8248 4 X) κ D.x = ⊥
    · refine ((aux_sym_5261 (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v aux_sym_6589 e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (aux_sym_3620.aux_le_lem_2757 (by omega) X)) aux_sym_10729 (by linarith [aux_sym_9449 (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (aux_iff_lem_1940.2 (by rw [← e']; exact aux_le_lem_8982 s.le aux_sym_6589))]
      exact Sum.elim_zero_zero
    rcases aux_sym_6198 _ _ _ k _ _ _ D N κ ok hκ _ B z aux_sym_5630 fr aux_sym_10729 with ⟨δ, d1, d2, d3, aux_sym_5663, aux_sym_6133⟩ | ⟨q, d, d1, d2, d3, aux_sym_5663⟩
    · obtain ⟨Δ, hΔ⟩ := aux_sym_5630 δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.aux_sym_5926 δ)) := aux_sym_1168 _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine aux_sym_2842 s.aux_sym_7269 (fin _ (Sum.elim κ (D.aux_sym_5926 δ)) _ _ δ Δ 0 (hκ.trans (aux_sym_1168 _ _)) (by
        rw [d3, aux_sym_5663]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (aux_sym_10766.trans l) rk
        (aux_sym_7703 le_rfl (aux_sym_1168 _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [aux_eq_lem_13384]; exact aux_sym_8744 aux_sym_10766 hB aux_sym_9577 aux_sym_6133) aux_sym_9577 (by omega)
      have := h _ ((aux_lem_27073 (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.aux_sym_7269.aux_sym_8248 4))) (by simp)
      rw [aux_lem_14961, aux_lem_24532, aux_lem_24532] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => aux_sym_5630 _ (d2 i)
    have aux_sym_5555 := hκ.trans (aux_sym_1168 κ (D.aux_sym_1797 (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.aux_sym_7350 → k) φ ∈ aux_sym_10817 (aux_sym_8248 9 (aux_sym_8248 4 X)) (Sum.elim κ (D.aux_sym_1797 (d 0))) (Sum.elim D.x (D.aux_sym_5926 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (eq_zero_of_finrank_submodule_lem d1 d2 d3 (aux_sym_4725 _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((aux_sym_9563.trans aux_sym_10766).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (aux_sym_1168 _ _) (aux_sym_74 _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [aux_sym_3620.aux_eq_lem_8616] at inj
    have aux_sym_1247 := aux_sym_10766.trans (aux_sym_3620.aux_le_lem_8309 (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ aux_sym_3063 g r M) ⊕ D.aux_sym_7350 ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine aux_sym_2842 s.aux_sym_7269 (aux_decl_771 aux_sym_9137 hW (κ := Sum.elim κ (D.aux_sym_1797 (d 0))) (x := Sum.elim D.x (D.aux_sym_5926 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.aux_sym_7269.aux_sym_8248 (9 + 4)) cc aux_sym_1247
      (fun v aux_sym_6589 e => ?_) fun X' Y' B' aux_sym_2778 s' fr' hB' => ?_)
      (by rw [aux_eq_lem_13384]; exact aux_sym_8744 aux_sym_10766 hB aux_sym_9577 aux_sym_5663) aux_sym_9577 (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ aux_sym_3063 g r M → k) (Sum.elim (0 : D.aux_sym_7350 → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (aux_iff_lem_1940.2 (by rw [← e']; exact aux_sym_6589)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have aux_sym_2187 := aux_sym_2778.trans (aux_sym_3620.aux_le_lem_8309 4 X')
    have le := aux_sym_7703 (x := D.x) ((aux_sym_3620.aux_le_lem_2757 (by norm_num : 4 ≤ 9 + 4) X).trans aux_sym_2187) (aux_sym_1168 κ (D.aux_sym_1797 (d 0)))
    have h_step_32313 : 0 ≤ B' := by linarith [aux_sym_9449 (Sum.elim κ (D.aux_sym_1797 (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.aux_mem_lem_2447 (e.ge (d2 i))
      replace hφ := fun i => aux_sym_7703 s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok aux_sym_5555 _ _ _ (hΔ 0) (aux_sym_74 _ _) (aux_sym_7703 (hn ▸ aux_sym_1247.trans aux_sym_2187) subset_rfl (hφ 0))
      have hγ := aux_sym_6682 _ _ _ k _ _ _ D N _ ok aux_sym_5555 _ B' q d φ (by
        rw [finrank_eq_lem_44 s' fun φ h => inj φ (aux_sym_7703 aux_sym_2187 subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (aux_sym_74 _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine aux_sym_2842 s'.aux_sym_7269 (fin _ (Sum.elim (Sum.elim κ (D.aux_sym_1797 (d 0))) (D.aux_decl_181 (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (aux_sym_5555.trans (aux_sym_1168 _ _)) (Set.union_subset ((aux_sym_74 _ _).trans (aux_sym_1168 _ _)) (aux_sym_74 _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (aux_sym_1247.trans aux_sym_2187) rk ((aux_sym_7703 le_rfl (aux_sym_1168 _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, AuxStruct232.aux_sym_1797] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [aux_eq_lem_13384]; exact aux_sym_8744 (aux_sym_1247.trans aux_sym_2778) hB' h_step_32313 hγ) h_step_32313 le_rfl
      convert aux_sym_7703 aux_sym_2187 subset_rfl (sub_mem (aux_sym_7703 le_rfl (aux_sym_1168 _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact aux_sym_2842 s'.aux_sym_7269 (ih _ _ _ aux_sym_5555 (by rw [Fintype.card_sum]; omega) (aux_sym_1247.trans aux_sym_2187) (by omega))
        (hB'.trans (le_mul_of_one_le_left h_step_32313 (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.aux_sym_7269.aux_sym_8248 3))))) h_step_32313 (by omega)
  have b : 65536 ≤ N := hN
  have aux_sym_8407 : Fintype.card (α ⊕ Option (Fin 4 × aux_sym_6119 g M)) ≤ N := by omega
  have aux_sym_6691 : Fintype.card D.aux_sym_7350 + 1 ≤ N := by omega
  have aux_sym_5404 : aux_sym_8248 (99 * (Fintype.card D.aux_sym_7350 + 1)) n ≤ E 2 N := by
    rw [hn, aux_sym_3620.aux_eq_lem_8616]
    exact (aux_sym_3620.aux_le_lem_2757 (by omega) N).trans (aux_sym_3620.aux_decl_214 hN (show Fintype.card D.aux_sym_7350 + 2 ≤ N by omega))
  refine (key (Fintype.card D.aux_sym_7350 + 1) _ D.auxDef_206 n subset_rfl (((show Le 9 N _ from .add (.aux_decl_256 aux_sym_8407) (.mul (.aux_decl_256 aux_sym_6691)
    (.mul .aux_sym_373 (.aux_decl_256 le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [aux_sym_9449 D.auxDef_206]))
  exact ((aux_sym_3620.aux_le_lem_2757 aux_sym_5404 n).trans (aux_sym_3620.aux_lem_19385 _ ((aux_sym_3620.aux_le_lem_8309 _ n).trans aux_sym_5404))).trans_eq (aux_sym_3620.aux_eq_lem_13095 2 N).symm

end AuxNs893.AuxNs643
