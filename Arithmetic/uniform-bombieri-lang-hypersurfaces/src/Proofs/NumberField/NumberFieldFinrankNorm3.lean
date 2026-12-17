module
public import Proofs.NumberField.NumberFieldNormFinsetExists
public import Proofs.NumberField.NumberFieldNormLogLe
public import Proofs.NumberField.NumberFieldMvpolyAlgHomLe
public import Proofs.NumberField.NumberFieldMatrixExists
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq
public import Proofs.NumberField.NumberFieldFinrankLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

private theorem aux_lem_8610 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_le_lem_7437 {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_le_lem_106 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem aux_sym_5872 {k : Type} [Field k] {V : AuxNs4790 k} {D : V.AuxNs84} {U : V.X.affineOpens}
    {f : V.K} (hf : D.auxDef_9563 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.aux_decl_382) : AuxNs5534 x f := by
  have hu : AuxNs5534 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.aux_ne_zero_lem_859 x)] at h

private theorem log_of_number_field_lem (hL : AuxNs1230) {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, AuxNs5534 P.pt (f i))
    (c : aux_sym_9762 F → Fin (q + 1)) : (fun w : aux_sym_9762 F => -Real.log (w.norm (P.aux_sym_42 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.aux_sym_6882).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem aux_sym_385 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) {G₀ : ℕ → ℕ} (h_step_21497 : numberFieldNormDef G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : numberFieldFinrankNormDef_4 e err) (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ)
    (D : Fin p → V.AuxNs84) (hK : K.AuxNs3658) (hA : A.AuxNs6264) (hD : ∀ i, (D i).algHomDef_115) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_7133 : Fin p → V.AuxNs5602), K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 →
        (∀ i, (D i).numberFieldNormLogDef_8 (aux_sym_7133 i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.AuxStruct13 F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
            h_step_55577.aux_decl_136 P + (∑ w : T, (aux_sym_7133 (j w) F P w - w.1.aux_sym_4393)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * aux_sym_966.aux_decl_136 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := aux_sym_9862 k V A hA
  let h_step_45818 : Option (Option (Fin p)) → V.AuxNs84 := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, aux_sym_8036, heq⟩ := h_step_31185 k V (Option (Option (Fin p))) h_step_45818
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_of_number_field_lem h_step_55664 h_step_13557 aux_sym_9179 K hK 𝒜.τ 𝒜.independent
  choose sz aux_sym_2965 using (h_step_13557 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := aux_le_lem_7437
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have h_step_15592 : 𝒜.AuxNs32 g := ⟨by omega, fun i j => aux_lem_8610 (hgb (.inl (i, j))) (aux_sym_2965 _)⟩
  have h_step_22458 : aux_sym_9536 g 𝒜.τ φ := aux_lem_8610 (by omega) (aux_sym_2965 φ)
  have aux_sym_6822 : ∀ o i, aux_sym_9536 g 𝒜.τ (f o i) := fun o i => aux_lem_8610 (hgb (.inr (.inl (o, i)))) (aux_sym_2965 _)
  have h_step_34880 : ∀ l, aux_sym_9536 g 𝒜.τ (σ l) := fun l => aux_lem_8610 (hgb (.inr (.inr l))) (aux_sym_2965 _)
  have aux_sym_6613 : m ≤ g := by omega
  have h_step_17449 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, aux_sym_5944, h_step_18094⟩ := aux_lem_12518 h_step_26641 𝒜 aux_sym_8036 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_step_45818
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_7133 h_step_10913 h_step_22731 h_step_54600 => ?_⟩
  let N : ℕ+ := aux_decl_18 (G₀ g)
  obtain ⟨aux_sym_6374, aux_sym_1206⟩ := aux_sym_8067 hL h_step_32577 𝒜 K h_step_55577 (f none) h_step_10913 (hf none) N
  obtain ⟨aux_sym_7888, h_step_35558⟩ := aux_sym_8067 hL h_step_32577 𝒜 A aux_sym_966 (f (some none)) h_step_22731 (hf (some none)) N
  choose aux_sym_3402 h_step_22190 using fun i => aux_sym_8067 hL h_step_32577 𝒜 (D i) (aux_sym_7133 i) (f (some (some i))) (h_step_54600 i)
    (hf (some (some i))) N
  obtain ⟨N'', h_step_48616⟩ := number_field_finrank_le_lem_6 hL h_step_7441 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let aux_sym_7322 : ℕ+ := aux_sym_6374 * aux_sym_7888 * ∏ i, aux_sym_3402 i
  have h_step_2288 : aux_sym_6374 ∣ aux_sym_7322 := dvd_mul_of_dvd_left (dvd_mul_right aux_sym_6374 aux_sym_7888) _
  have h_step_8017 : aux_sym_7888 ∣ aux_sym_7322 := dvd_mul_of_dvd_left (dvd_mul_left aux_sym_7888 aux_sym_6374) _
  have h_step_45764 : ∀ i, aux_sym_3402 i ∣ aux_sym_7322 := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (aux_sym_7322 : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_step_8033 hE T j => ?_⟩
  obtain ⟨aux_sym_3246, hunit, hsupp, h_step_833⟩ := h_step_18094 F P h_step_8033
  have h_step_40313 := (h_step_21497 g k V q s 𝒜 h_step_15592 F P aux_sym_3246).resolve_left
    (h_step_833 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => aux_sym_4372 𝒜 P ⟨0, aux_sym_3246 0⟩ w
  have h_step_40667 : ∀ (w : aux_sym_9762 F) j, w.norm (P.aux_sym_42 (𝒜.t (c w) j)) ≤ w.bound N := fun w => h_step_40313 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ h_step_15592 hφ h_step_22458
    (fun i => ⟨hf none i, aux_sym_6822 none i⟩) hσ aux_sym_6613 h_step_34880 (fun i => ⟨hf (some none) i, aux_sym_6822 (some none) i⟩) F P aux_sym_3246).resolve_left
    (h_step_833 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), aux_sym_6822 _ _⟩)
  obtain ⟨h_step_48776, h_step_10141⟩ : ∃ u : aux_sym_9762 F → ℝ, ∀ w (h : w ∈ T), u w = aux_sym_7133 (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then aux_sym_7133 (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨aux_sym_3610, h_step_48527⟩ : ∃ u : aux_sym_9762 F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.aux_sym_42 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.aux_sym_42 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have h_step_49687 : ∑ w : T, (aux_sym_7133 (j w) F P w - w.1.aux_sym_4393) = ∑ w ∈ T, (h_step_48776 w - w.aux_sym_4393) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_step_10141 w w.2]
  have h_step_28567 : ∑ w : T, (-Real.log (w.1.norm (P.aux_sym_42 (f (some (some (j w))) (c w)))) - w.1.aux_sym_4393) =
      ∑ w ∈ T, (aux_sym_3610 w - w.aux_sym_4393) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_step_48527 w w.2]
  have h_step_33515 : ∀ w : aux_sym_9762 F, |h_step_55577 F P w - -Real.log (w.norm (P.aux_sym_42 (f none (c w))))| ≤ Real.log (w.bound aux_sym_7322) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (aux_sym_1206 F P w (c w) (hc w).1 (hsupp none) (h_step_40667 w)).trans (log_le_lem_106 hL w h_step_2288)
  have h_step_51502 : ∀ w : aux_sym_9762 F, |aux_sym_966 F P w - -Real.log (w.norm (P.aux_sym_42 (f (some none) (c w))))| ≤
      Real.log (w.bound aux_sym_7322) := fun w => by
    rw [sub_neg_eq_add]
    exact (h_step_35558 F P w (c w) (hc w).1 (hsupp (some none)) (h_step_40667 w)).trans (log_le_lem_106 hL w h_step_8017)
  have h_step_46571 : ∀ w ∈ T, h_step_48776 w ≤ aux_sym_3610 w + Real.log (w.bound aux_sym_7322) := fun w hw => by
    rw [h_step_10141 w hw, h_step_48527 w hw]
    have h₁ := (le_abs_self _).trans
      (h_step_22190 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (h_step_40667 w))
    have h₂ := log_le_lem_106 hL w (h_step_45764 (j ⟨w, hw⟩))
    linarith
  have hfK := log_of_number_field_lem hL P (f none)
    (fun i => aux_sym_5872 (hf none i) (aux_sym_3246 i) (hsupp none)) c
  have aux_sym_8976 := h_step_48616 F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) h_step_40667
  have hest := aux_sym_7691 hL aux_sym_7322 N'' (fun w => h_step_55577 F P w) (fun w => aux_sym_966 F P w)
    (fun w => -Real.log (w.norm (P.aux_sym_42 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.aux_sym_42 (f (some none) (c w))))) h_step_48776 aux_sym_3610 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_step_17449 hfK aux_sym_8976.1 h_step_33515 h_step_51502 h_step_46571
    (by rw [← h_step_28567]; exact hineq) aux_sym_8976.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have aux_sym_8921 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_step_49687] at ⊢
  unfold AuxNs5602.aux_decl_136
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [aux_sym_8921] at hest
  linarith [hest]

end aux_sym_5167.AuxNs416.AuxNs973
