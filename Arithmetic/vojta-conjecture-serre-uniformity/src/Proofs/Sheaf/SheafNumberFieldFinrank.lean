module
public import Proofs.Sheaf.SheafNumberFieldMvpoly
public import Proofs.NumberField.NumberFieldNormFinsetExists
public import Proofs.NumberField.NumberFieldNormLogLe
public import Proofs.NumberField.NumberFieldMvpolyAlgHomLe
public import Proofs.NumberField.NumberFieldMatrixExists
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq
public import Proofs.NumberField.NumberFieldFinrankLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs3943
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790
open aux_sym_5167.AuxNs416.AuxNs973 (aux_lem_12518 number_field_finrank_le_lem_6 aux_sym_7691 aux_sym_4372 exists_of_number_field_lem)

theorem aux_sym_5872 {k : Type} [Field k] {V : AuxNs4790 k} {D : V.AuxNs84} {U : V.X.affineOpens}
    {f : V.K} (hf : D.auxDef_9563 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.aux_decl_382) : AuxNs5534 x f := by
  have hu : AuxNs5534 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.aux_ne_zero_lem_859 x)] at h

theorem log_of_number_field_lem (hL : AuxNs1230) {k : Type} [Field k] {V : AuxNs4790 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, AuxNs5534 P.pt (f i))
    (c : aux_sym_9762 F → Fin (q + 1)) : (fun w : aux_sym_9762 F ↦ -Real.log (w.norm (P.aux_sym_42 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.aux_sym_6882).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem aux_sym_385 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : AuxNs416.numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) (h_step_17875 : AuxNs3527) (h_step_739 : AuxNs4368.numberFieldNormLogDef_2) {G₀ : ℕ → ℕ}
    (h_step_21497 : numberFieldNormDef G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : AuxNs4368.numberFieldFinrankNormDef_4 e err)
    (k : Type) [Field k] [NumberField k] (V : AuxNs4790 k) (K A : V.AuxNs84) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.AuxNs3658) (hA : A.AuxNs6264)
    (hYW : ∀ i, auxDef_13720 (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_step_55577 aux_sym_966 : V.AuxNs5602) (aux_sym_4378 aux_sym_3329 : Fin p → V.AuxNs5602), K.numberFieldNormLogDef_8 h_step_55577 → A.numberFieldNormLogDef_8 aux_sym_966 →
        (∀ i, numberFieldNormLogDef_8 (Y i) (aux_sym_4378 i)) → (∀ i, numberFieldNormLogDef_8 (W i) (aux_sym_3329 i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (aux_sym_9762 F)) (j : T → Fin p),
              h_step_55577.aux_decl_136 P + (∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - aux_sym_3329 (j w) F P w - w.1.aux_sym_4393)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * aux_sym_966.aux_decl_136 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := aux_sym_9862 k V A hA
  let h_step_45818 : Bool → V.AuxNs84 := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, aux_sym_8036, heq⟩ := h_step_31185 k V Bool h_step_45818
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_of_number_field_lem h_step_55664 h_step_13557 aux_sym_9179 K hK 𝒜.τ 𝒜.independent
  choose sz aux_sym_2965 using (h_step_13557 k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose aux_sym_1400 hI hI0 h_step_15941 using fun o ↦ aux_sym_4179 h_step_17875 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := aux_le_lem_7471 aux_sym_1400
  obtain ⟨g₁, hg₁⟩ := aux_le_lem_7471 fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := aux_le_lem_7471 fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := aux_le_lem_7471 fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := aux_le_lem_7471 fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨h_step_40358, h_step_39385⟩ := aux_le_lem_7471 fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_7471 fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + h_step_40358 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have h_step_15592 : 𝒜.AuxNs32 g := ⟨by omega, fun i j ↦ aux_sym_10705 (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (aux_sym_2965 _)⟩
  have h_step_22458 : aux_sym_9536 g 𝒜.τ φ := aux_sym_10705 (by omega) (aux_sym_2965 φ)
  have aux_sym_6822 : ∀ b i, aux_sym_9536 g 𝒜.τ (f b i) := fun b i ↦ aux_sym_10705 (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (aux_sym_2965 _)
  have h_step_34880 : ∀ l, aux_sym_9536 g 𝒜.τ (σ l) := fun l ↦ aux_sym_10705 (by have := hg₃ l; omega) (aux_sym_2965 _)
  have aux_sym_6613 : m ≤ g := by omega
  have h_step_17449 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have h_step_51127 : ∀ o a, sumDef_33 (I o) (𝒜.U a) (H o a) := fun o a ↦
    h_step_15941 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, aux_sym_9536 g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact aux_sym_10705 (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (aux_sym_2965 _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact aux_lem_19447 _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := h_step_39385 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast h_step_7816 i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, h_step_36164, h_step_51145⟩ := aux_lem_12518 h_step_26641 𝒜 aux_sym_8036 (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_step_45818
  have h_step_11975 : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (h_step_17875 k V (Y i)).1 (hYW i).1
    · exact (h_step_17875 k V (W i)).1 (hYW i).2.1
  let h_step_15626 : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, aux_sym_5944, h_step_43784⟩ := (h_step_26641 k V).2.2 _ h_step_15626 (by rintro (_ | o); exacts [h_step_36164, h_step_11975 o])
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837 ↦ ?_⟩
  let N : ℕ+ := aux_decl_18 (G₀ g)
  obtain ⟨aux_sym_6374, aux_sym_1206⟩ := AuxNs973.aux_sym_8067 hL h_step_32577 𝒜 K h_step_55577 (f false) h_step_10913 (hf false) N
  obtain ⟨aux_sym_7888, h_step_35558⟩ := AuxNs973.aux_sym_8067 hL h_step_32577 𝒜 A aux_sym_966 (f true) h_step_22731 (hf true) N
  let aux_sym_6043 : Fin p ⊕ Fin p → V.AuxNs5602 := Sum.elim aux_sym_4378 aux_sym_3329
  have h_step_25211 : ∀ o, numberFieldNormLogDef_8 (I o) (aux_sym_6043 o) := by
    rintro (i | i)
    exacts [h_step_5984 i, h_step_55837 i]
  choose aux_sym_7768 h_step_15713 using fun o ↦ aux_sym_8067 hL h_step_739 𝒜 (I o) (aux_sym_6043 o) (H o) (h_step_25211 o) (h_step_51127 o) N
  obtain ⟨N'', h_step_48616⟩ := number_field_finrank_le_lem_6 hL h_step_7441 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let aux_sym_7322 : ℕ+ := aux_sym_6374 * aux_sym_7888 * ∏ o, aux_sym_7768 o
  let NT : ℕ+ := aux_sym_7322 ^ (M₀ + 1)
  have h_step_2288 : aux_sym_6374 ∣ aux_sym_7322 := dvd_mul_of_dvd_left (dvd_mul_right aux_sym_6374 aux_sym_7888) _
  have h_step_8017 : aux_sym_7888 ∣ aux_sym_7322 := dvd_mul_of_dvd_left (dvd_mul_left aux_sym_7888 aux_sym_6374) _
  have h_step_4738 : ∀ o, aux_sym_7768 o ∣ aux_sym_7322 := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have h_step_53920 : aux_sym_7322 ∣ NT := dvd_pow_self aux_sym_7322 (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_step_8033 hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (h_step_15626 o : Set V.X) := fun o h ↦ h_step_8033 (h_step_43784 o h)
  obtain ⟨aux_sym_3246, hunit, hsupp, h_step_833⟩ := h_step_51145 F P (hoff none)
  have h_step_40073 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have h_step_40313 := (h_step_21497 g k V q s 𝒜 h_step_15592 F P aux_sym_3246).resolve_left
    (h_step_833 _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ aux_sym_4372 𝒜 P ⟨0, aux_sym_3246 0⟩ w
  have h_step_40667 : ∀ (w : aux_sym_9762 F) l, w.norm (P.aux_sym_42 (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ h_step_40313 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ h_step_15592 hφ h_step_22458
    (fun i ↦ ⟨hf false i, aux_sym_6822 false i⟩) hσ aux_sym_6613 h_step_34880 (fun i ↦ ⟨hf true i, aux_sym_6822 true i⟩) F P aux_sym_3246).resolve_left
    (h_step_833 _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), h_step_51127 (.inl (j w)) (b w), h_step_51127 (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨h_step_48776, h_step_10141⟩ : ∃ u : aux_sym_9762 F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * aux_sym_4378 (j ⟨w, h⟩) F P w - aux_sym_3329 (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * aux_sym_4378 (j ⟨w, h⟩) F P w - aux_sym_3329 (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨aux_sym_3610, h_step_48527⟩ : ∃ u : aux_sym_9762 F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.aux_sym_42 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.aux_sym_42 (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.aux_sym_42 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.aux_sym_42 (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have h_step_49687 : ∑ w : T, ((c (j w) : ℝ) * aux_sym_4378 (j w) F P w - aux_sym_3329 (j w) F P w - w.1.aux_sym_4393) =
      ∑ w ∈ T, (h_step_48776 w - w.aux_sym_4393) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_step_10141 w w.2]
  have h_step_28567 : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.aux_sym_42 (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.aux_sym_42 (H (.inr (j w)) (b w) i))) - w.1.aux_sym_4393) =
      ∑ w ∈ T, (aux_sym_3610 w - w.aux_sym_4393) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_step_48527 w w.2]
  have h_step_29587 : ∀ w : aux_sym_9762 F, 0 ≤ Real.log (w.bound aux_sym_7322) := fun w ↦ Real.log_nonneg ((hL F).2.1 w aux_sym_7322 1).1
  have h_step_38920 : ∀ w : aux_sym_9762 F, ((M₀ : ℝ) + 1) * Real.log (w.bound aux_sym_7322) = Real.log (w.bound NT) := fun w ↦ by
    rw [log_eq_lem_103 hL w aux_sym_7322 (M₀ + 1)]
    push_cast
    ring
  have h_step_33515 : ∀ w : aux_sym_9762 F, |h_step_55577 F P w - -Real.log (w.norm (P.aux_sym_42 (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((aux_sym_1206 F P w (b w) (hb w).1 (hsupp false) (h_step_40667 w)).trans (log_le_of_number_field_lem_28 hL w h_step_2288)).trans
        (log_le_of_number_field_lem_28 hL w h_step_53920)
  have h_step_51502 : ∀ w : aux_sym_9762 F, |aux_sym_966 F P w - -Real.log (w.norm (P.aux_sym_42 (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((h_step_35558 F P w (b w) (hb w).1 (hsupp true) (h_step_40667 w)).trans (log_le_of_number_field_lem_28 hL w h_step_8017)).trans
        (log_le_of_number_field_lem_28 hL w h_step_53920)
  have h_step_46571 : ∀ w ∈ T, h_step_48776 w ≤ aux_sym_3610 w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [h_step_10141 w hw, h_step_48527 w hw, ← h_step_38920 w]
    set i := j ⟨w, hw⟩
    have hY : |aux_sym_4378 i F P w + Real.log (⨆ l, w.norm (P.aux_sym_42 (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (aux_sym_7768 (.inl i))) :=
      h_step_15713 (.inl i) F P w (b w) (hb w).1 (h_step_40073 (.inl i)) (h_step_40667 w)
    have hW : |aux_sym_3329 i F P w + Real.log (⨆ l, w.norm (P.aux_sym_42 (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (aux_sym_7768 (.inr i))) :=
      h_step_15713 (.inr i) F P w (b w) (hb w).1 (h_step_40073 (.inr i)) (h_step_40667 w)
    have hY' := (le_abs_self _).trans (hY.trans (log_le_of_number_field_lem_28 hL w (h_step_4738 (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (log_le_of_number_field_lem_28 hL w (h_step_4738 (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have h_step_44954 := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound aux_sym_7322) ≤ M₀ * Real.log (w.bound aux_sym_7322) :=
      mul_le_mul_of_nonneg_right (hcM i) (h_step_29587 w)
    nlinarith
  have hfK := log_of_number_field_lem hL P (f false)
    (fun i ↦ aux_sym_5872 (hf false i) (aux_sym_3246 i) (hsupp false)) b
  have aux_sym_8976 := h_step_48616 F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) h_step_40667
  have hest := aux_sym_7691 hL NT N'' (fun w ↦ h_step_55577 F P w) (fun w ↦ aux_sym_966 F P w)
    (fun w ↦ -Real.log (w.norm (P.aux_sym_42 (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.aux_sym_42 (f true (b w))))) h_step_48776 aux_sym_3610 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_step_17449 hfK aux_sym_8976.1 h_step_33515 h_step_51502 h_step_46571
    (by rw [← h_step_28567]; exact hineq) aux_sym_8976.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have aux_sym_8921 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_step_49687]
  unfold AuxNs5602.aux_decl_136
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [aux_sym_8921] at hest
  linarith [hest]

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs3943
