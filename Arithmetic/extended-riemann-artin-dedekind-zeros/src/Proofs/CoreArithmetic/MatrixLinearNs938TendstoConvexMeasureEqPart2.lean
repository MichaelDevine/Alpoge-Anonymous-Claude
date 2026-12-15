module

public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u

variable {R : Type} [CommRing R] {M : CoreArithmeticNs3730.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_zero_lem_780 (A B C : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) :=
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (convex_measure_le_lem_2974 M A B C) (convex_measure_le_lem_2974 M C B A)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

scoped instance h_step_hyp_13626 : PseudoEMetricSpace (M.toCoreArithmeticNs170.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by
    show M.rel A A + M.rel A A = 0
    simp [matrix_linear_eq_zero_lem_1078]
  edist_comm A B := add_comm _ _
  edist_triangle := convex_measure_eq_zero_lem_780

theorem core_arithmetic_le_lem_1270 (A B : M.toCoreArithmeticNs170.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem core_arithmetic_le_lem_2024 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem tendsto_iff_lem_12 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_lem_6 {α : Type*} {l : Filter α} {A : α → M.toCoreArithmeticNs170.Sub ι} {B : M.toCoreArithmeticNs170.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem core_arithmetic_iff_lem_8 {A : ℕ → M.toCoreArithmeticNs170.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun m hm n hn => (core_arithmetic_le_lem_2024 _ _).trans (hk m hm n hn).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ, h_le_hyp_7184⟩ := exists_between hε
    obtain ⟨k, hk⟩ := h _ (ENNReal.half_pos hδ.ne')
    exact ⟨k, fun m hm n hn => ((add_le_add (hk m hm n hn) (hk n hn m hm)).trans
      (ENNReal.add_halves δ).le).trans_lt h_le_hyp_7184⟩

theorem core_arithmetic_eq_of_tendsto_lem_6 {N : CoreArithmeticNs3872.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toCoreArithmeticNs170.Sub ι}
    {B C : N.toCoreArithmeticNs170.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h := add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable hB hC))
  exact le_antisymm (N.strict h.1) (N.strict h.2)

theorem core_arithmetic_le_of_cont_lem_2 : Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun p q => ?_
  show M.rel p.1 p.2 ≤ M.rel q.1 q.2 + 2 * edist p q
  rw [Prod.edist_eq, two_mul]
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + M.rel q.1 q.2 + M.rel q.2 p.2 :=
        (convex_measure_le_lem_2974 M _ q.2 _).trans (add_le_add (convex_measure_le_lem_2974 M _ _ _) le_rfl)
    _ = M.rel q.1 q.2 + (M.rel p.1 q.1 + M.rel q.2 p.2) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add ((core_arithmetic_le_lem_2024 _ _).trans (le_max_left _ _))
        ((tendsto_iff_lem_12 _ _).trans (le_max_right _ _)))

theorem cont_prop_lem_84 {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B =>
    show M.rel (f A) (f B) + M.rel (f B) (f A) ≤ M.rel A B + M.rel B A
    from add_le_add (h A B) (h B A)).continuous

theorem core_arithmetic_eq_of_cont_lem_10 {f : M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub ι → M.toCoreArithmeticNs170.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => f p.1 p.2 := by
  have hL : LipschitzWith 2 fun p : M.toCoreArithmeticNs170.Sub ι × M.toCoreArithmeticNs170.Sub ι => f p.1 p.2 := fun p q => by
    rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
    calc edist (f p.1 p.2) (f q.1 q.2)
          = M.rel (f p.1 p.2) (f q.1 q.2) + M.rel (f q.1 q.2) (f p.1 p.2) := rfl
      _ ≤ (M.rel p.1 q.1 + M.rel p.2 q.2) + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
          add_le_add (h _ _ _ _) (h _ _ _ _)
      _ = edist p.1 q.1 + edist p.2 q.2 := by simp only [core_arithmetic_le_lem_1270]; ring
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hL.continuous

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toCoreArithmeticNs170.Sub ι} {S S' : M.toCoreArithmeticNs170.Sub ι}
  {B : α → M.toCoreArithmeticNs170.Sub κ} {T : M.toCoreArithmeticNs170.Sub κ}
theorem tendsto_eq_lem_432 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (core_arithmetic_le_of_cont_lem_2.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem matrix_tendsto_eq_lem (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((cont_prop_lem_84 (convex_measure_le_of_mono_lem M t)).tendsto S).comp h
theorem tendsto_eq_of_matrix_lem (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).tensorLiouvilleDef_10 t) l (𝓝 (T.tensorLiouvilleDef_10 t)) :=
  ((cont_prop_lem_84 (matrix_linear_le_of_matrix_lem_42 M t)).tendsto T).comp h
theorem tendsto_eq_lem_8 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  ((core_arithmetic_eq_of_cont_lem_10 (f := fun X Y : M.toCoreArithmeticNs170.Sub ι => X ⊓ Y)
    fun X X' Y Y' => core_arithmetic_le_lem_6790 M X X' Y Y').tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_eq_lem_4 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  rw [PlacedTensorLiouville.MatrixLinearNs938.tendsto_iff_lem_6] at h h' ⊢
  refine tendsto_nhds_bot_mono' (by simpa using h.add h') fun x => ?_
  calc _ ≤ (M.rel (A x) S + M.rel (A' x) S') + (M.rel S (A x) + M.rel S' (A' x)) :=
        add_le_add (core_arithmetic_le_lem_1324 M _ _ _ _) (core_arithmetic_le_lem_1324 M _ _ _ _)
    _ = _ := by ring
end Tendsto

private theorem tendsto_exists_of_sum_lem (hM : M.CompleteVarieties) (u : ℕ → M.toCoreArithmeticNs170.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  set s : ℕ → ℝ≥0∞ := fun j => edist (u j) (u (j + 1))
  set T : ℕ → ℝ≥0∞ := fun n => ∑' k, s (k + n)
  have h_tendsto_hyp_36 : Tendsto T atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add s h
  have hTfin (n : ℕ) : T n ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) s)
  have mvpoly_poly_ideal_exists_lem_42 (j : ℕ) : M.rel (u (j + 1)) (u j) ≤ s j := tendsto_iff_lem_12 _ _
  have h_step_hyp_8128 (j : ℕ) : M.rel (u j) (u (j + 1)) ≤ s j := core_arithmetic_le_lem_2024 _ _
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → ℕ → M.toCoreArithmeticNs170.Sub ι, (∀ n, P n 0 = u n) ∧
      ∀ n m, P n (m + 1) = P n m ⊔ u (n + (m + 1)) :=
    ⟨fun n m => Nat.rec (motive := fun _ => M.toCoreArithmeticNs170.Sub ι) (u n) (fun k X => X ⊔ u (n + (k + 1))) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have h_mono_hyp_28 : ∀ n, Monotone (P n) := fun n =>
    monotone_nat_of_le_succ fun m => by rw [hPs]; exact le_sup_left
  have h_supp_sum_mem_hyp_8 : ∀ n m, u (n + m) ≤ P n m := by
    rintro n (_ | m)
    · exact (hP0 n).ge
    · rw [hPs]; exact le_sup_right
  have h_step_hyp_50318 : ∀ n m, M.rel (P n m) (u n) ≤ T n := by
    intro n m
    have key : M.rel (P n m) (u n) ≤ ∑ i ∈ Finset.range m, s (i + n) := by
      induction m with
      | zero => simp [hP0, matrix_linear_eq_zero_lem_1078]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range m, s (i + n))]
        refine (convex_measure_le_lem_2974 M _ (P n m) _).trans (add_le_add ?_ ih)
        rw [hPs, sup_comm, matrix_linear_eq_lem_12718]
        calc M.rel (u (n + (m + 1))) (P n m) ≤ M.rel (u (n + (m + 1))) (u (n + m)) :=
              convex_measure_le_lem_3936 M _ (h_supp_sum_mem_hyp_8 n m)
          _ ≤ s (m + n) := by rw [add_comm m n]; exact mvpoly_poly_ideal_exists_lem_42 (n + m)
    exact key.trans (ENNReal.sum_le_tsum _)
  choose D h_prod_le_hyp_10 h_step_hyp_55506 using fun n => hM.up (P n) (h_mono_hyp_28 n)
    (ne_top_of_le_ne_top (hTfin n) (iSup_le fun m => by rw [hP0]; exact h_step_hyp_50318 n m))
  have h_coeff_hyp_80 : ∀ n k, M.rel (u (n + k)) (D n) = 0 := fun n k =>
    nonpos_iff_eq_zero.1 ((convex_measure_le_lem_2974 M _ (P n k) _).trans
      (by rw [M.convex_measure_eq_zero_lem_766 (h_supp_sum_mem_hyp_8 n k), h_prod_le_hyp_10 n k, add_zero]))
  have h_step_hyp_36800 (n : ℕ) : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((h_step_hyp_55506 n).add_const (T n)) fun m =>
      (convex_measure_le_lem_2974 M (D n) (P n m) (u n)).trans (add_le_add le_rfl (h_step_hyp_50318 n m))
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → M.toCoreArithmeticNs170.Sub ι, F 0 = D 0 ∧ ∀ n, F (n + 1) = F n ⊓ D (n + 1) :=
    ⟨fun n => Nat.rec (motive := fun _ => M.toCoreArithmeticNs170.Sub ι) (D 0) (fun k X => X ⊓ D (k + 1)) n,
      rfl, fun _ => rfl⟩
  have h_step_hyp_61420 : Antitone F := antitone_nat_of_succ_le fun n => by rw [hFs]; exact inf_le_left
  have h_finite_hyp_38 : ∀ n, F n ≤ D n := by
    rintro (_ | n)
    · exact hF0.le
    · rw [hFs]; exact inf_le_right
  have huF (m n : ℕ) (hn : m ≤ n) : M.rel (u n) (F m) = 0 := by
    induction m generalizing n with
    | zero => simpa [hF0] using h_coeff_hyp_80 0 n
    | succ m ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have key := core_arithmetic_le_lem_6790 M (u (m + 1 + k)) (F m) (u (m + 1 + k)) (D (m + 1))
      rwa [inf_idem, ih _ (by omega), h_coeff_hyp_80, add_zero, ← hFs, nonpos_iff_eq_zero] at key
  have hu0 : ∀ n, M.rel (u 0) (u n) ≤ ∑' j, s j := by
    intro n
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp [matrix_linear_eq_zero_lem_1078]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (convex_measure_le_lem_2974 M _ (u n) _).trans (add_le_add ih (h_step_hyp_8128 n))
  have hbound (n : ℕ) : M.rel (F 0) (F n) ≤ T 0 + ∑' j, s j := by
    refine (convex_measure_le_lem_2974 M _ (u n) _).trans ?_
    rw [hF0, huF n n le_rfl, add_zero]
    exact (convex_measure_le_lem_2974 M _ (u 0) _).trans (add_le_add (h_step_hyp_36800 0) (hu0 n))
  obtain ⟨E, h_le_hyp_8260, h_step_hyp_41886⟩ := hM.down F h_step_hyp_61420
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTfin 0, h⟩) (iSup_le hbound))
  refine ⟨E, PlacedTensorLiouville.MatrixLinearNs938.tendsto_iff_lem_6.2 ?_⟩
  refine tendsto_nhds_bot_mono' (by simpa using h_step_hyp_41886.add h_tendsto_hyp_36) fun n => add_le_add ?_ ?_
  · exact (convex_measure_le_lem_2974 M _ (F n) _).trans (by rw [huF n n le_rfl, zero_add])
  · refine (convex_measure_le_lem_2974 M _ (F n) _).trans ?_
    rw [h_le_hyp_8260 n, zero_add]
    exact (convex_measure_le_lem_2076 M (h_finite_hyp_38 n) _).trans (h_step_hyp_36800 n)

theorem convex_measure_eq_lem_5746 (hM : M.CompleteVarieties) : CompleteSpace (M.toCoreArithmeticNs170.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu => ?_
  refine tendsto_exists_of_sum_lem hM u (ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le))
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

theorem tendsto_eq_lem_416 (hM : M.CompleteVarieties) {A : ℕ → M.toCoreArithmeticNs170.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) :=
  haveI := PlacedTensorLiouville.MatrixLinearNs938.convex_measure_eq_lem_5746 (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem core_arithmetic_exists_lem_1276 {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  rcases eq_or_ne (⨆ n, a n) 0 with h0 | h0
  · exact ⟨0, fun m => (le_iSup a m).trans (h0.le.trans (zero_le))⟩
  · obtain ⟨k, hk⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self h h0 hε.ne')
    refine ⟨k, fun m => (le_iSup a m).trans ?_⟩
    rw [add_comm]
    exact tsub_le_iff_right.1 hk.le

theorem core_arithmetic_prop_of_mono_lem_4 {A : ℕ → M.toCoreArithmeticNs170.Sub ι} (hA : Monotone A)
    (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) : CauchySeq A := by
  refine PlacedTensorLiouville.MatrixLinearNs938.core_arithmetic_iff_lem_8.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_1276 h hε
  have hfin : M.rel (A k) (A 0) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  refine ⟨k, fun m hm n hn => (convex_measure_le_lem_3936 M _ (hA hn)).trans ?_⟩
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [← M.rel_add (hA (Nat.zero_le k)) (hA hm)]
  exact hk m

theorem core_arithmetic_prop_lem_1726 {A : ℕ → M.toCoreArithmeticNs170.Sub ι} (hA : Antitone A)
    (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) : CauchySeq A := by
  refine PlacedTensorLiouville.MatrixLinearNs938.core_arithmetic_iff_lem_8.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_1276 h hε
  have hfin : M.rel (A 0) (A k) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  refine ⟨k, fun m hm n hn => (convex_measure_le_lem_2076 M (hA hm) _).trans ?_⟩
  refine ENNReal.le_of_add_le_add_left hfin ?_
  rw [← M.rel_add (hA hn) (hA (Nat.zero_le k)), add_comm]
  exact hk n

private theorem tendsto_prop_lem_36 {α : Type*} {l : Filter α} {a b : α → ℝ≥0∞}
    (h : Tendsto (fun x => a x + b x) l (𝓝 0)) : Tendsto a l (𝓝 0) ∧ Tendsto b l (𝓝 0) :=
  ⟨tendsto_nhds_bot_mono' h fun _ => le_self_add, tendsto_nhds_bot_mono' h fun _ => le_add_self⟩

theorem core_arithmetic_prop_of_tendsto_lem_18
    (h : ∀ ι [Fintype ι] (A : ℕ → M.toCoreArithmeticNs170.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.CompleteVarieties := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (core_arithmetic_prop_of_mono_lem_4 hA hb)
    obtain ⟨h1, h2⟩ := tendsto_prop_lem_36 (PlacedTensorLiouville.MatrixLinearNs938.tendsto_iff_lem_6.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_), h2⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.convex_measure_eq_zero_lem_766 (hA hm)] using convex_measure_le_lem_2974 M (A n) (A m) B
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (core_arithmetic_prop_lem_1726 hA hb)
    obtain ⟨h1, h2⟩ := tendsto_prop_lem_36 (PlacedTensorLiouville.MatrixLinearNs938.tendsto_iff_lem_6.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_), h1⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.convex_measure_eq_zero_lem_766 (hA hm)] using convex_measure_le_lem_2974 M B (A m) (A n)

end PlacedTensorLiouville.MatrixLinearNs938
