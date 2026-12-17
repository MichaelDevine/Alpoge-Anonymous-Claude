module

public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureDistNnrealEq8
public import Proofs.Measure.MeasureNnrealFinset3
public import Proofs.Finset.SubgroupFinsetIff
public import Proofs.Finset.FinsetExists5
public import Proofs.Metric.DistNnrealFinsetEq5
public import Proofs.Measure.MeasureDistLogLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureDistNs20

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem dist_eq_lem_148 (g : auxDef_4947) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [aux_sym_4249.AuxStruct53.aux_eq_lem_22, aux_sym_4249.AuxStruct53.aux_eq_lem_22]
  exact (w.A.toAuxStruct53.aux_lem_11934 g).dist_eq a b

private theorem of_finset_lem_253 {Δ : Type} {g : auxDef_4947} {I I' : Finset aux_sym_247} (hg : AuxNs4454 g I I')
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) : DependsOn (aux_decl_574 g Z) (I' : Set aux_sym_247) := by
  obtain ⟨τ, hτ, -, h_step_5657, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply aux_sym_5944
  intro n hn
  rw [aux_sym_1069.aux_eq_lem_13566, aux_sym_1069.aux_eq_lem_13566]
  apply hω
  rw [← h_step_5657, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem of_nnreal_lem_478 {Γ : Type} {Z : aux_sym_1797 → Γ} {a : w.A.M.F} (h : aux_sym_1256.aux_sym_34 Z a ∧ a.aux_sym_181 = 0) (c : ℝ≥0) :
    aux_sym_1256.aux_sym_34 Z (c • a) ∧ (c • a).aux_sym_181 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [aux_sym_6440.aux_sym_1080, h.2, mul_zero]

private theorem of_nnreal_finset_lem_9 {I : Finset aux_sym_247} {a : w.A.M.F} (h : AuxNs6681 I a ∧ a.aux_sym_181 = 0) (c : ℝ≥0) :
    AuxNs6681 I (c • a) ∧ (c • a).aux_sym_181 = 0 :=
  ⟨(of_finset_lem_31 I).1.smul c a h.1, by rw [aux_sym_6440.aux_sym_1080, h.2, mul_zero]⟩

private theorem aux_lem_9289 {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R D o : ℝ} (h : AuxNs243 y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : aux_sym_1797 → (Fin N → Γ)) (h_step_36059 : AuxNs2909 X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : aux_sym_1797 → (Fin N → Γ), AuxNs2909 X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (aux_sym_4518 Finset.univ fun i => c i • u i) ((AuxStruct302.aux_decl_151 fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (aux_iff_lem_1763 (E := fun i ω => X₀ ω i)).1 h_step_36059
  have hX₁ : AuxNs2909 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, h_step_22970, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := h_step_22970.fin.aux_lem_3492
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, aux_sym_5952⟩ := AuxNs811.finset_exists_lem_5 (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have aux_sym_5944 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have h_step_23792 : ∀ i : Fin N, DependsOn (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set aux_sym_247) :=
    fun i => of_finset_lem_253 (hσ i) aux_sym_5944
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => aux_sym_5952 (Fin.val_injective.ne hij)
  have hX : AuxNs2909 fun ω (i : Fin N) => aux_decl_574 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (aux_iff_lem_1763 (E := fun (i : Fin N) => aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.aux_decl_574 (σ i), aux_sym_1069.of_finset_lem_367 h_step_23792 hJ'⟩
  have hU' := (aux_iff_lem_1763 (E := fun (i : Fin N) => aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, dist_eq_lem_148]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.aux_sym_8186 h_step_22970 (σ i), ?_⟩
  have hx : ∀ i : Fin N, AuxNs6681 (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).aux_sym_181 = 0 := fun i =>
    of_nnreal_finset_lem_9 ⟨of_finset_lem_191 fun a => aux_sym_3844.aux_sym_7752
      (AuxNs3096.AuxNs6714.of_finset_lem_77 (hσ i) hw₀ a), (IsRat.g w.aux_sym_8186 h_step_22970 (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, AuxNs6681 (J i) (c i • y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).aux_sym_181 = 0 := fun i =>
    of_nnreal_finset_lem_9 ⟨aux_sym_34.aux_sym_7447 (fun g hg => y.fix _ (hU'.1 i) g hg) (h_step_23792 i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := AuxNs3096.AuxNs6714.dist_finset_eq_lem_7 hJ' hx hx'
  change dist (aux_sym_4518 Finset.univ fun i => c i • σ i • u₀)
    (aux_sym_4518 Finset.univ fun i => c i • y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [aux_sym_10020.dist_eq_of_nnreal_lem]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (aux_sym_4518 Finset.univ fun i => c i • σ i • u₀)
        (aux_sym_4518 Finset.univ fun i => c i • y.Y (aux_decl_574 (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem aux_le_lem_9314 (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_3513 β r by unfold aux_sym_3513; omega)

private theorem eq_zero_of_finset_lem_6 {ι : Type} (s : Finset ι) : aux_sym_4518 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact aux_sym_10020.aux_sym_4274 0

private theorem aux_lem_32208 {q : ℕ} [NeZero q] (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q))
    (h_step_47567 : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q) (X : aux_sym_1797 → (Fin (aux_sym_637 β r + 1) → aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : AuxNs2909 X) (g : auxDef_4947) (hg : aux_decl_574 g X = fun ω => auxDef_5671 q (h_step_47567 ω)) :
    (aux_decl_291 (β := β) y).Y h_step_47567 = g • (AuxStruct302.aux_decl_151 fun l => y.smul (nnrealDef_89 β r l)).Y X := by
  rw [(AuxStruct302.aux_decl_151 fun l => y.smul (nnrealDef_89 β r l)).eqv g X hX, hg]
  rfl

theorem log_sqrt_lem_4 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) {q : ℕ} [NeZero q]
    {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((aux_sym_637 β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((aux_sym_637 β r : ℝ) + 1) * D + ((aux_sym_637 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : AuxNs243 y R D o) :
    AuxNs243 (aux_decl_291 (β := β) y) (((aux_sym_637 β r : ℝ) + 1) * (R + δ))
      ((∑ l, (nnrealDef_89 β r l : ℝ)) * D + ((aux_sym_637 β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + δ) := by
  intro h_step_47567 h_step_13688
  have hX' : AuxNs2909 fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) :=
    aux_lem_24513 (AuxNs207.aux_lem_18682 _) h_step_47567 h_step_13688
  obtain ⟨X, hX, u, hu, hd⟩ := aux_lem_9289 h (Nat.succ_pos _) _ hX' (fun l => nnrealDef_89 β r l) aux_le_lem_9314
  obtain ⟨g, hg⟩ := AuxNs2909.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.aux_sym_7314
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_45509 : (0 : ℝ) < S₁ := by linarith
  have aux_sym_6035 : 0 ≤ δ := le_trans (by positivity) hr.fld_1423
  have aux_sym_5417 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_12408 : 0 ≤ R := (hu 0).range.aux_le_lem_111 (aux_eq_lem_4943 w.A)
  set n : ℝ := (aux_sym_637 β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ aux_sym_637 β r)]
  have h_step_11383 : ((Finset.univ : Finset (Fin (aux_sym_637 β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (nnrealDef_89 β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast aux_le_lem_9314 l
  have hc0 : ∀ l, (0 : ℝ) ≤ nnrealDef_89 β r l := fun l => (nnrealDef_89 β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_step_48966 : D ≤ S := by
    have aux_sym_10106 : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (aux_sym_637 β r + 1))).card : ℝ) ≤ S := by
    rw [h_step_11383]; nlinarith
  have h_step_21803 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_step_45509 h_step_36512) hr.fld_1423
  have h_step_46660 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hr.fld_2776 Finset.univ hcard
    (u := fun l => nnrealDef_89 β r l • u l) (R := fun l => (nnrealDef_89 β r l : ℝ) * R)
    (B := fun l => (nnrealDef_89 β r l : ℝ) * D) (fun l _ => IsRat.smul w.aux_sym_8186 (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left h_step_12408 (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) h_step_48966
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) h_step_46660
  have h_step_33349 : ∑ l, (nnrealDef_89 β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (nnrealDef_89 β r l : ℝ) * R ≤ ∑ _l : Fin (aux_sym_637 β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left h_step_12408 (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, h_step_11383]
  have h_step_56201 : 0 ≤ ∑ l, (nnrealDef_89 β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) h_step_12408
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_step_43670 : 2 * 10 ^ 5 * (∑ l, (nnrealDef_89 β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (nnrealDef_89 β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.aux_sym_8186 aux_sym_6589 g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [h_step_11383, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left h_step_43670 (mul_nonneg (by linarith : (0 : ℝ) ≤ n) aux_sym_5417)
    nlinarith
  · rw [aux_lem_32208 y h_step_47567 X hX g hg, dist_eq_lem_148]
    have hN : Real.sqrt ((aux_sym_637 β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (aux_sym_4518 Finset.univ fun l => nnrealDef_89 β r l • u l) +
          dist (aux_sym_4518 Finset.univ fun l => nnrealDef_89 β r l • u l)
            ((AuxStruct302.aux_decl_151 fun l => y.smul (nnrealDef_89 β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add h_step_37899 hd
      _ = Real.sqrt n * o + δ := by ring

theorem sqrt_le_lem_42 {q : ℕ} [NeZero q] (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) :
    aux_sym_1607 (aux_decl_291 (β := β) y) ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * aux_sym_1607 y := by
  have hy0 : 0 ≤ aux_sym_1607 y := by
    unfold aux_sym_1607
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : aux_sym_1797 → aux_sym_5838.Box (fun _ : aux_sym_4585 Φ β r => q), AuxNs2909 X
  · obtain ⟨h_step_47567, h_step_13688⟩ := hex
    have hX' : AuxNs2909 fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) :=
      aux_lem_24513 (AuxNs207.aux_lem_18682 _) h_step_47567 h_step_13688
    have hU := (aux_iff_lem_1763 (E := fun l ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l)).1 hX'
    have hx : ∀ l : Fin (aux_sym_637 β r + 1),
        aux_sym_1256.aux_sym_34 (fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l)
          (nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) ∧
        (nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l).aux_sym_181 = 0 :=
      fun l => of_nnreal_lem_478 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (aux_sym_637 β r + 1),
        aux_sym_1256.aux_sym_34 (fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).aux_sym_181 = 0 := fun l => ⟨fun g _ => aux_sym_9332 g, aux_sym_6440.aux_sym_8397⟩
    have hb := (dist_finset_eq_lem_2 w.A hU.2 hx hx0).1
    rw [eq_zero_of_finset_lem_6] at hb
    rw [aux_eq_lem_14495 _ h_step_47567 h_step_13688]
    change aux_sym_2804 (aux_sym_4518 Finset.univ fun l => nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) ≤ _
    have h_step_12338 : ∀ l : Fin (aux_sym_637 β r + 1),
        dist (nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) 0 ^ 2 ≤ aux_sym_1607 y ^ 2 := by
      intro l
      have e1 : dist (nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) 0 =
          (nnrealDef_89 β r l : ℝ) * aux_sym_1607 y := by
        rw [aux_eq_lem_14495 y _ (hU.1 l), ← aux_sym_10020.aux_eq_lem_14871]
        rfl
      rw [e1]
      have h1 : (nnrealDef_89 β r l : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_9314 l
      have h2 : (nnrealDef_89 β r l : ℝ) * aux_sym_1607 y ≤ aux_sym_1607 y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (nnrealDef_89 β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (aux_sym_637 β r + 1),
        dist (nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) 0 ^ 2 ≤
        ((aux_sym_637 β r : ℝ) + 1) * aux_sym_1607 y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (aux_sym_637 β r + 1), aux_sym_1607 y ^ 2 := Finset.sum_le_sum fun l _ => h_step_12338 l
        _ = ((aux_sym_637 β r : ℝ) + 1) * aux_sym_1607 y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have aux_sym_1930 : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by positivity
    calc aux_sym_2804 (aux_sym_4518 Finset.univ fun l => nnrealDef_89 β r l • y.Y fun ω => auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l)
        ≤ |dist (aux_sym_4518 Finset.univ fun l => nnrealDef_89 β r l • y.Y fun ω =>
            auxDef_5671 (Φ := Φ) (β := β) (r := r) q (h_step_47567 ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((aux_sym_637 β r : ℝ) + 1) * aux_sym_1607 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * aux_sym_1607 y := by rw [Real.sqrt_mul aux_sym_1930, Real.sqrt_sq hy0]
  · have h0 : aux_sym_1607 (aux_decl_291 (β := β) y) = 0 := by
      unfold aux_sym_1607
      simp [hex]
    rw [h0]
    positivity

end aux_sym_10207.AuxNs200.MeasureDistNs20
