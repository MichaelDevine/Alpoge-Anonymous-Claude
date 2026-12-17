module

public import Proofs.Topology.PrimeFilterExp2
import Proofs.Polynomial.PolyFilterLog6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (h_step_41509 : 0 < G)
include h_step_41509

set_option linter.unusedSectionVars false

private theorem aux_decl_379 (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = expLogSumDef F ℓ G (aux_sym_9569 n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (aux_lem_22049 h_step_41509 (aux_sym_9249 h0 n) hr).aux_le_lem_1448 h_step_41509 (x := fun v _ => x v)
    (by simpa [aux_sym_9569] using pow_ne_zero n hx)
  simp [aux_sym_9569, padicValRat.pow] at this
  linarith

private theorem aux_lem_28884 (h0 : S ≠ 0) : Subadditive fun n => expLogSumDef F ℓ G (aux_sym_9569 n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => aux_lem_22049 h_step_41509 (F := F) (ℓ := ℓ) (y := y) (aux_sym_9249 h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).aux_sym_6806 h_step_41509 (h n)).aux_lem_31009 h_step_41509 (aux_lem_19528 S m n).1).aux_le_lem_6158 h_step_41509 (aux_sym_9249 h0 _)
  dsimp only
  linarith

private theorem tendsto_nhds_lem_87 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => expLogSumDef F ℓ G (aux_sym_9569 n S) y / n) atTop (𝓝 (aux_decl_224 F ℓ G S y)) := by
  have hs := aux_lem_28884 h_step_41509 (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := aux_decl_379 h_step_41509 (F := F) (ℓ := ℓ) (y := y) h0
  rw [show aux_decl_224 F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold aux_decl_224; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem eventually_filter_lem_41 (h0 : S ≠ 0) (h : aux_decl_224 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a) := by
  filter_upwards [(tendsto_nhds_lem_87 h_step_41509 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn aux_sym_1930
  rw [div_lt_iff₀ (by exact_mod_cast aux_sym_1930), mul_comm] at hn
  exact aux_lem_22049 h_step_41509 (aux_sym_9249 h0 n) hn

theorem aux_lt_lem_1156 (h0 : S ≠ 0) (h : aux_decl_224 F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_filter_lem_41 h_step_41509 h0 h)).exists

theorem AuxNs6338.aux_le_lem_4604 {n : ℕ} (h : AuxNs6338 F ℓ G y (aux_sym_9569 n S) r) (h0 : S ≠ 0) :
    n * aux_decl_224 F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [aux_sym_9569] using h.aux_le_lem_1448 h_step_41509 (x := fun _ i => i.elim0) (by simp [aux_sym_9569])
  · have h1 : aux_decl_224 F ℓ G S y ≤ expLogSumDef F ℓ G (aux_sym_9569 n S) y / n := csInf_le (aux_decl_379 h_step_41509 h0) ⟨n, hn, rfl⟩
    have h2 := h.aux_le_lem_6158 h_step_41509 (aux_sym_9249 h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem AuxNs6338.aux_lem_26977 {n : ℕ} (h : AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    aux_decl_224 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.aux_le_lem_4604 h_step_41509 h0) (by exact_mod_cast hn)

private theorem aux_lem_455 (h : ∀ᶠ n : ℕ in atTop, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => AuxNs6338.aux_exists_lem_223 (F := F) (ℓ := ℓ) (G := G) (y := y) (aux_sym_9569 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono h_step_41509 (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono h_step_41509 (by linarith [le_max_right K 0])

private theorem sum_lem_95 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), AuxNs6338 F ℓ G y (aux_sym_9569 n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : AuxNs6338 F ℓ G y (aux_decl_529 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := AuxNs6338.aux_decl_529 h_step_41509 fun i => h i (Fintype.card {k // u k = i})
  refine (hK.aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono h_step_41509 ?_
  · simp only [aux_decl_529, aux_sym_9569]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem log_card_le_lem_109 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → aux_decl_224 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    aux_decl_224 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, AuxNs6338 F ℓ G y (aux_sym_9569 n (T i)) (n * (s + ε) + K) := fun i => by
    refine aux_lem_455 h_step_41509 ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show aux_sym_9569 n (T i) = 0 from funext fun z => by simp [aux_sym_9569, hi, hn.ne']]
      exact AuxNs6338.aux_sym_256 _
    · exact eventually_filter_lem_41 h_step_41509 hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, AuxNs6338 F ℓ G y (aux_sym_9569 n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show aux_sym_9569 n (∑ i, T i) = ∑ u : Fin n → ι, aux_decl_529 fun k => T (u k) from
      funext fun z => by simp [aux_sym_9569, aux_decl_529, Fintype.prod_sum]]
    refine AuxNs6338.aux_sym_39 (fun u => sum_lem_95 h_step_41509 hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ h_step_41509.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact AuxNs2246.aux_le_lem_605 (c := ∑ i, K i) fun n => by linarith [(hw n).aux_le_lem_4604 h_step_41509 h0]

end aux_sym_4249.AuxNs65
