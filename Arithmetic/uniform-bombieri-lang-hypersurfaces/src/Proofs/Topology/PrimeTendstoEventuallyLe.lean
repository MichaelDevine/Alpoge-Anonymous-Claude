module

public import Proofs.Topology.PrimeFilterExp
import Proofs.Polynomial.PolyFilterLog3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : AuxStruct18 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (h_step_41509 : 0 < G)
include h_step_41509

set_option linter.unusedSectionVars false

private theorem aux_le_lem_7828 {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ expLogSumDef F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (aux_lem_22049 h_step_41509 (Function.ne_iff.2 ⟨x, hx⟩) hr).aux_le_lem_1448 h_step_41509 hx

private theorem aux_le_lem_9911 {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ expLogSumDef F ℓ G (aux_sym_9569 n S) y / n := by
  have hp : (aux_sym_9569 n S fun v _ => x v) = S x ^ n := by simp [aux_sym_9569]
  have := aux_le_lem_7828 (F := F) (ℓ := ℓ) (y := y) h_step_41509 (hp ▸ pow_ne_zero n hx : (aux_sym_9569 n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem aux_lem_28884 (h0 : S ≠ 0) : Subadditive fun n => expLogSumDef F ℓ G (aux_sym_9569 n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := aux_lem_22049 (F := F) (ℓ := ℓ) (y := y) h_step_41509 (aux_sym_9249 h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := aux_lem_22049 (F := F) (ℓ := ℓ) (y := y) h_step_41509 (aux_sym_9249 h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.aux_sym_6806 h_step_41509 hn).aux_lem_31009 h_step_41509 (aux_lem_19528 S m n).1).aux_le_lem_6158 h_step_41509 (aux_sym_9249 h0 _)]

private theorem tendsto_nhds_lem_87 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => expLogSumDef F ℓ G (aux_sym_9569 n S) y / n) atTop (𝓝 (aux_decl_224 F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => expLogSumDef F ℓ G (aux_sym_9569 n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (aux_le_lem_9911 h_step_41509 hx hn)
  convert (aux_lem_28884 h_step_41509 h0).tendsto_lim hb
  rw [aux_decl_224, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem eventually_filter_lem_41 (h0 : S ≠ 0) (h : aux_decl_224 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a) := by
  filter_upwards [(tendsto_nhds_lem_87 h_step_41509 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn aux_sym_1930
  exact aux_lem_22049 h_step_41509 (aux_sym_9249 h0 n) ((div_lt_iff₀' (by exact_mod_cast aux_sym_1930)).1 hn)

theorem aux_lt_lem_1156 (h0 : S ≠ 0) (h : aux_decl_224 F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_filter_lem_41 h_step_41509 h0 h)).exists

theorem AuxNs6338.aux_le_lem_4604 {n : ℕ} (h : AuxNs6338 F ℓ G y (aux_sym_9569 n S) r) (h0 : S ≠ 0) : n * aux_decl_224 F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [aux_sym_9569] using h.aux_le_lem_1448 h_step_41509 (x := fun _ => Fin.elim0) (by simp [aux_sym_9569])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact aux_le_lem_9911 h_step_41509 hx hk
  · exact div_le_div_of_nonneg_right (h.aux_le_lem_6158 h_step_41509 (aux_sym_9249 h0 n)) n.cast_nonneg

theorem AuxNs6338.aux_lem_26977 {n : ℕ} (h : AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    aux_decl_224 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.aux_le_lem_4604 h_step_41509 h0) (by exact_mod_cast hn)

private theorem aux_lem_455 (h : ∀ᶠ n : ℕ in atTop, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, AuxNs6338 F ℓ G y (aux_sym_9569 n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => AuxNs6338.aux_exists_lem_223 (F := F) (ℓ := ℓ) (G := G) (y := y) (aux_sym_9569 n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono h_step_41509 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono h_step_41509 (by linarith [le_max_right K 0])

private theorem sum_lem_95 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), AuxNs6338 F ℓ G y (aux_sym_9569 n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    AuxNs6338 F ℓ G y (aux_decl_529 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := AuxNs6338.aux_decl_529 h_step_41509 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.aux_lem_31009 h_step_41509 (AuxNs2818.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [aux_decl_529, aux_decl_529, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [aux_sym_9569, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem log_card_le_lem_109 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → aux_decl_224 F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : aux_decl_224 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have aux_sym_398 (i : ι) : ∀ᶠ n : ℕ in atTop, AuxNs6338 F ℓ G y (aux_sym_9569 n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show aux_sym_9569 n (T i) = 0 from funext fun _ => by simp [aux_sym_9569, hi, hn.ne']]
      exact AuxNs6338.aux_sym_256 _
    · exact eventually_filter_lem_41 h_step_41509 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => aux_lem_455 h_step_41509 (aux_sym_398 i)
  refine AuxNs2246.aux_le_lem_605 (c := ∑ i, K i) fun n => AuxNs6338.aux_le_lem_4604 h_step_41509 ?_ h0
  rw [show aux_sym_9569 n (∑ i, T i) = ∑ u : Fin n → ι, aux_decl_529 fun k => T (u k) from
    funext fun z => by simp only [aux_sym_9569, aux_decl_529, Finset.sum_apply, Fintype.prod_sum]]
  refine AuxNs6338.aux_sym_39 (fun u => sum_lem_95 h_step_41509 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end aux_sym_4249.AuxNs65
