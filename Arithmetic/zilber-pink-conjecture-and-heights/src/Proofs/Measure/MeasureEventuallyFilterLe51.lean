module

public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventuallyInjective4
import Proofs.Finset.LogFinsetCardLe20
import Proofs.Metric.DistNnrealEq8
import Proofs.Topology.EventuallyFilterDistDefs3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs57

theorem AuxNs6603.aux_le_lem_1948 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → aux_sym_4191 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : AuxNs6603 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ AuxNs6603 (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (aux_sym_4191 C₀ J)
  set good := Finset.univ.filter fun p : aux_sym_4191 C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have aux_sym_6589 : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := AuxStruct286.card_le_lem_11 good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) aux_sym_6589
  refine ((AuxNs6603.of_finset_lem_154 (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).aux_decl_400
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact aux_sym_4191.aux_lem_451 good
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_dist_le_lem_4 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F), AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) → dist G (aux_decl_921 B.Y G) ≤ 3 *
        s.aux_sym_5656 a := by
  filter_upwards [eventually_dist_le_lem hA h₀ 1, zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega), AuxNs2627.hat, eventually_lt_lem_8 h₀,
      aux_lem_28924 2 1,
    eventually_le_lem_51 1 c, eventually_le_lem_14 1, aux_lem_1510 4, eventually_le_lem_48 1 a, eventually_lt_lem_7] with s aux_sym_3679 aux_sym_1480 hat aux_sym_8061 hl aux_sym_5952 hJ₁ ht aux_sym_1530
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))).2.1
  have aux_sym_4598 := aux_sym_1480 _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.aux_sym_5656 a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.aux_sym_5656, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine dist_le_lem_79 B.Y G fun g hg => ?_
  have keep : aux_decl_574 g (aux_sym_1850 B.Y) = aux_sym_1850 B.Y := by rw [show aux_decl_574 g (aux_sym_1850 B.Y) = aux_sym_1850 (aux_decl_574 g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.aux_sym_10068 j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.aux_decl_400 hG.lift).aux_decl_400 (aux_sym_3679 _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).aux_sym_3478
    (by linarith) aux_sym_8061
  obtain ⟨E, hE⟩ := hat aux_sym_4598 p
  linarith [dist_triangle_right (A.auxDef_6224 p.1 (g • G)) (A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem aux_sym_1459 {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.aux_sym_181 = 0) (hG : G.aux_sym_181 = 0) (h_step_44705 : dist y (aux_decl_921 B.X y) ≤ κ)
    (h_step_52789 : dist G (aux_decl_921 B.Y G) ≤ ε) (off : ∃ I, AuxNs6681 I G ∧ aux_sym_225 q B.aux_sym_7812 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : aux_sym_6129 z₀ (aux_decl_921 B.Y G) ≤ aux_sym_6129 u (aux_decl_921 B.Y G)) (hu : |u.aux_sym_181| ≤ κ) (hκ : κ ≤ 1) (hm : aux_sym_2804 y + ϱ *
        aux_sym_2804 G + 1 ≤ m) :
    aux_sym_2804 (aux_decl_921 B.X u) ^ 2 ≤ aux_sym_2804 y ^ 2 - (aux_sym_2804 z₀ ^ 2 - aux_sym_2804 u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := aux_sym_3104.1 (B.aux_sym_4795 hq hq')
  obtain ⟨I, hI, h_step_43164⟩ := off
  have aux_sym_6518 : 0 ≤ κ := (abs_nonneg _).trans hu
  have h_step_8403 : (0 : ℝ) ≤ ϱ := ϱ.2
  have aux_sym_8599 := aux_lem_5172 (X := A.M.F) B.X
  have aux_sym_2906 := aux_lem_5172 (X := A.M.F) B.Y
  have c₀ := aux_lem_2902 (X := A.M.F)
  set g := aux_decl_921 B.Y G
  have aux_sym_2423 : aux_sym_34 B.Y g := (dist_le_lem_121 aux_sym_2906.1 aux_sym_2906.2 G).1
  have aux_sym_6909 : aux_sym_6129 G g = aux_sym_2804 g ^ 2 := (dist_le_lem_121 aux_sym_2906.1 aux_sym_2906.2 G).2.1
  have hN : AuxNs3846 (aux_decl_921 B.X y) := aux_lem_25551 A.prod (aux_eq_zero_lem_1052 B.X hy)
  have i₀ : aux_sym_6129 (aux_decl_921 B.X y) g = 0 := by
    simpa using (dist_eq_lem_155 ind hN (x' := 0) (y := 0) (fun p _ => (aux_eq_zero_lem_1076 p).le)
        (by simpa using hN)
      (aux_lem_12094 B.X y) aux_sym_8599.1.zero aux_sym_2906.1.zero aux_sym_2423).2.1
  have i₁ : aux_sym_6129 (aux_decl_921 B.X y) G = 0 :=
    eq_zero_of_finset_lem_24 (Finset.disjoint_singleton_left.2 h_step_43164) hN (of_finset_lem_159 (finset_lem_55 q B.aux_sym_7812) y) hI
  have split : aux_sym_2804 (aux_decl_921 B.X u) ^ 2 + aux_sym_2804 (aux_decl_921 B.Y u) ^ 2 ≤ aux_sym_2804 u ^ 2 + aux_sym_2804 (aux_sym_10645 u) ^ 2 :=
    aux_sym_105 c₀.1 c₀.2 aux_sym_8599.1 aux_sym_8599.2 aux_sym_2906.1 aux_sym_2906.2 (fun v aux_sym_6589 => by
      change aux_decl_921 B.X v ∈ _
      rw [aux_eq_lem_13788 ind aux_sym_6589]
      exact (dist_le_lem_121 c₀.1 c₀.2 v).1) u
  have p₀ : aux_sym_2804 (aux_sym_10645 u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (aux_sym_6881 _) ((aux_le_lem_2125 u).trans hu) 2
  have h_step_38550 := aux_sym_6881 g
  have d₁ := dist_le_lem_5 g (y ⊞₂ ϱ • G) z₀
  have d₂ := dist_le_lem_5 g (aux_decl_921 B.X y) y
  have d₃ := aux_lem_27896 g y (ϱ • G)
  rw [eq_of_nnreal_lem_359, aux_sym_876 g G, aux_sym_6909] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * aux_sym_2804 g ^ 2 - 2 * κ * aux_sym_2804 g ≤ aux_sym_6129 u g := by
    linarith [aux_sym_876 g z₀, aux_sym_876 g (aux_decl_921 B.X y), mul_le_mul_of_nonneg_left hz h_step_38550,
      mul_le_mul_of_nonneg_left h_step_44705 h_step_38550]
  have sq : (ϱ : ℝ) ^ 2 * aux_sym_2804 g ^ 2 - 2 * (2 * κ) * ϱ * aux_sym_2804 g ≤ aux_sym_2804 (aux_decl_921 B.Y u) ^ 2 :=
    aux_le_lem_6951 aux_sym_2906.1 aux_sym_2906.2 aux_sym_2423 h_step_8403 (by linarith) low
  have aux_sym_9522 : (ϱ : ℝ) ^ 2 * aux_sym_2804 g ^ 2 = ϱ ^ 2 * aux_sym_2804 G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show aux_sym_2804 g ^ 2 = aux_sym_2804 G ^ 2 - dist G g ^ 2 from dist_eq_lem_78 aux_sym_2906.1 aux_sym_2906.2 G]
    ring
  have aux_sym_9502 := aux_eq_lem_15214 y (ϱ • G)
  rw [aux_eq_lem_14871, eq_of_nnreal_lem_359] at aux_sym_9502
  have h_step_6504 : aux_sym_6129 y G ≤ κ * aux_sym_2804 G := by
    linarith [dist_le_lem_5 G y (aux_decl_921 B.X y), aux_sym_876 G y, aux_sym_876 G (aux_decl_921 B.X y),
      mul_le_mul_of_nonneg_left h_step_44705 (aux_sym_6881 G)]
  have aux_sym_9586 : aux_sym_2804 (y ⊞₂ ϱ • G) ≤ aux_sym_2804 y + ϱ * aux_sym_2804 G := (aux_le_lem_3726 y _).trans_eq (by rw [aux_eq_lem_14871])
  have aux_sym_2007 := pow_le_pow_left₀ (aux_sym_6881 _)
    (show aux_sym_2804 z₀ ≤ aux_sym_2804 (y ⊞₂ ϱ • G) + κ by linarith [dist_le_lem_234 z₀ (y ⊞₂ ϱ • G)]) 2
  have aux_sym_4341 : (ϱ : ℝ) * aux_sym_2804 g ≤ ϱ * aux_sym_2804 G := mul_le_mul_of_nonneg_left (aux_le_lem_3648 aux_sym_2906.1 aux_sym_2906.2 G) h_step_8403
  have m₁ : 1 ≤ m := by linarith [aux_sym_6881 y, mul_nonneg h_step_8403 (aux_sym_6881 G)]
  have t₁ : ϱ * aux_sym_2804 G ≤ m := by linarith [aux_sym_6881 y]
  nlinarith [mul_le_mul_of_nonneg_left (aux_sym_4341.trans t₁) aux_sym_6518, mul_le_mul_of_nonneg_left t₁ aux_sym_6518,
    mul_le_mul_of_nonneg_left (aux_sym_9586.trans (show aux_sym_2804 y + ϱ * aux_sym_2804 G ≤ m by linarith)) aux_sym_6518,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) aux_sym_6518,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h_step_52789 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left h_step_6504 (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg aux_sym_6518
        (zero_le_one.trans m₁)]
omit hA in
private theorem eventually_ne_zero_lem_3 : ∀ᶠ s : Sc in aux_decl_282, ∀ (r : ℕ) (z : Fin (s.aux_sym_3125 C₀ + 1) → A.M.F)
    (err : aux_sym_4191 C₀ s.J → (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ), (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 →
    (∀ i, auxDef_4865 (z i) (s.aux_sym_5344 16) (r * s.aux_sym_5344 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (auxDef_10778 ℚ ∘ σ) ∧
      aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0) ^ 2 -
        (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) ≤ 1 ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p => err p σ ≤ 1 ∧ Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) ∧
        ∀ v, auxDef_10778 (aux_sym_7243 p.1) (σ v) ≠ 0 := by
  filter_upwards [eventually_le_lem_17 h₀, eventually_le_lem_19 100, eventually_lt_lem_7] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, aux_sym_7269, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have aux_sym_5344 : (s.aux_sym_5344 16 : ℝ) = x ^ 16 := by rw [hx]; exact aux_eq_lem_5459 l₀.le 16
  have h_step_39811 : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [aux_sym_5344, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h_step_39811
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have h_step_50023 := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have aux_sym_4166 : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.aux_sym_5344 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [aux_sym_5344]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := card_lem_109 (ν := auxDef_10778 ℚ) (ι := Fin (s.aux_sym_3125 C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [auxDef_10778] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.aux_sym_3125 C₀ + 1 := by positivity
  have h_step_41793 : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, aux_sym_5344]; positivity
  have lo := aux_le_lem_4529 A.mass h_step_41793 hν (by rw [mul_one_div, div_le_one N₀]; exact aux_sym_7269) hz
  have aux_sym_2926 := AuxNs6519.aux_le_lem_5409 hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0) ^ 2 -
        (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) +
        nnrealDef_38 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ + AuxNs6519.aux_sym_8494 (auxDef_10778 ℚ) σ := ⟨_, fun _ => rfl⟩
  have h_step_47588 : ∀ σ : Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1), 0 ≤ AuxNs6519.aux_sym_8494 (auxDef_10778 ℚ) σ := fun σ => by
    unfold AuxNs6519.aux_sym_8494; split_ifs <;> norm_num
  have h_step_14409 := fun σ => aux_le_lem_6818 A.mass (ν := auxDef_10778 ℚ) (ϑ := s.aux_sym_5344 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.aux_sym_5344 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) ≤
        ((r : ℝ) * s.aux_sym_5344 16) * ((r : ℝ) * s.aux_sym_5344 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans
        (mul_le_mul ((hz i).2.aux_sym_9458 A.mass).1 (AuxNs6519.aux_le_lem_7830 A.mass σ _) (aux_sym_6881 _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0)), h_step_14409 σ, h_step_47588 σ]
  have h_step_2222 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.aux_sym_3125 C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : AuxNs6603 0 fun p => (𝔼 σ, (err p σ + 2 * auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ)) ≤ 6 * x ^ 12 :=
    AuxNs6603.aux_lem_362 le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((aux_le_lem_7662 (ν := auxDef_10778 (aux_sym_7243 p.1))
      (aux_lem_14443 (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, h_step_36334, hσ⟩ := AuxNs6603.aux_le_lem_1948 f₀ (fun σ p => err p σ + 2 * auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (aux_le_lem_3269 σ))) h_step_2222 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at h_step_36334
  have good : Function.Injective (auxDef_10778 ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [AuxNs6519.aux_eq_zero_lem_1766 A.mass h, AuxNs6519.aux_eq_zero_lem_589 A.mass h, AuxNs6519.aux_sym_8494, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, h_step_14409 σ, h_step_47588 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.aux_sym_1530 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, aux_sym_5344,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := aux_le_lem_3269 (ν := auxDef_10778 (aux_sym_7243 p.1)) σ
  exact ⟨by linarith [e₀ p σ], aux_ne_zero_lem_938 (ν := auxDef_10778 (aux_sym_7243 p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem eventually_le_lem_56 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) → AuxNs343 d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → aux_sym_2804 y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ AuxNs343 d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.aux_sym_5656
        a') ∧
      aux_sym_2804 y' ^ 2 ≤ aux_sym_2804 y ^ 2 - Ψ + s.aux_sym_5656 a' * s.lam ^ 2 ∧ AuxNs3684 B y G (s.aux_sym_5656 a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := aux_lem_30409 hA h₀ c
  obtain ⟨C₂, proj⟩ := eventually_dist_le_lem_13 (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, eventually_ne_zero_lem_3 h₀, zmod_eventually_le_lem_5 n h₀ a', eventually_dist_le_lem_20 hA h₀, eventually_dist_le_lem_4 hA h₀
      (a' + 1) c
    (by omega), eventually_le_lem_17 h₀, aux_lem_1510 40, aux_lem_28924 200 1, eventually_le_lem_51 1 (C₁ + C₂ + 42), eventually_le_lem_14 4, eventually_le_lem_48 6 a',
    eventually_le_lem_59 (a' + 1), eventually_le_lem_54 40 0 a', eventually_lt_lem_7] with s label proj nodes loc aux_sym_1287 aux_sym_3679 sizes ht
        hl aux_sym_5952 h_step_5992 hti one hE
    ⟨e₀, anti, i₀, h_step_55735⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have aux_sym_4982 : ∀ k, s.aux_sym_1530 k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have aux_sym_4166 := mul_le_mul_of_nonneg_left x₈ x₀.le
  have h_step_10670 : 40 * s.aux_sym_5656 (a' + 1) ≤ s.aux_sym_5656 a' := by simpa using hE
  have h_step_46630 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [aux_sym_4982, pow_one, mul_assoc, xl] at h_step_46630
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have h_step_6913 : (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := aux_le_lem_5672 l₀.le (by linarith)
  have t₁ : s.aux_sym_1530 1 ≤ 1 / 8000 := by rw [aux_sym_4982, pow_one]; exact x₈
  have h_step_15262 : s.aux_sym_1530 16 ≤ s.aux_sym_1530 1 := h_step_55735 (by norm_num)
  have h_step_13695 : s.aux_sym_1530 21 ≤ s.aux_sym_1530 1 := h_step_55735 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have h_step_767 : (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), aux_sym_9569 (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, aux_sym_1573⟩ := (hy.shadow.aux_decl_400 hG.lift).aux_decl_400 hz.red
  have pick : ∀ p : aux_sym_4191 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      aux_sym_740 u (R + 2 * s.lam * s.t) ∧ AuxStruct242 (𝒮 p).T j (ε * s.lam + s.aux_sym_5656 a' * s.lam) (auxDef_13770 B.X (aux_decl_921
          B.X u)) ∧
        ∀ σ, Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) →
          dist (nnrealDef_183 (A.res p.1).mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • A.auxDef_6224 p.1 z₀)
              σ 0)
            ((𝒮 p).aux_decl_62 u) ≤ √(e σ) + (ε * s.lam + aux_sym_11024 s.aux_sym_36 s.lam * s.aux_sym_5656 (a' + 1) + 3 * s.aux_sym_1530 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, aux_sym_5923, d⟩, lift⟩, red⟩ := aux_sym_1573 p hp
    have n₁ := dist_le_lem_234 ((𝒮 p).aux_decl_62 (yo B.X)) (A.auxDef_6224 p.1 y)
    rw [((𝒮 p).aux_eq_lem_14053 _).2, (aux_eq_lem_3563 p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + aux_sym_11024 s.aux_sym_36 s.lam * s.aux_sym_5656 (a' + 1) + 3 * s.aux_sym_1530 16) r _ sh aux_sym_5923
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low h_step_767 ((aux_lem_19495 p.1).2 hz.aux_sym_5647) fun E hE => by
        rw [AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250]
        have box := dist_lem_19 (A.auxDef_6224 p.1 y) (aux_sym_11024 s.aux_sym_36 s.lam • A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 (yo B.X))
          (aux_sym_11024 s.aux_sym_36 s.lam • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
        rw [aux_sym_10020.dist_eq_of_nnreal_lem] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err h_step_2939 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err h_step_767 (fun i => (aux_lem_28232
      _).2 hz.aux_sym_5647)
    h_step_2939 e₁'
  have hC₁ := aux_sym_9569 (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := aux_sym_9569 (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, h_step_35971, fib⟩ := aux_sym_1287 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.aux_sym_5647 h_step_767
      (by nlinarith [hz.ht]) inj
  have h_step_41793 : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, aux_eq_lem_5459 l₀.le]; exact i₀ 16
  have h_step_47938 := aux_eq_lem_10091 A.mass (z := fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1) • z₀) h_step_41793 inj z₀
      hz.aux_sym_5647
    (fun i a => by
      have e := congrArg aux_sym_6440.aux_sym_181 (aux_eq_lem_13666 (B.g (i + 1)) z₀ a)
      rwa [AuxStruct53.aux_eq_lem_22 (y := aux_sym_6440.aux_sym_294 (z₀.step a)), AuxStruct53.aux_eq_lem_14757, aux_sym_6440.aux_eq_lem_8348,
          aux_sym_6440.aux_eq_lem_8348] at e) 0
  have hpos := aux_le_lem_5822 A.mass (z := fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1) • z₀) h_step_41793 inj z₀ (aux_decl_921
      B.Y G)
    hz.aux_sym_5647 (fun i a => by conv_lhs => rw [aux_eq_lem_13666, ← aux_lem_12094 B.Y G _ (B.aux_sym_2423 (i + 1)), aux_sym_5245]) 0
  have aux_sym_6589 := IsRat.aux_sym_2728 hA fin (aux_lem_17093 A.mass σ 0)
  have h_step_21521 := of_nnreal_lem_319 (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at h_step_21521
  set ξ := nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i : Fin (s.aux_sym_3125 C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).aux_sym_181| ≤ 2 * s.aux_sym_1530 16 := by rw [h_step_47938]; exact hz.mean
  have nu : aux_sym_2804 (ξ 0) ≤ s.lam ^ 4 := (AuxNs6519.aux_le_lem_7830 A.mass σ 0).trans h_step_767
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.aux_sym_3125 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (auxDef_10778 ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, h_step_9326, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _))).1.1 aux_sym_6589 (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [aux_sym_9569 (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (AuxNs355.dist_le_lem_261 ((aux_lem_5172 B.X).1.aux_sym_571 (aux_lem_5172 B.X).2) w (aux_lem_12094 B.X _)).trans
      (h_step_9326.trans (h_step_55735 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, aux_sym_9569 (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((AuxNs6603.aux_decl_400 ⟨b, hb, sh⟩ hwP).aux_decl_400 (good.aux_decl_400 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨aux_sym_5923, aux_sym_10918, aux_sym_3679⟩, hw'⟩, ⟨h_step_27427, h_step_25359, nz⟩, h_step_37198⟩ := hp
    have aux_sym_8154 : auxDef_13770 B.X (aux_decl_921 B.X (u p)) B.X = aux_decl_921 B.X (u p) := by
      unfold auxDef_13770
      split_ifs with h
      exacts [aux_lem_12094 B.X (u p) _ h.choose_spec, rfl]
    refine ⟨auxDef_13770 B.X (aux_decl_921 B.X (u p)), by rw [add_mul]; exact aux_sym_10918,
      by rw [aux_sym_8154]; exact (aux_sym_740.aux_decl_921 B.X aux_sym_5923).mono (by nlinarith), ?_⟩
    rw [aux_sym_8154]
    have d₂ := h_step_37198 h_step_25359 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((aux_lem_20003 p.1 (ξ 0).aux_sym_2728 (ξ 0)).trans
      ((dist_eq_lem_154 _).trans_le m₀)) d₂ (aux_sym_3679 σ h_step_25359))
    linarith [Real.sqrt_le_one.mpr h_step_27427, mul_le_mul_of_nonneg_right h_step_6913 (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left h_step_10670 l₀.le]
  ·
    have h_step_2443 := (hG.rat.range.aux_sym_9458 A.mass).1
    have aux_sym_3103 := aux_sym_1459 B (s.aux_le_lem_3922 _ _ _) (s.aux_le_lem_3922 _ _ _) hy.rat.mean hG.rat.mean hy.aux_sym_2478
      (aux_sym_3679 𝒮 j hj B G hG) hG.off (hz.aux_sym_3679.trans (by rw [aux_sym_4982, aux_sym_4982]; linarith [sq_nonneg x])) hpos
      (by rw [h_step_47938, aux_sym_4982]; exact hz.mean.trans (by rw [aux_sym_4982]; linarith [sq_nonneg x]))
          (by rw [aux_sym_4982]; linarith) le_rfl
    have h_step_26988 : aux_sym_2804 w ≤ aux_sym_2804 (aux_decl_921 B.X (ξ 0)) + 3 * s.aux_sym_1530 16 := by
      linarith [dist_le_lem_234 w (aux_decl_921 B.X (ξ 0)), dist_triangle w (aux_decl_921 B.X (ξ 0).aux_sym_2728) (aux_decl_921 B.X (ξ
          0)),
        (dist_le_lem_256 B.X (ξ 0).aux_sym_2728 (ξ 0)).trans_eq (dist_eq_lem_154 (ξ 0))]
    have aux_sym_10766 : aux_sym_2804 (aux_decl_921 B.X (ξ 0)) ≤ s.lam ^ 4 := (aux_le_lem_3648 (aux_lem_5172 B.X).1 (aux_lem_5172 B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) h_step_6913 2)
      (show (3 * s.aux_sym_5656 (a' + 1)) ^ 2 ≤ s.aux_sym_5656 (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.aux_sym_5656 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : aux_sym_2804 y + aux_sym_11024 s.aux_sym_36 s.lam * aux_sym_2804 G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul h_step_6913 h_step_2443 (aux_sym_6881 G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.aux_sym_1530 2 * (aux_sym_2804 y + aux_sym_11024 s.aux_sym_36 s.lam * aux_sym_2804 G + 1) ≤ 1 := by
      rw [aux_sym_4982]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.aux_sym_1530 16 * aux_sym_2804 (aux_decl_921 B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left aux_sym_10766 (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← aux_sym_4982]
          at this
      linarith [x₁ 12 (by norm_num)]
    have h_step_14528 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have h_step_47752 : s.aux_sym_1530 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [aux_sym_4982]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (aux_sym_6881 _) h_step_26988 2, mul_le_mul_of_nonneg_right h_step_10670 (sq_nonneg
        s.lam),
      show Ψ ≤ aux_sym_2804 z₀ ^ 2 - aux_sym_2804 (ξ 0) ^ 2 + 2 by rw [hΨ, h_step_21521]; linarith [Q₁]]
  · refine (hz.red.aux_decl_400 (good.aux_decl_400 fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, h_step_25359, -⟩, h_step_37198⟩ := hp
    obtain ⟨aux_sym_4293, -, -, prim⟩ := sizes r h_step_767
    have := dist_le_lem_96 p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, aux_sym_9569 (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) (h_step_37198 h_step_25359)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.auxDef_6224 p.1 z₀)]
    linarith
end aux_sym_4249.aux_sym_1256
