module
public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventuallyInjective4
import Proofs.Finset.LogFinsetCardLe20
import Proofs.Metric.DistNnrealEq8
import Proofs.Topology.EventuallyFilterDistDefs3
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Topology.EventuallyFilterDistDefs
public import Proofs.Measure.MeasureZmodEventually2
public import Proofs.Measure.MeasureZmodEventuallyInjective2
public import Proofs.Measure.MeasureEventuallyFilterLe51

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs57
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_4 (a c : ℕ) (ha : 1 ≤ a)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : a + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) (h_step_16647 : c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) → dist G (aux_decl_921 B.Y G) ≤ 3 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem hA h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (le_trans (by norm_num) h₀),
    aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 a (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 2 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hd aux_sym_1480 hat hP aux_sym_1530 aux_sym_5656 ht hl aux_sym_5952 hJ₁ 𝒮 j hj B G hG
  clear h_step_10728 h_step_16647
  have size : s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have aux_sym_4795 : AuxNs2909 B.Y := (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 ..) (s.aux_le_lem_3922 ..))).2.1
  have h_step_53813 := aux_sym_1480 _ B.Y size aux_sym_4795
  refine dist_le_lem_79 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.aux_sym_10068 j hj.le).eqv) h_step_53813.1 g
  rw [show aux_decl_574 g (aux_sym_1850 B.Y) = aux_sym_1850 (aux_decl_574 g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have aux_sym_2168 : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a ≤ 1 / 4 := (aux_sym_5656.2.1 ha).trans (by rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.aux_decl_400 hG.lift).aux_decl_400 read).aux_sym_3478 (by linarith) hP
  obtain ⟨E, hE⟩ := hat h_step_53813 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.auxDef_6224 p.1 (g • G)) (A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_ne_zero_lem_3
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (r : ℕ) (z : Fin (s.aux_sym_3125 C₀ + 1) → A.M.F)
    (err : aux_sym_4191 C₀ s.J → (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ), (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 →
    (∀ i, auxDef_4865 (z i) (s.aux_sym_5344 16) (r * s.aux_sym_5344 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (auxDef_10778 ℚ ∘ σ) ∧
      aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0) ^ 2 -
        (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) ≤ 1 ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p => err p σ ≤ 1 ∧ Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) ∧
        ∀ v, auxDef_10778 (aux_sym_7243 p.1) (σ v) ≠ 0 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_7 h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 11 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 h₀,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, aux_eq_lem_5459 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (auxDef_10778 ℚ : Fin (s.aux_sym_3125 C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have aux_sym_5647 : 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 ≤ 5 * s.aux_sym_1530 12 :=
    calc 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 = 5 * (s.aux_sym_5344 16 * (r * s.aux_sym_5344 16)) := by ring
      _ ≤ 5 * (s.aux_sym_5344 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.aux_sym_1530 12 := by rw [aux_eq_lem_5459 l₀.le, aux_eq_lem_10631 l₀ 12 4]
  have aux_sym_8974 := (aux_le_lem_4529 A.mass pos (card_lem_109 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans aux_sym_5647
  have low : ∀ σ, -s.lam ^ 8 ≤ aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0) ^ 2 -
      (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) +
      nnrealDef_38 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ := fun σ => by
    have : (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ (auxDef_10778 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (aux_le_lem_2748 _ _)).trans
        (mul_le_mul (((hz i).2.aux_sym_9458 A.mass).1.trans hr) (((aux_lem_17093 A.mass σ _).aux_sym_9458 A.mass).1.trans hr)
          (aux_sym_6881 _) (by positivity))
    linarith [aux_le_lem_6818 A.mass (ν := auxDef_10778 ℚ) (ϑ := s.aux_sym_5344 16) (z := z) σ,
      sq_nonneg (aux_sym_2804 (nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r z σ 0))]
  have mean : ∀ p : aux_sym_4191 C₀ s.J, (𝔼 σ, (err p σ + 2 * auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ)) ≤ 6 * s.aux_sym_1530 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have h_step_52895 : (𝔼 σ : Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1), auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ) ≤ _ :=
      aux_le_lem_7662 (aux_lem_14443 (K := aux_sym_7243 p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.aux_sym_1530 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.aux_sym_1530 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.aux_sym_1530; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans aux_sym_5647, h_step_52895.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := AuxNs6603.aux_le_lem_1948 _ (fun σ p => err p σ + 2 * auxDef_11497 (auxDef_10778 (aux_sym_7243 p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (aux_le_lem_3269 σ))) aux_sym_8974 (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (AuxNs6603.aux_lem_362 le_rfl mean)
  have t₁ : s.aux_sym_1530 12 * s.lam ^ 11 = s.aux_sym_1530 1 := aux_eq_lem_10631 l₀ 1 11
  have t₂ : s.aux_sym_1530 1 * s.lam = 1 := by rw [Sc.aux_sym_1530, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.aux_sym_1530 12 ≤ s.aux_sym_1530 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.aux_sym_1530 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.aux_sym_1530 12 + (5 * s.aux_sym_1530 12 + s.lam ^ 8) / s.lam ^ 11) / s.aux_sym_1530 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.aux_sym_1530 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : AuxNs6603 (s.aux_sym_1530 1) fun p => err p σ ≤ 1 ∧ Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) ∧
      ∀ v, auxDef_10778 (aux_sym_7243 p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [aux_le_lem_3269 (ν := auxDef_10778 (aux_sym_7243 p.1)) σ], aux_ne_zero_lem_938 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.aux_sym_3478 (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [aux_le_lem_6818 A.mass (ν := auxDef_10778 ℚ) (ϑ := s.aux_sym_5344 16) (z := z) σ]
omit hA in
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_19 (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : 2 * a' + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ς D' → aux_sym_5167.aux_sym_2357.AuxNs343 d 𝒮 B y R D ε →
    aux_sym_5167.aux_sym_2357.AuxNs214 d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → aux_sym_2804 y ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam → (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : aux_sym_4191 C₀ s.J → (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2) ∧ AuxNs6603 (ε + ς + s.aux_sym_1530 16) fun p =>
        aux_sym_740 (u p) (R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) ∧
        AuxStruct242 (𝒮 p).T j (ε * s.lam + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) (auxDef_13770 B.X (aux_decl_921 B.X (u p))) ∧
        ∀ σ, Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) →
          dist (nnrealDef_183 (A.res p.1).mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • A.auxDef_6224 p.1 z₀) σ 0)
            ((𝒮 p).aux_decl_62 (u p)) ≤ √(err p σ) + (ε * s.lam + aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * ς + 3 * s.aux_sym_1530 16) + 1 := by
  classical
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_5 n h₀ a' (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear h_step_10728
  obtain ⟨aux_sym_8494, card, good⟩ := (hy.shadow.aux_decl_400 hG.lift).aux_decl_400 hz.red
  have one : ∀ p : aux_sym_4191 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.aux_sym_3125 C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.aux_sym_5344 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ aux_sym_8494 →
        aux_sym_740 u (R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) ∧ AuxStruct242 (𝒮 p).T j (ε * s.lam + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam) (auxDef_13770 B.X (aux_decl_921 B.X u)) ∧
        ∀ σ, Function.Injective (auxDef_10778 (aux_sym_7243 p.1) ∘ σ) →
          dist (nnrealDef_183 (A.res p.1).mass (auxDef_10778 _) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • A.auxDef_6224 p.1 z₀) σ 0)
            ((𝒮 p).aux_decl_62 u) ≤ √(err σ) + (ε * s.lam + aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * ς + 3 * s.aux_sym_1530 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ aux_sym_8494
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, aux_sym_3679⟩, lift⟩, red⟩ := good p hp
    have size : aux_sym_2804 (yo B.X) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam := by
      have h₁ := dist_le_lem_234 ((𝒮 p).aux_decl_62 (yo B.X)) (A.auxDef_6224 p.1 y)
      rw [((𝒮 p).aux_eq_lem_14053 _).2, (aux_eq_lem_3563 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + ε) * s.lam ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * ς + 3 * s.aux_sym_1530 16) r (A.auxDef_6224 p.1 z₀) sh range size hz.low hr
      ((aux_lem_19495 p.1).2 hz.aux_sym_5647) fun E hE => by
        have box := dist_lem_19 (A.auxDef_6224 p.1 y) (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • A.auxDef_6224 p.1 G) ((𝒮 p).aux_decl_62 (yo B.X))
          (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • (𝒮 p).aux_decl_62 ((𝒮 p).T.G j E))
        rw [aux_sym_10020.dist_eq_of_nnreal_lem] at box
        rw [(𝒮 p).aux_eq_lem_1073, (𝒮 p).eq_of_nnreal_lem_250]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, aux_sym_8494, card, e₂⟩
private theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_22 (a c : ℕ) (ha : 1 ≤ a)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : a + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) (h_step_16647 : c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) →
    aux_sym_5167.aux_sym_2357.AuxNs343 d 𝒮 B y R D ε → aux_sym_5167.aux_sym_2357.AuxNs214 d C₀ s y G R D' r z₀ → aux_sym_2804 y ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam → aux_sym_2804 u ≤ s.lam ^ 4 →
    u.aux_sym_181 = z₀.aux_sym_181 → aux_sym_6129 z₀ (aux_decl_921 B.Y G) ≤ aux_sym_6129 u (aux_decl_921 B.Y G) → dist y' (aux_decl_921 B.X u.aux_sym_2728) ≤ s.aux_sym_1530 16 →
    Ψ ≤ aux_sym_2804 z₀ ^ 2 - aux_sym_2804 u ^ 2 + 2 → aux_sym_2804 y' ^ 2 ≤ aux_sym_2804 y ^ 2 - Ψ + 40 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam ^ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_4 (n := n) hA h₀ a c ha (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 140 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 10 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 a (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s aux_sym_5549 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos aux_sym_3679 hΨ
  clear h_step_10728 h_step_16647
  have l₀ : 0 < s.lam := by linarith
  have ϱ := aux_sym_5167.aux_sym_2357.aux_le_lem_5672 l₀.le (by linarith)
  have t₁ : s.aux_sym_1530 1 * s.lam = 1 := by rw [Sc.aux_sym_1530, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.aux_sym_1530 2 * s.lam = s.aux_sym_1530 1 := by simpa using aux_eq_lem_10631 l₀ 1 1
  have t₃ : s.aux_sym_1530 3 * s.lam = s.aux_sym_1530 2 := by simpa using aux_eq_lem_10631 l₀ 2 1
  have t₄ : s.aux_sym_1530 16 ≤ s.aux_sym_1530 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.aux_sym_1530 16 * s.lam ^ 4 ≤ s.aux_sym_1530 1 := (aux_eq_lem_10631 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have h_step_7948 := anti.2.2.1 16
  have h_step_15042 : 10 * s.aux_sym_1530 1 ≤ 1 := by nlinarith
  have aux_sym_5647 : 3 * s.aux_sym_1530 16 ≤ s.aux_sym_1530 2 := by nlinarith
  have h_step_2443 : aux_sym_2804 G ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1 := (hG.rat.range.aux_sym_9458 A.mass).1
  have total : aux_sym_2804 y + aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * aux_sym_2804 G + 1 ≤ 7 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam := by
    have := mul_le_mul ϱ h_step_2443 (aux_sym_6881 G) (by positivity)
    nlinarith
  have aux_sym_3103 := aux_sym_1459 B (s.aux_le_lem_3922 ..) (s.aux_le_lem_3922 ..) hy.rat.mean hG.rat.mean hy.aux_sym_2478 (aux_sym_5549 𝒮 j hj B G hG)
    hG.off (hz.aux_sym_3679.trans aux_sym_5647) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.aux_sym_1530 2 * (7 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam) ≤ 1 :=
    calc 20 * s.aux_sym_1530 2 * (7 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam) = s.aux_sym_1530 2 * s.lam * (140 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 1) := by ring
      _ ≤ s.aux_sym_1530 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ^ 2 * (3 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) ^ 2 ≤ 36 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ^ 2 * (9 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * 1) := by gcongr; exact anti.2.1 (Nat.zero_le a)
      _ = 36 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam ^ 2 := by nlinarith
  have close : aux_sym_2804 y' ≤ aux_sym_2804 (aux_decl_921 B.X u) + 3 * s.aux_sym_1530 16 := by
    have h₁ := (dist_le_lem_256 B.X u.aux_sym_2728 u).trans_eq (dist_eq_lem_154 u)
    rw [mean] at h₁
    linarith [dist_le_lem_234 y' (aux_decl_921 B.X u.aux_sym_2728), dist_le_lem_234 (aux_decl_921 B.X u.aux_sym_2728) (aux_decl_921 B.X u), hz.mean]
  have short : aux_sym_2804 (aux_decl_921 B.X u) ≤ s.lam ^ 4 := (aux_le_lem_3648 (aux_lem_5172 B.X).1 (aux_lem_5172 B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (aux_sym_6881 _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short h_step_7948.le
  have e₆ : s.aux_sym_1530 16 * s.aux_sym_1530 16 ≤ s.aux_sym_1530 1 * s.aux_sym_1530 1 :=
    mul_self_le_mul_self h_step_7948.le (anti.2.2.2 (by norm_num))
  have e₇ : s.aux_sym_1530 1 * (10 * s.aux_sym_1530 1) ≤ s.aux_sym_1530 1 * 1 := by gcongr
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_56 (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : 2 * a' + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : auxDef_12253 s n C₀ j) (G y : A.M.F) (R D ε : ℝ), aux_sym_5167.aux_sym_2357.AuxNs10 d 𝒮 B G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) → aux_sym_5167.aux_sym_2357.AuxNs343 d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → aux_sym_2804 y ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ aux_sym_5167.aux_sym_2357.AuxNs343 d 𝒮 B y' (R + 4 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) (D + s.lam ^ C') (ε + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a') ∧
      aux_sym_2804 y' ^ 2 ≤ aux_sym_2804 y ^ 2 - Ψ + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a' * s.lam ^ 2 ∧ aux_sym_5167.aux_sym_2357.AuxNs3684 B y G ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C₁, h_step_21568, label⟩ := aux_sym_5167.aux_sym_2357.eventually_le_lem_27 hA h₀ c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, proj⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ 16 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_19 (d := d) (n := n) h₀ a' (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_ne_zero_lem_3 (A := A) h₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_20 hA h₀,
    aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_22 (n := n) hA h₀ (a' + 1) c (by omega) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_log_le_lem_7 h₀,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 4 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 10 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 3 (C₁ + 42) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 40 0 a' (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_59 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 4 (a' + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))]
    with s label proj h_step_18109 nodes aux_sym_1287 drop sizes ht hl hl' aux_sym_5952 hJ' anti aux_sym_5656 one aux_sym_1530
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.aux_sym_5344 16 := by rw [← NNReal.coe_pos, aux_eq_lem_5459 l₀.le]; exact anti.2.2.1 16
  have h_step_15042 : ∀ k, 1 ≤ k → s.aux_sym_1530 k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.aux_sym_1530, pow_one, one_div]; gcongr)
  have h_step_15262 := h_step_15042 16 (by norm_num)
  have lt : 20 ≤ s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at aux_sym_5656 hl
  have h_step_3147 := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.aux_sym_5344 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, aux_sym_9569 (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.aux_sym_5344 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := h_step_18109 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (aux_lem_28232 _).2 hz.aux_sym_5647) e₀ e₁
  have c₁ := aux_sym_9569 (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := aux_sym_9569 (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := aux_sym_1287 r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.aux_sym_5647 hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := of_nnreal_lem_319 (W := A.toAuxStruct53) (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := nnrealDef_183 A.mass (auxDef_10778 ℚ) (s.aux_sym_5344 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).aux_sym_181 = z₀.aux_sym_181 := aux_eq_lem_10091 A.mass pos inj z₀ hz.aux_sym_5647 (fun i a => A.fld_1840 _ _ _) 0
  have small : |(ξ 0).aux_sym_181| ≤ 2 * s.aux_sym_1530 16 := mean ▸ hz.mean
  have range : aux_sym_740 (ξ 0) (r * s.aux_sym_5344 16) := aux_lem_17093 A.mass σ 0
  obtain ⟨y', rat, aux_sym_3679, lift⟩ := proj 𝒮 B.X (ξ 0).aux_sym_2728 _ _ uo ⟨_, finset_lem_55 _ _⟩ (IsRat.aux_sym_2728 hA fin range)
    (by linarith [aux_sym_9569 (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.aux_sym_3125 C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (auxDef_10778 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, aux_sym_9569 (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), aux_sym_9569 (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (AuxNs355.dist_le_lem_261 ((aux_lem_5172 B.X).1.aux_sym_571 (aux_lem_5172 B.X).2) y' (aux_lem_12094 B.X _)).trans
      (aux_sym_3679.trans (anti.2.2.2 (by norm_num)))
  ·
    have aux_sym_4795 : AuxNs2909 B.X := (aux_sym_3104.1 (B.aux_sym_4795 (s.aux_le_lem_3922 ..) (s.aux_le_lem_3922 ..))).1
    refine (((shadow.aux_decl_400 good).aux_decl_400 red).aux_decl_400 lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (aux_eq_lem_10563 aux_sym_4795 (aux_lem_12094 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.aux_decl_921 B.X).mono (by linarith)
    have d₁ := (aux_lem_20003 p.1 (ξ 0).aux_sym_2728 (ξ 0)).trans_eq (dist_eq_lem_154 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have h_step_25487 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have h_step_41891 := mul_le_mul_of_nonneg_right (aux_sym_5167.aux_sym_2357.aux_le_lem_5672 l₀.le (by linarith)) h_step_3147.le
    have h_step_8628 := mul_le_mul_of_nonneg_right aux_sym_5656 l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [h_step_15042 21 (by norm_num)]
  ·
    have product : aux_sym_6129 z₀ (aux_decl_921 B.Y G) ≤ aux_sym_6129 (ξ 0) (aux_decl_921 B.Y G) :=
      aux_le_lem_5822 A.mass pos inj z₀ _ hz.aux_sym_5647 (fun i a => by
        rw [aux_eq_lem_13666, ← aux_sym_5245 (B.g (i + 1)) (aux_sym_6440.aux_sym_294 (z₀.step a)), aux_lem_12094 B.Y G _ (B.aux_sym_2423 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.aux_sym_9458 A.mass).1.trans hr') mean product
      aux_sym_3679 (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right aux_sym_5656 (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.aux_decl_400 red).aux_decl_400 hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have aux_sym_3750 : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, aux_sym_9569 (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := dist_le_lem_96 p.1 aux_sym_3750 (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.auxDef_6224 p.1 z₀) (A.auxDef_6224 p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.auxDef_6224 p.1 z₀)]
    linarith [h_step_15042 21 (by norm_num)]
end aux_sym_4249.aux_sym_1256
