import Proofs.MvPolynomial.MvpolyMatrixRingHom6
import Proofs.MvPolynomial.MvpolyPolyMatrix79
import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs6879
open Matrix Complex

theorem of_ring_hom_complex_lem_74 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ aux_sym_5808 g, ∃ τ' ∈ aux_sym_5808 g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : aux_sym_6975 g → ℤ, σ (aux_sym_5344 τ fun i => (y i : ℚ) / L) = κ * aux_sym_5344 τ' fun i => (((aux_sym_92 g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : ringHomComplexDef_52 g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have h_step_14446 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have h_step_17453 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_step_14446 h) 2)
  have aux_sym_9303 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => eq_of_ring_hom_complex_lem_43 σ (hL2 n)
  have : ∀ n, ∃ t ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) →
      σ (auxDef_12410 τ y) = s * auxDef_12410 t (aux_sym_9701 (aux_sym_92 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [aux_eq_lem_7650, aux_eq_lem_7650, ← eq_of_matrix_lem_315, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs aux_sym_6589 using this
  have : ∀ n, ∃ δ : AuxNs196 g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ aux_sym_2711 (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, auxDef_12410 (t (n + 1)) y = κ * auxDef_12410 (t n) (aux_sym_9701 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := eq_of_ring_hom_complex_lem_43 σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ (aux_sym_9701 (aux_sym_92 g k') *ᵥ z)) = s m * auxDef_12410 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (aux_lem_30606 (hL2 n) (aux_eq_lem_8411 (hL2 m) (h_step_17453 hm) (hk m)) hk').complex_eq_of_matrix_lem_55 dvd_rfl hz
        rw [aux_sym_6589 m _ (mem_of_matrix_complex_lem_14 _ (aux_sym_5266 (h_step_14446 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (aux_sym_3970 l1 (ht m)).aux_sym_5201 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, aux_eq_lem_4366, aux_eq_lem_4366, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (aux_sym_3705 (hL n) _), a (n + 1) n.le_succ _ (aux_sym_3705 (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := aux_lem_12720 l1 aux_sym_1247 γ (ht (n + 1)) (aux_eq_lem_1797 l1 (B.aux_sym_6874 γ hγ))
    rw [← e] at h
    have aux_sym_2720 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.aux_sym_6874 γ hγ with c | c
    · exact ⟨γ.1, aux_sym_2720, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using aux_sym_2720, aux_iff_lem_1224.2 (by rw [map_neg, aux_iff_lem_1224.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, eq_of_complex_lem_504, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → AuxNs196 g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have aux_sym_918 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, auxDef_12410 (t n) y = c * auxDef_12410 (t 0) (aux_sym_9701 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → AuxNs196 g ℤ := fun n => P n * aux_sym_92 g (k n)
  have v1 : ∀ a b, a ≤ b → aux_sym_2711 (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : aux_sym_7793 (2 * Lv a) (P a) = aux_sym_7793 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, aux_iff_lem_1224.1 ((d2 b).aux_sym_339 (Nat.mul_dvd_mul_left 2 (h_step_14446 h))), map_one, mul_one]
    have h2 := (of_zmod_lem_180 (g := g) (zmod_eq_lem_229 (hL2 a) ((hk a).symm.trans (aux_eq_lem_8411 (hL2 b) (h_step_17453 h) (hk b))))).aux_sym_339 (aux_sym_9303 a)
    rw [aux_iff_lem_1224, map_mul, map_mul, h1, aux_iff_lem_1224.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ y) = s 0 * auxDef_12410 (t 0) (aux_sym_9701 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := aux_sym_918 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ aux_sym_1357 (aux_sym_6975 g) → σ (auxDef_12410 τ y) = s n * c * auxDef_12410 (t 0) (aux_sym_9701 (v n) *ᵥ y) := fun y hy => by
      rw [aux_sym_6589 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.aux_sym_4076 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [aux_eq_lem_4366, ← map_ne_zero σ] at h0
    have hy := aux_sym_3705 hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).complex_eq_of_matrix_lem_55 (N := M) (by simp [Lv]) hy
    have a1 := aux_sym_6589 0 _ (aux_sym_5266 (hML 0) hy)
    have a2 := a _ (aux_sym_5266 (hML n) hy)
    rw [← one_mul (aux_sym_92 g (k 0)), ← P0, e, (aux_sym_3970 l1 (ht 0)).aux_sym_5201 (mem_of_matrix_complex_lem_14 _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let aux_sym_9982 : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have aux_sym_7635 : ∀ N, 0 < N → N ∣ 2 * Lv (aux_sym_9982 N) := fun N hN => by
    simp only [aux_sym_9982]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (aux_sym_9982 N), iff_of_ring_hom_complex_lem_5.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (aux_sym_9982 N),
    aux_eq_lem_8411 (hL2 _) ((aux_sym_7635 N hN).trans (aux_sym_9303 _)) (hk _), aux_iff_lem_1224.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (aux_sym_5266 ?_ hy)⟩, k 0, by simp [aux_sym_9982, v, P0, aux_sym_92], ?_⟩
  · rcases le_total (aux_sym_9982 N) (aux_sym_9982 N') with h | h
    · exact (v1 _ _ h).aux_sym_339 (aux_sym_7635 N (Nat.pos_of_dvd_of_pos b a))
    · exact aux_iff_lem_1224.2 (aux_iff_lem_1224.1 ((v1 _ _ h).aux_sym_339 (b.trans (aux_sym_7635 N' a)))).symm
  · calc _ = (aux_sym_92 g (k (aux_sym_9982 N)))ᵀ * ((P (aux_sym_9982 N))ᵀ * J (Fin g) ℤ * P (aux_sym_9982 N)) * aux_sym_92 g (k (aux_sym_9982 N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(aux_sym_918 _).1, aux_eq_lem_8622]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (aux_sym_7635 N' a)))
  · have := aux_eq_lem_8411 (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (aux_sym_9303 0)) (hk 0)
    exact_mod_cast this


end aux_sym_9078.AuxNs6879

namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem of_finset_lem_340 (aux_sym_4350 : aux_sym_2033) (aux_sym_9967 : auxDef_10251) (aux_sym_9222 : aux_sym_6445) (conn : auxDef_13077) (aux_sym_6696 : complexAnalyticEventuallyDef_22) {g M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hL : AuxNs5727 g M 𝒯) : complexDistDef_12 g M := by
  classical
  rintro τ c₀ ⟨aux_sym_5811, hs, t1, aux_sym_799, aux_sym_8036⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (τ t)) = τ t := fun t ht => (aux_sym_4350 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_1184 (τ t) ∈ aux_sym_7103 g := fun t ht => by
    show sym _ ∈ aux_sym_5808 g
    rw [hsym t ht]
    exact hs t ht
  have aux_sym_5952 : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_10930 (aux_sym_1184 (τ t)) = aux_sym_822 (τ t) := fun t ht => by
    unfold aux_sym_10930
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => aux_sym_1184 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (aux_sym_5811 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (aux_sym_1184 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, aux_sym_2720, h_step_28412, aux_sym_398, s, hind, hdim⟩ := aux_sym_6696 g _ U (fun t => aux_sym_1184 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h aux_sym_799
    exact aux_sym_8036 (by rw [← hsym _ aux_sym_799, ← hsym _ hz]; exact congrArg sym this))
  have h3 := aux_sym_9222 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_step_28412 (aux_sym_9967 g 𝔫).1 aux_sym_398
  refine ⟨𝔫, ⟨hs 0 hz, aux_sym_2720, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← aux_sym_5952 0 hz]
    exact h_step_28412 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← aux_sym_5952 0 hz, ← aux_sym_5952 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (aux_sym_10930 (aux_sym_1184 (τ 0))) = aux_sym_19 (τ 0) := by rw [aux_eq_lem_14156, aux_sym_10930, hsym 0 hz]
    unfold aux_sym_5355 aux_sym_4713
    rw [← h5]
    beta_reduce at hdim
    omega


end aux_sym_9078.aux_sym_5475
