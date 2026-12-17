module

public import Proofs.Measure.MeasureAlgHomZmod3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355 aux_sym_10033

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x y z : X} {n : ℝ}
theorem aux_le_lem_851 (hx : aux_sym_2804 x ^ 2 = n) (hxy : aux_sym_6129 x y = 0) : n ≤ aux_sym_6129 x (x ⊞₂ y) := by
  have := aux_lem_27896 x x y
  rwa [aux_sym_2604, hx, hxy, add_zero] at this
theorem aux_eq_lem_8445 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hxy : aux_sym_6129 x y = 0) :
    aux_sym_2804 (x ⊞₂ y) ^ 2 = 2 * n := by rw [aux_eq_lem_15214, hx, hy, hxy]; ring
theorem aux_eq_lem_4488 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n) (hxy : aux_sym_6129 x y = 0)
    (hxz : aux_sym_6129 x z = 0) : aux_sym_2804 (x ⊞₂ y) = aux_sym_2804 (x ⊞₂ z) :=
  (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [aux_eq_lem_8445 hx hy hxy, aux_eq_lem_8445 hx hz hxz])
theorem aux_le_lem_6260 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n) (hxy : aux_sym_6129 x y = 0)
    (hxz : aux_sym_6129 x z = 0) : aux_sym_6129 (x ⊞₂ y) z ≤ n := by
  have h₁ := aux_lem_27896 (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (aux_le_lem_2748 (x ⊞₂ y) (x ⊞₂ z))
  rw [← aux_eq_lem_4488 hx hy hz hxy hxz, ← pow_two, aux_eq_lem_8445 hx hy hxy] at h₂
  have h₃ := aux_le_lem_851 hx hxy
  rw [aux_sym_876] at h₃
  linarith
theorem aux_eq_lem_10764 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n) (hxy : aux_sym_6129 x y = 0)
    (hxz : aux_sym_6129 x z = 0) (h : n ≤ aux_sym_6129 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine aux_eq_lem_16131 (aux_eq_lem_4488 hx hy hz hxy hxz).le ?_
  have h₃ := aux_le_lem_851 hx hxy
  rw [aux_sym_876] at h₃
  rw [aux_eq_lem_8445 hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K}
theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem aux_lem_32638 (z : OnePoint (ZMod p) → M.F) : ∃ h : aux_sym_3096 p M, h.AuxNs1207 ∧ aux_sym_2804 h = aux_sym_10836 z ∧
    aux_sym_10836 z ^ 2 = ∑ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) h - h.aux_sym_92 := by
  classical
  have H := aux_lem_17755 p (Finset.univ.map (aux_sym_138 (K := K) p)) fun v => z (Function.invFun (aux_sym_138 p) v)
  refine ⟨_, H.fin, aux_eq_lem_12179 p _ _ OnePoint.infty, ?_⟩
  rw [aux_sym_10836, aux_sym_6767, ← aux_eq_lem_12179, ← H.eq, AuxNs4528.AuxNs6552, Finset.sum_map]
  simp only [Function.leftInverse_invFun (aux_sym_138 (K := K) p).injective _]

theorem finset_sum_le_of_zmod_lem_9 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (aux_sym_10836 z ^ 2 - aux_sym_10836 z * aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, aux_sym_8921⟩ := aux_lem_32638 z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_eq_lem_126]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := aux_sym_1955 p ((aux_sym_138 (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at aux_sym_8921
  have node : ∀ s, aux_sym_6129 h (AuxNs4528.aux_sym_2745 _ (z a ⊞₂ z b)) + c * AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) h ≤
      aux_sym_10836 z * aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := AuxNs4528.aux_le_lem_412 h (AuxNs4528.aux_sym_2745 _ (z a ⊞₂ z b)) (aux_sym_138 p s)
    have h₂ := mul_le_mul_of_nonneg_left (AuxNs4528.aux_le_lem_9326 h (aux_sym_138 p s) (z s)) c.coe_nonneg
    have h₃ := aux_lem_27896 (h.aux_sym_347 (aux_sym_138 p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (aux_le_lem_2748 (h.aux_sym_347 (aux_sym_138 p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [AuxNs4528.aux_eq_lem_12057] at h₁
    rw [eq_of_nnreal_lem_359, aux_sym_876 _ (z s)] at h₃
    rw [AuxNs4528.aux_eq_lem_8989, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [aux_sym_8921]
  linarith

theorem eq_of_zmod_lem_263 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, aux_sym_2804 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → aux_sym_6129 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ aux_sym_10836 z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (aux_sym_10975 : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ aux_sym_10836 z := aux_sym_6881 _
  have sq : ∀ t, aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * aux_sym_6129 (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [aux_eq_lem_15214, aux_eq_lem_8445 (hn a) (hn b) (h0 a b hab), aux_eq_lem_14871, mul_pow, hn, eq_of_nnreal_lem_359, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ aux_sym_10836 z ^ 2 - aux_sym_10836 z * aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := aux_le_lem_6260 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ aux_sym_10836 z := by
      refine (sq_le_sq₀ (aux_sym_6881 _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [aux_sym_10975.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (finset_sum_le_of_zmod_lem_9 z hab hc)
  have h₂ : aux_sym_10836 z ^ 2 ≤ aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (aux_sym_10836 z - aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine aux_eq_lem_10764 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s aux_sym_10975) ?_
  rw [sq s] at h₂
  nlinarith

end aux_sym_4249.aux_sym_1256.AuxNs5822
