module
public import Proofs.Derivation.DerivationMvpolyPoly27
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq16

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyAevalDef_75 mvpolyCoeffSumDef_18)
open Fintype (card)

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_lt_lem_477 (L : ℕ) : 0 < size L := by unfold size; positivity

theorem aux_le_lem_3984 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem aux_le_lem_7821 {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := aux_sym_7553 h

theorem aux_le_lem_566 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem aux_le_lem_131 (L : ℕ) : L ≤ size L :=
  (aux_le_lem_566 le_rfl).trans (aux_le_lem_566 le_rfl)

@[simp] theorem aux_eq_lem_4160 (a : ℕ) : aux_sym_4185 a 0 = 1 := by simp [aux_sym_4185]

theorem aux_eq_lem_7540 (a k : ℕ) : aux_sym_4185 a (k + 1) = 1000 * (a + 1) * aux_sym_4185 a k := by
  simp only [aux_sym_4185, pow_succ]; ring

theorem aux_eq_lem_10379 (a k k' : ℕ) : aux_sym_4185 a (k + k') = aux_sym_4185 a k * aux_sym_4185 a k' := by
  simp only [aux_sym_4185, pow_add]

theorem aux_lt_lem_312 (a k : ℕ) : 0 < aux_sym_4185 a k := by unfold aux_sym_4185; positivity

theorem aux_le_lem_2441 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem aux_le_lem_9842 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : aux_sym_4185 a k ≤ aux_sym_4185 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem aux_le_lem_9428 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a' k' :=
  (aux_le_lem_9842 k ha).trans (aux_le_lem_2441 a' hk)

theorem aux_lt_lem_569 (a : ℕ) : a < aux_sym_4185 a 1 := by simp [aux_sym_4185]; omega

theorem aux_lt_lem_245 {a k : ℕ} (hk : 0 < k) : a < aux_sym_4185 a k :=
  (aux_lt_lem_569 a).trans_le (aux_le_lem_2441 a hk)

theorem aux_le_lem_4508 (a k : ℕ) : 2 * aux_sym_4185 a k ≤ aux_sym_4185 a (k + 1) := by
  rw [aux_eq_lem_7540]; exact Nat.mul_le_mul_right _ (by omega)

theorem aux_lem_30828 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h_step_26865 : X ≤ X')
    (hb : b ≤ b') (h : aux_sym_270 X b P) : aux_sym_270 X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_step_26865 _))⟩

theorem aux_lem_20031 {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hL : L ≤ L') (h : AuxNs302 X L y f) : AuxNs302 X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, aux_lem_30828 hX h_step_26865 (aux_sym_7553 hL) hs, he⟩

theorem mvpoly_lem_35 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    aux_sym_270 N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]
  simpa using hN

theorem aux_lem_7021 {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    aux_sym_270 N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4.aux_lem_10125]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_sym_12 (y : z.A) : z.val y = z.φ y := by
  unfold aux_sym_5167.V.AuxStruct13.val; simp [y.2]

theorem aux_lem_530 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := aux_sym_12 z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← aux_sym_12 z ⟨x, hx⟩, ← aux_sym_12 z ⟨y, hy⟩] at this
  exact this

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := aux_sym_12 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← aux_sym_12 z ⟨x, hx⟩, ← aux_sym_12 z ⟨y, hy⟩] at this
  exact this

theorem aux_eq_lem_77 {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := aux_sym_12 z (-⟨x, hx⟩)
  rw [map_neg, ← aux_sym_12 z ⟨x, hx⟩] at this
  exact this

theorem aux_lem_432 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, aux_lem_530 z hx (z.A.neg_mem hy), aux_eq_lem_77 z hy, sub_eq_add_neg]

theorem aux_eq_lem_60 (n : ℤ) : z.val (n : K) = n := by
  have := aux_sym_12 z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem aux_eq_lem_4 (n : ℕ) : z.val (n : K) = n := by exact_mod_cast aux_eq_lem_60 z n

theorem aux_lem_319 : z.val (1 : K) = 1 := by exact_mod_cast aux_eq_lem_4 z 1

theorem aux_sym_290 : z.val (0 : K) = 0 := by exact_mod_cast aux_eq_lem_4 z 0

theorem sum_lem_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_290 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_lem_530 z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem aux_lem_14696 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_319 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, aux_lem_585 z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem aux_sym_10227 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact aux_sym_12 z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, aux_sym_12, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem det_eq_of_matrix_lem_29 {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, aux_sym_12, RingHom.map_det]
  congr 1
  ext i j
  exact (aux_sym_12 z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem aux_sym_8761 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.aux_sym_8954 X L f) : 𝒢.aux_sym_8954 X' L' f :=
  ⟨h.1, aux_lem_20031 hX h_step_26865 hL h.2⟩

theorem of_derivation_lem_215 {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hL : L ≤ L') (h : 𝒢.aux_sym_311 X L v) : 𝒢.aux_sym_311 X' L' v :=
  ⟨h.1, fun a i => 𝒢.aux_sym_8761 hX h_step_26865 hL (h.2 a i)⟩

theorem of_derivation_lem_277 {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (h_step_26865 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.AuxNs74 X L v u) : 𝒢.AuxNs74 X' L' v u :=
  ⟨𝒢.of_derivation_lem_215 hX h_step_26865 hL h.1, h.2⟩

theorem aux_lem_209 {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') (h : 𝒢.AuxNs220 a X L f) : 𝒢.AuxNs220 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.aux_sym_8761 hX h_step_26865 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem aux_lem_20275 {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.AuxNs1374 a X L k) : 𝒢.AuxNs1374 a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact aux_lem_30828 (by have := h.2.2.1; omega) le_rfl
    (aux_sym_7553 (Nat.add_le_add_left (aux_le_lem_2441 a hk) L)) hs

theorem sum_eq_of_derivation_matrix_lem_2 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (aux_sym_6589 : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.aux_sym_6674 (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.aux_sym_6674 v f := by
  ext a l
  simp only [aux_sym_6674, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (sum_lem_4 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (aux_sym_6589 b l)).2]
  exact Finset.sum_congr rfl fun b _ => aux_lem_585 𝒢.z (hP a b) (aux_sym_6589 b l)

end Germ

theorem Germ.aux_lem_7427 (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hL : L ≤ L') (aux_sym_5952 : 0 ≤ J)
    (h : 𝒢.AuxNs345 a X L J f) : 𝒢.AuxNs345 a' X' L' J f :=
  ⟨𝒢.aux_lem_209 ha hX h_step_26865 hL h.1, h.2.trans (by gcongr)⟩

theorem of_mvpoly_lem_289 {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : aux_sym_270 N 2 P) : aux_sym_270 N (size L) P :=
  aux_lem_30828 hN le_rfl (aux_le_lem_3984 L) hP

section h_step_23099
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (aux_sym_8159 : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.aux_sym_8954 X L (y l)) → aux_sym_270 X (size L) P →
      𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (aeval y P))
include aux_sym_8159

theorem aux_lem_9901 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X L f) (hg : 𝒢.aux_sym_8954 X L g) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (f + g) := by
  have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
  have h := aux_sym_8159 (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs h_step_4123 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (of_mvpoly_lem_289 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvpoly_lem_35 (by omega) 0) (mvpoly_lem_35 (by omega) 1)))
  simpa using h

theorem aux_lem_30819 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X L f) (hg : 𝒢.aux_sym_8954 X L g) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (f * g) := by
  have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
  have h := aux_sym_8159 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs h_step_4123 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (of_mvpoly_lem_289 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (mvpoly_lem_35 (by omega) 0) (mvpoly_lem_35 (by omega) 1)))
  simpa using h

theorem aux_lem_28966 (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.aux_sym_8954 X L f) :
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (-f) := by
  have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
  have h := aux_sym_8159 (Fin 1) ![f] (-MvPolynomial.X 0) hs h_step_4123 hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (aux_lem_30828 (by omega) le_rfl (by have := aux_le_lem_3984 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (mvpoly_lem_35 (by omega) 0)))
  simpa using h

theorem aux_lem_24050 (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.aux_sym_8954 X L f) (hg : 𝒢.aux_sym_8954 X L g) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (f - g) := by
  have hS := aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_21592
  have h := aux_sym_8159 (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs h_step_4123 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (of_mvpoly_lem_289 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvpoly_lem_35 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (mvpoly_lem_35 (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end h_step_23099

end aux_sym_5167.V.AuxNs1303
