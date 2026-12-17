module
public import Proofs.NumberField.NumberFieldDerivationMvpolyLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937

section Point
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aeval_eq_lem_158 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, aux_eq_lem_60 z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [aux_lem_530 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [aux_lem_585 z hp.1 (hu i), hp.2]; rfl⟩

private theorem aux_sym_11015 {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : AuxNs3351 u (z.val ∘ u) :=
  fun f hf => by rw [← (aeval_eq_lem_158 z u hu f).2, hf, aux_sym_290]

private theorem mem_of_mvpoly_aeval_lem_4 (hz : AuxNs245 z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : aux_sym_388 e a) (hb : aux_sym_388 e b) (aux_sym_989 : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (aux_sym_6589 : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ AuxNs6360 e (z.val ∘ u) (z.val x) := by
  obtain ⟨h_step_11398, hbv⟩ := aeval_eq_lem_158 z u hu b
  obtain ⟨h_step_43564, hav⟩ := aeval_eq_lem_158 z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq aux_sym_989 (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := aux_lem_517 z hz h_step_43564 h_step_11398 aux_sym_6589
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact aux_sym_6589, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem aux_sym_413 {σ : Type} (k : ℕ) : aux_sym_388 k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace AuxStruct121
variable (X : AuxStruct121)

private def aux_sym_1281 : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem aux_mem_lem_699 : ∀ l, X.aux_sym_1281 l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem aux_lem_2206 {g : ℕ} (hS : X.AuxNs32 g) : ∀ l, aux_sym_9536 g X.y (X.aux_sym_1281 l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem aux_eq_lem_2208 : X.aux_sym_1281 ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem aux_eq_lem_9988 {g : ℕ} (hS : X.AuxNs32 g) : gen X.aux_sym_1281 = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem card_le_lem_213 {g : ℕ} (hS : X.AuxNs32 g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem card_le_lem_206 {g : ℕ} (hS : X.AuxNs32 g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem of_card_lem_39 (aux_sym_8186 : AuxNs32.AuxNs263 G) {g : ℕ} (hS : X.AuxNs32 g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, aux_sym_9536 g X.y (u l)) {x : X.K} (hx : aux_sym_9536 g X.y x)
    (hxu : x ∈ gen u) : AuxNs6360 (G g) u x :=
  aux_sym_8186.2.2.2.2.1 (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.auxDef_1759 X hS) g ι u x ⟨card_le_lem_213 hS, hc, hu⟩ hx hxu

private theorem aeval_ne_zero_of_mvpoly_lem_6 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {g e : ℕ} (hS : X.AuxNs32 g)
    (hE : ¬ aux_sym_6190 e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : aux_sym_388 (G g) b) (aux_sym_989 : aeval X.aux_sym_1281 b ≠ 0) : X.z.val (aeval X.aux_sym_1281 b) ≠ 0 := by
  intro aux_sym_6589
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := aux_sym_8186.2.2.2.2.2.2.2.2.1 (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.auxDef_1759 X hS) (G g)
    _ X.aux_sym_1281 _ b aux_eq_lem_2208 (fun l => aux_sym_10705 (aux_lem_2206 hS l) (hG.aux_sym_117 g).le) hb aux_sym_989
  have h0 := hH ℚ (X.z.val ∘ X.aux_sym_1281) (aux_sym_11015 X.z X.aux_sym_1281 aux_mem_lem_699)
    (by rw [← (aeval_eq_lem_158 X.z X.aux_sym_1281 aux_mem_lem_699 b).2]; exact aux_sym_6589)
  refine hE ⟨H, h_step_8519, aux_sym_6714 h_step_53716 he, ?_⟩
  have hc : (X.z.val ∘ X.aux_sym_1281) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) aux_eq_lem_2208
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem aux_ne_zero_lem_373 (aux_sym_8186 : AuxNs32.AuxNs263 G) {g e k : ℕ} (hS : X.AuxNs32 g) (hR : auxDef_12161 e X.y X.z)
    {x : X.K} (hx : aux_sym_9536 k X.y x) (hk : k ≤ e) (h_step_36882 : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (aux_sym_8186.1 (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.auxDef_1759 X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (aux_sym_10705 hx hk)
  have h2 := hR x⁻¹ (aux_sym_10705 hi h_step_36882)
  intro h0
  have h := aux_lem_585 X.z h1 h2
  rw [mul_inv_cancel₀ hx0, aux_lem_319, h0, zero_mul] at h
  exact one_ne_zero h

private theorem aeval_ne_zero_of_mvpoly_lem_3 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) {g e : ℕ} (hS : X.AuxNs32 g)
    (hR : auxDef_12161 e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, aux_sym_9536 g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : aux_sym_388 (G g) b) (aux_sym_989 : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : aux_sym_9536 (G (G g)) X.y (aeval u b) :=
    (aux_sym_8186.2.1 (aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.AuxStruct121.auxDef_1759 X hS) (G g) ι).1 u _
      (fun l => aux_sym_10705 (hu l) (hG.aux_sym_117 g).le) ⟨b, 1, hb, aux_sym_413 _, by simp, by rw [map_one]; exact one_mul _⟩
  exact aux_ne_zero_lem_373 aux_sym_8186 hS hR hs ((hG.aux_sym_117 _).le.trans he) he aux_sym_989

private theorem aux_lem_33049 {G' : ℕ → ℕ} (hL : Lift G G') (aux_sym_8186 : AuxNs32.AuxNs263 G) {g : ℕ} {J : ℝ}
    (h : X.aux_decl_607 G' g J) : X.AuxNs1374 g g J := by
  obtain ⟨hS, hT, g', hg', h_step_26619, h_step_20195⟩ := h
  have hG := hL.1
  have h_step_55590 : g ≤ G' g' := hg'.trans ((hG.aux_sym_582 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 h_step_55590).trans h_step_26619.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_55590) (aux_sym_6339 _)).trans (h_step_26619.2 k)
  obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ :=
    of_card_lem_39 aux_sym_8186 hS X.aux_sym_1281 (card_le_lem_206 hS) (aux_lem_2206 hS) hf ((aux_eq_lem_9988 hS).symm ▸ IntermediateField.mem_top)
  have aux_sym_6589 := aeval_ne_zero_of_mvpoly_lem_6 hG aux_sym_8186 hS (fun h => h_step_20195 (Or.inl h))
    ((hG.aux_sym_3857 (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb aux_sym_989
  exact (mem_of_mvpoly_aeval_lem_4 X.z X.isLocal aux_mem_lem_699 ha hb aux_sym_989 hx aux_sym_6589).1

private theorem sum_ne_zero_lem_14 {G' : ℕ → ℕ} (hL : Lift G G') (aux_sym_8186 : AuxNs32.AuxNs263 G) (hQ : numberFieldSumDef_3 G) {g : ℕ}
    {J : ℝ} (h : X.AuxNs1374 g (G' g) J) (f : X.K) (hf : aux_sym_9536 g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, h_step_26619, hR⟩ := h
  have hG := hL.1
  have aux_sym_6565 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.aux_sym_3857 hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := aux_sym_6565 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := aux_sym_6565 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.aux_le_lem_9459 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans h_step_26619.1
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => aux_ne_zero_lem_373 aux_sym_8186 hS hR hf (aux_sym_6565 0 (by norm_num)) (aux_sym_6565 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := h_step_26619.2 k
      have := aux_sym_6339 (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ :=
      of_card_lem_39 aux_sym_8186 hS X.aux_sym_1281 (card_le_lem_206 hS) (aux_lem_2206 hS) hf ((aux_eq_lem_9988 hS).symm ▸ IntermediateField.mem_top)
    have aux_sym_6589 := aeval_ne_zero_of_mvpoly_lem_3 hG aux_sym_8186 hS hR h3 (aux_lem_2206 hS) hb aux_sym_989
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.aux_sym_1281) (X.z.val f) (mem_of_mvpoly_aeval_lem_4 X.z X.isLocal aux_mem_lem_699 ha hb aux_sym_989 hx aux_sym_6589).2
    have hl : ∀ l, ht ((X.z.val ∘ X.aux_sym_1281) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.aux_sym_1281) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_206 hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl))
      exact (hG.aux_sym_351 (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (aux_sym_6565 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.aux_sym_1281) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 h_step_35628]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_35628
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, aux_sym_989, hx⟩ := of_card_lem_39 aux_sym_8186 hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have aux_sym_6589 := aeval_ne_zero_of_mvpoly_lem_3 hG aux_sym_8186 hS hR h3 hS.size.1 hb aux_sym_989
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (mem_of_mvpoly_aeval_lem_4 X.z X.isLocal X.mem.1 ha hb aux_sym_989 hx aux_sym_6589).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => aux_sym_6339 _)))

end AuxStruct121

theorem aux_lem_21633 : auxDef_9320 := fun _ _ hL aux_sym_8186 hQ _ _ _ =>
  ⟨AuxStruct121.aux_lem_33049 hL aux_sym_8186, AuxStruct121.sum_ne_zero_lem_14 hL aux_sym_8186 hQ⟩

end aux_sym_5167.V.AuxNs1934
