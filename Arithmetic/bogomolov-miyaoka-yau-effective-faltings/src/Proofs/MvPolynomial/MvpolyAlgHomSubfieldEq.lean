import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section Values
variable {K F : Type} [Field K] [Field F] (z : aux_sym_3292 K F)

private lemma aux_sym_3292.aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [aux_sym_3292.val, h]

private lemma aux_sym_3292.aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_3292.aux_sym_6400 z z.A.one_mem]; exact map_one z.φ

private lemma aux_sym_3292.aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_3292.aux_sym_6400 z (z.A.mul_mem hx hy), aux_sym_3292.aux_sym_6400 z hx, aux_sym_3292.aux_sym_6400 z hy, ← map_mul]; rfl

private lemma aux_sym_3292.aeval_eq_lem_158 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (z.val ∘ w) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = z.A.subtype.toIntAlgHom (aeval w' p) := by
    rw [comp_aeval_apply]; rfl
  have hmem : aeval w p ∈ z.A := h1 ▸ (aeval w' p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval w p, hmem⟩ : z.A) = aeval w' p := Subtype.ext h1
  have h3 : z.val ∘ w = z.φ.toIntAlgHom ∘ w' := funext fun i => aux_sym_3292.aux_sym_6400 z (hw i)
  rw [aux_sym_3292.aux_sym_6400 z hmem, h2, h3]
  exact comp_aeval_apply (f := w') z.φ.toIntAlgHom p

private lemma aeval_mem_lem_25 {ι : Type} (f : ι → F) (p : MvPolynomial ι ℤ) :
    aeval f p ∈ Subfield.closure (Set.range f) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subfield.subset_closure ⟨i, rfl⟩)

end Values

section AuxNs6858

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

private lemma aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private lemma mvpoly_lem_226 {σ : Type} [DecidableEq σ] (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private lemma aux_le_lem_6274 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 1 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans' (by omega) |>.trans (hG.2 b)

private lemma aux_le_lem_4419 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (aux_le_lem_4419 hG k b).trans ((Nat.le_succ _).trans (aux_le_lem_6274 hG _))

private lemma aux_le_lem_10449 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate k) (aux_le_lem_4419 hG j b)

end AuxNs6858

namespace aux_sym_6047
variable {n : ℕ} (X : aux_sym_6047 n)

private def auxDef_4941 : AuxNs1828 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma aeval_ne_zero_of_mvpoly_lem_20 {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval X.τ H ≠ 0 := by
  intro h
  apply hH
  have h1 : aeval X.τ (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 := X.basis.1.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private lemma aux_lem_10392 {G : ℕ → ℕ} (h_step_32240 : AuxNs32.AuxNs2804 G) (l : Fin n) : aux_sym_9536 (G 1) X.τ (X.τ l) := by
  have h0 : aux_sym_9536 1 X.τ (0 : X.K) := ⟨MvPolynomial.X none, X_ne_zero _, mvpoly_lem_226 _, by simp⟩
  exact (h_step_32240 X.auxDef_4941 1 0 0 h0 h0).2.2.2.2.1 l

variable {E : Type} [Field E] (z : aux_sym_3292 X.K E) {G : ℕ → ℕ} {e : ℕ}

private lemma aux_ne_zero_lem_75 (hG : aux_sym_8606 G) (h_step_32240 : AuxNs32.AuxNs2804 G) (hgen : X.AuxNs4317 z e) {g : ℕ} (hg : G g ≤ e)
    {x : X.K} (hx0 : x ≠ 0) (hx : aux_sym_9536 g X.τ x) : z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hinv : aux_sym_9536 (G g) X.τ x⁻¹ := (h_step_32240 X.auxDef_4941 g x x hx hx).2.2.2.1
  have hxA := hgen x (aux_sym_10705 (((Nat.le_succ g).trans (aux_le_lem_6274 hG g)).trans hg) hx)
  have h_step_2835 := hgen _ (aux_sym_10705 hg hinv)
  have hmul : z.val x * z.val x⁻¹ = 1 := by
    rw [← aux_sym_3292.aux_lem_585 z hxA h_step_2835, mul_inv_cancel₀ hx0, aux_sym_3292.aux_lem_319]
  exact ⟨left_ne_zero_of_mul_eq_one hmul, eq_inv_of_mul_eq_one_right hmul⟩

private lemma aeval_ne_zero_of_mvpoly_lem_11 (hG : aux_sym_8606 G) (h_step_32240 : AuxNs32.AuxNs2804 G) (hR : AuxNs32.aux_sym_309 G) (hgen : X.AuxNs4317 z e)
    {g : ℕ} (hg : G (G g) ≤ e) {ι : Type} (w : ι → X.K) (hw : ∀ i, aux_sym_9536 g X.τ (w i))
    (p : MvPolynomial ι ℤ) (hp : aux_sym_388 g p) (aux_sym_8036 : aeval w p ≠ 0) : z.val (aeval w p) ≠ 0 := by
  have hq : AuxNs6360 g w (aeval w p) := ⟨p, 1, hp, aux_sym_413 g, by simp, by simp⟩
  have hx : aux_sym_9536 (G g) X.τ (aeval w p) := (hR X.auxDef_4941 g ι).1 w _ hw hq
  exact (X.aux_ne_zero_lem_75 z hG h_step_32240 hgen hg aux_sym_8036 hx).1

end aux_sym_6047

theorem AuxNs3993 : auxDef_9320 := by
  intro G G' hL hS s n X E _ z hns hgen
  obtain ⟨hG, aux_sym_6565⟩ := hL
  obtain ⟨h_step_32240, hR, -, -, hQ, -⟩ := hS
  have hle : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (aux_le_lem_10449 hG hk s).trans (aux_sym_6565 s)
  have h1 : G s ≤ G' s := hle 1 (by norm_num)
  have h2 : G (G s) ≤ G' s := hle 2 (by norm_num)
  have h3 : G (G (G s)) ≤ G' s := hle 3 (by norm_num)
  have hs : ∀ x, aux_sym_9536 s X.τ x → x ∈ z.A := fun x hx =>
    hgen x (aux_sym_10705 ((Nat.le_succ s).trans ((aux_le_lem_6274 hG s).trans h1)) hx)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, h_step_8519, h_step_53716, h_step_21811⟩
    have hτ : ∀ l, aux_sym_9536 (G (s + 1)) X.τ (X.τ l) := fun l =>
      aux_sym_10705 (hG.1 (by omega)) (X.aux_lem_10392 h_step_32240 l)
    have hg : G (G (G (s + 1))) ≤ G' s :=
      (hG.1 (hG.1 (hG.1 (aux_le_lem_6274 hG s)))).trans (hle 4 (by norm_num))
    have hgs : s ≤ G (s + 1) := (Nat.le_succ s).trans ((Nat.le_succ _).trans (aux_le_lem_6274 hG _))
    have h_step_18860 : ∀ l, X.τ l ∈ z.A := fun l =>
      hgen _ (aux_sym_10705 ((show G (s + 1) ≤ G (G (G (s + 1))) from aux_le_lem_4419 hG 2 _).trans hg) (hτ l))
    apply X.aeval_ne_zero_of_mvpoly_lem_11 z hG h_step_32240 hR hgen hg X.τ hτ H (aux_sym_6714 hgs h_step_53716) (X.aeval_ne_zero_of_mvpoly_lem_20 h_step_8519)
    rw [(aux_sym_3292.aeval_eq_lem_158 z X.τ h_step_18860 H).2]
    exact h_step_21811
  · exact fun x hx0 hx => X.aux_ne_zero_lem_75 z hG h_step_32240 hgen h1 hx0 hx
  · intro ι _ w hw
    have h_step_3140 : ∀ i, w i ∈ z.A := fun i => hs _ (hw i)
    refine ⟨fun p => ⟨(aux_sym_3292.aeval_eq_lem_158 z w h_step_3140 p).2, fun hp hz => ?_⟩, fun hcard x hx hxs => ?_⟩
    · by_contra aux_sym_8036
      exact X.aeval_ne_zero_of_mvpoly_lem_11 z hG h_step_32240 hR hgen h2 w hw p hp aux_sym_8036 ((aux_sym_3292.aeval_eq_lem_158 z w h_step_3140 p).2.trans hz)
    · obtain ⟨a, b, ha, hb, aux_sym_989, hab⟩ :=
        (hQ X.auxDef_4941 s ι w x ⟨(show Fintype.card X.auxDef_4941.τ = n from Fintype.card_eq_nat_card.trans
          ((Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n))).le.trans hns, hcard, hw⟩ hxs hx : AuxNs6360 (G s) w x)
      have hwG : ∀ i, aux_sym_9536 (G s) X.τ (w i) := fun i =>
        aux_sym_10705 ((Nat.le_succ s).trans (aux_le_lem_6274 hG s)) (hw i)
      have hbv := X.aeval_ne_zero_of_mvpoly_lem_11 z hG h_step_32240 hR hgen h3 w hwG b hb aux_sym_989
      obtain ⟨h_step_11398, h_step_41780⟩ := aux_sym_3292.aeval_eq_lem_158 z w h_step_3140 b
      obtain ⟨-, h_step_17172⟩ := aux_sym_3292.aeval_eq_lem_158 z w h_step_3140 a
      have aux_sym_1515 : z.val (aeval w b) * z.val x = z.val (aeval w a) := by
        rw [← aux_sym_3292.aux_lem_585 z h_step_11398 (hs x hxs)]
        exact congrArg z.val hab
      have hxv : z.val x = aeval (z.val ∘ w) a / aeval (z.val ∘ w) b := by
        rw [← h_step_17172, ← h_step_41780, eq_div_iff hbv, mul_comm, aux_sym_1515]
      rw [hxv]
      exact div_mem (aeval_mem_lem_25 _ a) (aeval_mem_lem_25 _ b)

end aux_sym_5167.aux_sym_7962.Cone
