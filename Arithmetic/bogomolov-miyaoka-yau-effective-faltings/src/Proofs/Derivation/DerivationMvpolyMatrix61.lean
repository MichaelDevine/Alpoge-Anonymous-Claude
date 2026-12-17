module
public import Proofs.Derivation.DerivationMatrixDet3
import Proofs.Derivation.DerivationMvpolyMatrixEq42
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyMatrixEq25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)
open aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6593 (sum_le_of_matrix_det_lem_3 matrix_det_le_lem_25 eq_of_derivation_submodule_lem_3
  sum_eq_of_derivation_lem_24 auxDef_2839 auxDef_4756 eq_of_derivation_lem_238 aux_eq_zero_lem_658
  aux_eq_lem_6927 eq_of_derivation_lem_778)
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937 (aux_sym_290 aux_lem_319 aux_lem_530 aux_lem_585 aux_lem_432 sum_lem_4 aux_lem_517
  det_eq_of_matrix_lem_29)

section AuxNs6858

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : aux_sym_9536 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem aux_lem_11407 (aux_sym_5779 : AuxNs32.AuxNs2804 G) (E : AuxNs1828) {i h : ℕ} {a b : E.K}
    (ha : aux_sym_9536 (G^[i] h) E.y a) (hb : aux_sym_9536 (G^[i] h) E.y b) :
    aux_sym_9536 (G^[i + 1] h) E.y (a + b) ∧ aux_sym_9536 (G^[i + 1] h) E.y (a * b) ∧
      aux_sym_9536 (G^[i + 1] h) E.y (-a) ∧ aux_sym_9536 (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := aux_sym_5779 E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem aux_lem_1772 (hG : aux_sym_8606 G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : aux_sym_9536 (G^[i] h) y x) : aux_sym_9536 (G^[j] h) y x :=
  aux_sym_10705 (hG.aux_sym_3857 hij le_rfl) hx

private theorem aux_lem_10092 (hG : aux_sym_8606 G) (aux_sym_5779 : AuxNs32.AuxNs2804 G) (E : AuxNs1828) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : aux_sym_9536 (G^[2] h) E.y (m : E.K) := by
  have h0 : aux_sym_9536 (G^[1] h) E.y (0 : E.K) :=
    aux_lem_19447 E.y ((Nat.le_add_left 1 h).trans (hG.aux_le_lem_9459 1 h))
  have := (aux_sym_5779 E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem sum_lem_166 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (E : AuxNs1828) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, aux_sym_9536 h E.y (a i)) : aux_sym_9536 (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, aux_sym_9536 (G^[2] h) E.y (a i) := fun i =>
    aux_sym_10705 (hG.aux_sym_582 2 h) (ha i)
  have h1 : aux_sym_9536 (G^[2] h) E.y (1 : E.K) := by
    simpa using aux_lem_10092 hG aux_sym_8186.1 E h 1 (by norm_num)
  have hm1 : aux_sym_9536 (G^[2] h) E.y (-1 : E.K) := by
    simpa using aux_lem_10092 hG aux_sym_8186.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with h_step_20107
  have hM : ∀ i j, aux_sym_9536 (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [h_step_20107, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (aux_lem_11407 aux_sym_8186.1 E h1 (ha' j)).1
    · rw [zero_add]; exact aux_lem_1772 hG (by norm_num) (ha' j)
  have aux_sym_6395 : aux_sym_9536 (G^[4] h) E.y M.det := by
    have := (aux_sym_8186.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.aux_sym_582 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have aux_sym_1515 : M.det = 1 + ∑ i, a i := by
    rw [h_step_20107, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [aux_sym_1515]; ring
  rw [hs]
  exact (aux_lem_11407 aux_sym_8186.1 E aux_sym_6395 (aux_lem_1772 hG (by norm_num) hm1)).1

end AuxNs6858

section AuxNs6103
variable {G : ℕ → ℕ}

private abbrev auxDef_4941 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) : AuxNs1828 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem aux_sym_6339 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_7553 (X : AuxStruct121) {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => aux_sym_10705 h (hX.size.1 j),
    fun l => aux_sym_10705 h (hX.size.2.1 l), fun i => aux_sym_10705 h (hX.size.2.2 i)⟩

private theorem aux_lem_20275 (X : AuxStruct121) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.AuxNs1374 g e J) : X.AuxNs1374 g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨aux_sym_5952, hc⟩, hgen⟩ := hX
  have h_step_35628 : 0 ≤ J := (Nat.cast_nonneg _).trans aux_sym_5952
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) h_step_35628
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨aux_sym_7553 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans aux_sym_5952, fun k => (mul_le_mul_of_nonneg_right hee (aux_sym_6339 _)).trans (hc k)⟩,
    fun f hf => hgen f (aux_sym_10705 he hf)⟩

private theorem of_derivation_lem_94 (X : AuxStruct121) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (aux_sym_6589 : X.AuxNs670 g v) {e : κ' → κ} (he : Function.Injective e) : X.AuxNs670 g (fun x => v (e x)) :=
  ⟨fun a => aux_sym_6589.1 (e a), aux_sym_6589.2.1.comp e he, fun a i => aux_sym_6589.2.2 (e a) i⟩

private theorem of_derivation_lem_283 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (X : AuxStruct121) {g n : ℕ}
    (hX : X.AuxNs32 g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, aux_sym_9536 g X.y (f i))
    (hγ : ∀ i, aux_sym_9536 g X.y (γ i)) (hD : ∀ i, aux_sym_9536 (G g) X.y (D (f i))) :
    aux_sym_9536 (G^[8] g) X.y (aux_sym_6468 f γ D) := by
  have h_step_12338 : ∀ i, aux_sym_9536 (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (aux_lem_11407 (i := 0) aux_sym_8186.1 (auxDef_4941 X hX) (hf i) (hf i)).2.2.2
    have hq := (aux_lem_11407 (i := 1) aux_sym_8186.1 (auxDef_4941 X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (aux_lem_11407 (i := 2) aux_sym_8186.1 (auxDef_4941 X hX) (aux_lem_1772 hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := sum_lem_166 hG aux_sym_8186 (auxDef_4941 X hX) (hn.trans (hG.aux_sym_582 3 g)) _ h_step_12338
  rwa [← Function.iterate_add_apply] at this

private theorem of_derivation_lem_11 (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (X : AuxStruct121) {g n : ℕ}
    (hX : X.AuxNs32 g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, aux_sym_9536 g X.y (f i))
    (hx : ∀ i, aux_sym_9536 (G g) X.y (x (f i)) ∧ aux_sym_9536 (G g) X.y (x (γ i)))
    (hy : ∀ i, aux_sym_9536 (G g) X.y (y (f i)) ∧ aux_sym_9536 (G g) X.y (y (γ i))) :
    aux_sym_9536 (G^[10] g) X.y (derivationSumDef_16 f γ x y) := by
  have h_step_12338 : ∀ i,
      aux_sym_9536 (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (aux_lem_11407 (i := 0) aux_sym_8186.1 (auxDef_4941 X hX) (hf i) (hf i)).2.2.2
    have h_step_14307 := (aux_lem_11407 (i := 1) aux_sym_8186.1 (auxDef_4941 X hX) (hx i).1 hinv).2.1
    have h_step_31961 := (aux_lem_11407 (i := 1) aux_sym_8186.1 (auxDef_4941 X hX) (hy i).1 hinv).2.1
    have hp := (aux_lem_11407 (i := 2) aux_sym_8186.1 (auxDef_4941 X hX)
      (aux_lem_1772 hG (i := 1) (by norm_num) (hy i).2) h_step_14307).2.1
    have hp' := (aux_lem_11407 (i := 2) aux_sym_8186.1 (auxDef_4941 X hX)
      (aux_lem_1772 hG (i := 1) (by norm_num) (hx i).2) h_step_31961).2.1
    have hn' := (aux_lem_11407 (i := 3) aux_sym_8186.1 (auxDef_4941 X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (aux_lem_11407 (i := 4) aux_sym_8186.1 (auxDef_4941 X hX) (aux_lem_1772 hG (by norm_num) hp) hn').1
  have := sum_lem_166 hG aux_sym_8186 (auxDef_4941 X hX) (hn.trans (hG.aux_sym_582 5 g)) _ h_step_12338
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def derivationFinsetOptionDef (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.aux_sym_9047 E w f then X.row v f else 0

private theorem eq_of_derivation_finset_lem_2 (X : AuxStruct121) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.aux_sym_9047 E w f) (a : κ) : derivationFinsetOptionDef X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [derivationFinsetOptionDef, h, AuxStruct121.row]

private theorem of_derivation_finset_lem_5 (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.finsetOptionDef_6 E Φ (fun x => v (e x)) w =
      aux_sym_219 (aux_sym_195 w) (fun f => derivationFinsetOptionDef X E Φ v w f ∘ e) := by
  unfold AuxStruct121.finsetOptionDef_6
  congr 1
  funext f
  unfold derivationFinsetOptionDef
  split_ifs <;> rfl

private theorem sum_lem_59 {K : Type} [Field K] (z : AuxStruct13 K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [sum_lem_4 z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_lem_585 z (ha k) (z.A.sub_mem (hm k) (hm' k)), aux_lem_432 z (hm k) (hm' k),
    aux_lem_585 z (hp k) (hq k), aux_lem_585 z (hp' k) (hq' k)]

end AuxNs6103

theorem aux_lem_30140 : AuxNs6041 := by
  intro aux_sym_7738 aux_sym_8360 bracket G G' hGG' aux_sym_8186 values aux_sym_4798 aux_sym_4871 aux_sym_4531 h_step_28606 X E Φ g n r c
    f₀ γ₀ b t Λ J h_step_14730 hΦ hb hn hsize aux_sym_9449 hinv aux_sym_5181 hlast h_step_3470 aux_sym_6395 hloc
  classical
  have hG : aux_sym_8606 G := hGG'.1
  obtain ⟨aux_sym_7039, hnon, -⟩ := aux_sym_7738
  have aux_sym_2965 : X.AuxNs32 g := h_step_14730.1
  have aux_sym_5190 : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, aux_sym_9536 (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    h_step_14730.2.2.2 x (aux_sym_10705 ((hG.aux_sym_117 _).le.trans (aux_sym_5190 k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, aux_sym_9536 (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (aux_lem_20275 X (hG.aux_sym_582 k g) (aux_sym_5190 k hk) h_step_14730) x hx).1 hx0
  have hR : X.AuxNs1374 g (G g) J := aux_lem_20275 X le_rfl (aux_sym_5190 0 (by norm_num)) h_step_14730
  have hD := aux_sym_4798 X g _ b aux_sym_2965 hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := aux_sym_2965.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have h_step_16393 : ∀ z x, aux_sym_9536 g X.y x → aux_sym_9536 (G g) X.y (b z x) := hD.2.1
  have h_step_22092 : ∀ f ∈ Φ, aux_sym_9536 g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (aux_lem_517 X.z X.isLocal (mem 1 (by norm_num) _ (h_step_16393 z f (h_step_22092 f hf)))
      (mem 0 (by norm_num) _ (h_step_22092 f hf)) (nz 0 (by norm_num) _ (h_step_22092 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.AuxNs670 g fun x : Fin r ⊕ Fin c => b (.inl x) := of_derivation_lem_94 X hb Sum.inl_injective
  have hu : X.AuxNs670 g fun a : Fin r => b (.inl (.inl a)) :=
    of_derivation_lem_94 X hb (Sum.inl_injective.comp Sum.inl_injective)
  have aux_sym_2010 := aux_sym_4871 X E Φ g _ b J hR hΦ hb
  have V₁ := aux_sym_4871 X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := aux_sym_4871 X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (aux_sym_6468 f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero aux_sym_9449 (nz 8 (by norm_num) _ (of_derivation_lem_283 hG aux_sym_8186 X aux_sym_2965 hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => h_step_16393 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => aux_sym_6468 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with h_step_20107
  have h_step_10144 : ∀ a a', aux_sym_9536 (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [h_step_20107, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (aux_sym_5181 (.inr a)) (aux_sym_5181 (.inr a'))]
    exact of_derivation_lem_11 hG aux_sym_8186 X aux_sym_2965 hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨h_step_16393 _ _ (hsize i).1, h_step_16393 _ _ (hsize i).2⟩)
      (fun i => ⟨h_step_16393 _ _ (hsize i).1, h_step_16393 _ _ (hsize i).2⟩)
  have hMdet : aux_sym_9536 (G^[11] g) X.y M.det := by
    have := (aux_sym_8186.2.1 (auxDef_4941 X aux_sym_2965) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.aux_sym_582 10 g)) h_step_10144
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have h_step_32373 : X.z.val M.det = (M.map X.z.val).det :=
    det_eq_of_matrix_lem_29 X.z M fun a a' => mem 10 (by norm_num) _ (h_step_10144 a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ aux_sym_9449) (h_step_32373 ▸ nz 11 (by norm_num) _ hMdet aux_sym_6395)
  have aux_sym_672 : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, aux_sym_6468 f γ (b x) = aux_sym_6468 f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ aux_sym_195 w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, aux_sym_195 w (t * X.z.val (γ k)) ≤ aux_sym_195 w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, h_step_30175, aux_sym_8683, h_step_38512⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← h_step_30175]
      simp [aux_sym_6468, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => aux_sym_195 w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, aux_sym_195 w (t * X.z.val (γ k)) ≤ aux_sym_195 w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero aux_sym_9449 (nz 0 (by norm_num) _ (h_step_38512 k₀).2.2.1 hk₀)
        ((aux_sym_195 w).eq_zero.1 (le_antisymm h ((aux_sym_195 w).nonneg _)))
    have h_step_40523 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, aux_sym_290, mul_zero])
    exact ⟨f, γ, h_step_30175, aux_sym_8683, fun k => ⟨(h_step_38512 k).1, (h_step_38512 k).2.1, mem 0 (by norm_num) _ (h_step_38512 k).2.2.1⟩,
      l, h_step_40523, nz 0 (by norm_num) _ (h_step_38512 l).2.2.1 h_step_40523, hρ, by rw [aux_sym_7039]; exact (h_step_38512 l).2.2.2, hle⟩
  have aux_sym_556 : ∀ w, aux_sym_5179 w (t * X.z.val (aux_sym_6468 f₀ γ₀ (b (.inr ())))) *
      X.finsetOptionDef_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        aux_decl_754 (aux_sym_195 w) N₁ * bound (-Λ) w ^ 1 * X.finsetOptionDef_6 E Φ b w := by
    intro w
    obtain ⟨f, γ, h_step_30175, -, h_step_38512, l, -, -, hρ, h_step_42846, hle⟩ := aux_sym_672 w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * derivationFinsetOptionDef X E Φ b w ⟨f k, (h_step_38512 k).1⟩ z =
        t * X.z.val (aux_sym_6468 f₀ γ₀ (b z)) := by
      intro z
      rw [← h_step_30175 z, aux_sym_6468, sum_lem_4 X.z _ _ fun k _ => X.z.A.mul_mem (h_step_38512 k).2.2 (hq z _ (h_step_38512 k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eq_of_derivation_finset_lem_2 X (h_step_38512 k).1 (h_step_38512 k).2.1,
        aux_lem_585 X.z (h_step_38512 k).2.2 (hq z _ (h_step_38512 k).1)]
      ring
    have h := sum_le_of_matrix_det_lem_3 (aux_sym_195 w) N₁
      (fun A c' l' => aux_sym_4531 Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (aux_sym_195 w) A c' l')
      (derivationFinsetOptionDef X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (h_step_38512 k).1⟩) _ _
      (aux_sym_2010.1 w).1 hρ hle h_step_42846 (fun a => (hsum (.inl a)).trans (by rw [aux_sym_5181 a, aux_sym_290, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.finsetOptionDef_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        aux_sym_219 (aux_sym_195 w) (fun α => derivationFinsetOptionDef X E Φ b w α ∘ Sum.inl) :=
      of_derivation_finset_lem_5 X E Φ b Sum.inl w
    rw [pow_one, ← aux_sym_7039, e₁]
    exact h
  have h_step_16877 : ∀ w, aux_sym_5179 w (t ^ c * (M.map X.z.val).det) *
      X.finsetOptionDef_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        aux_decl_754 (aux_sym_195 w) N₂ * bound (-Λ) w ^ c *
          X.finsetOptionDef_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, h_step_30175, aux_sym_8683, h_step_38512, l, h_step_40523, h_step_756, hρ, h_step_42846, hle⟩ := aux_sym_672 w
    have h_step_4685 : 0 < aux_sym_195 w (t * X.z.val (γ l)) := (aux_sym_195 w).pos hρ
    set R := derivationFinsetOptionDef X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with h_step_40938
    have h_step_48915 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => aux_lem_517 X.z X.isLocal (h_step_38512 k).2.2 (h_step_38512 l).2.2 h_step_756
    have h_step_53161 : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (h_step_48915 k).1,
        by rw [aux_lem_530 X.z X.z.A.one_mem (h_step_48915 k).1, aux_lem_319]⟩
    have aux_sym_514 : ∀ k, ¬ X.aux_sym_9047 E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.aux_sym_9047 E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [AuxStruct121.aux_sym_9047, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(h_step_48915 k).2]; field_simp
      have hg1 : aux_sym_195 (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right h_step_4685).1 h
      have hlt : aux_sym_195 (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [aux_sym_7039]; exact hne1)
      have h1 : aux_sym_195 (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(h_step_53161 k).2]; exact aux_eq_lem_6927 (hnon q) hlt
      have h_step_10306 : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, aux_sym_290, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((aux_sym_8683 k l).2.resolve_left h_step_10306), ?_, h_step_10306⟩
      intro q' hq' _
      cases hq'
      rw [← aux_sym_7039]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.aux_sym_9047 E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have h_step_49023 : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.aux_sym_9047 E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.aux_sym_9047 E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.aux_sym_9047 E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => aux_eq_zero_lem_658 f (fun k => γ k / γ l) χ k
    set e := auxDef_2839 (fun k => γ k / γ l) χ with h_step_43349
    set φ := auxDef_4756 f (fun k => γ k / γ l) χ with h_step_6776
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases h_step_49023 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases h_step_49023 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases h_step_49023 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (aux_sym_514 k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.aux_sym_9047 E w (φ k) := by
      intro k
      rcases h_step_49023 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(h_step_38512 k).1, (h_step_38512 k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(aux_sym_8683 k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(aux_sym_514 k hna).2.1, (aux_sym_514 k hna).2.2.1⟩
    have h_step_39651 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases h_step_49023 k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (h_step_48915 k).1
      · rw [((ex k).2.2 h).1]; exact (h_step_53161 k).1
    have h_step_43564 : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (h_step_38512 l).2.2 (h_step_39651 k)
    have h_step_32698 : ∀ k, aux_sym_195 w (t * X.z.val (γ l * e k)) ≤ aux_sym_195 w (t * X.z.val (γ l)) := by
      intro k
      rcases h_step_49023 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, aux_sym_290, mul_zero, map_zero]; exact h_step_4685.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ h_step_40523]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := aux_sym_514 k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ h_step_40523,
          aux_lem_530 X.z (h_step_38512 l).2.2 (h_step_38512 k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      eq_of_derivation_lem_238 f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have h_step_49497 : ∀ x, aux_sym_6468 f γ (b (.inl x)) = 0 := fun x => (h_step_30175 _).trans (aux_sym_5181 x)
    have h_step_50592 : ∀ k x, R ⟨f k, (h_step_38512 k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      eq_of_derivation_finset_lem_2 X (h_step_38512 k).1 (h_step_38512 k).2.1 x
    have h_step_27388 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      eq_of_derivation_finset_lem_2 X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_step_38512 k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (h_step_38512 k).1⟩ y) =
        t * X.z.val (aux_sym_6468 f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← eq_of_derivation_submodule_lem_3 h_step_30175 (hmem x y),
        sum_eq_of_derivation_lem_24 bracket f γ e φ h_step_40523 he _ _ (h_step_49497 x) (h_step_49497 y),
        sum_lem_59 X.z _ _ _ _ _ h_step_43564 (fun k => hq _ _ (h_step_38512 k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (h_step_38512 k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h_step_50592, h_step_50592, h_step_27388, h_step_27388]
      ring
    have h := matrix_det_le_lem_25 (aux_sym_195 w) N₂
      (fun A c' l' r' => h_step_28606 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (aux_sym_195 w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (h_step_38512 k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ h_step_32698 h_step_42846
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_step_3470 a x, aux_sym_290, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, eq_of_derivation_lem_778, h_step_3470 a x, neg_zero, aux_sym_290, mul_zero])⟩)
    have h_step_47478 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_step_38512 k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (h_step_38512 k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [h_step_47478, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.finsetOptionDef_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        aux_sym_219 (aux_sym_195 w) (fun α => R α ∘ Sum.inl) :=
      of_derivation_finset_lem_5 X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← aux_sym_7039, e₀]
    exact h
  have lin := aux_sym_8360 (fun w => X.finsetOptionDef_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.finsetOptionDef_6 E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 aux_sym_2010.2.1
    fun w => ⟨(V₁.1 w).1, (aux_sym_2010.1 w).1, aux_sym_556 w⟩
  have aux_sym_8406 := aux_sym_8360 (fun w => X.finsetOptionDef_6 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.finsetOptionDef_6 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, h_step_16877 w⟩
  simp only [Real.log_pow] at aux_sym_8406
  rw [← mul_finsum, ← mul_finsum] at aux_sym_8406
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.aux_sym_266 (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.aux_sym_266 (i := 1) h1 h1
    omega
  have h_step_7858 : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.aux_le_lem_6 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.aux_le_lem_6 (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.aux_sym_266 a₁ a₁
    have s₂ := hG.aux_sym_266 (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold AuxStruct121.aux_sym_10069
  push_cast at lin aux_sym_8406
  linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_66
