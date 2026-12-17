import Proofs.Matrix.MatrixComplexCard
import Proofs.Matrix.MatrixComplexFinset9
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly99
import Proofs.Matrix.MatrixLinearMapRingHomNonempty
import Proofs.IntermediateField.IntermediateFieldMatrixTraceIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs2366
open aux_sym_6671 Matrix Finset AuxNs924 K K.P Module IntermediateField
open aux_sym_6671.Lie (aux_sym_3590)
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_6671.LT.M (AuxStruct41)

section
variable {s : K.Sc} {i j : ℕ} {x y : ℂ}
theorem up (h : aux_sym_1701 (s.aux_sym_326 i) x) (l : i ≤ j := by omega) : aux_sym_1701 (s.aux_sym_326 j) x := aux_sym_8505 h (s.up l)
theorem aux_sym_255 (h : aux_sym_1701 (s.aux_sym_326 j) x) (h' : aux_sym_1701 (s.aux_sym_326 j) y) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (x * y) := aux_sym_8505 (aux_lem_24486 h h' (aux_sym_105 (s.aux_sym_8675 j))) (s.aux_sym_212 j 4)
theorem aux_sym_68 (h : aux_sym_1701 (s.aux_sym_326 j) x) (h' : aux_sym_1701 (s.aux_sym_326 j) y) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (x + y) := aux_sym_8505 (aux_lem_16060 h h' (aux_sym_105 (s.aux_sym_8675 j))) (s.aux_sym_212 j 4)
theorem aux_sym_10448 {ι : Type} {t : Finset ι} {f : ι → ℂ} (c : #t ≤ s.aux_sym_326 j) (h : ∀ a ∈ t, aux_sym_1701 (s.aux_sym_326 j) (f a)) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (∑ a ∈ t, f a) :=
  aux_sym_8505 (sum_mem_of_card_lem_2 c h) (s.aux_sym_212 j 4)
theorem aux_sym_5578 {c : ℤ} (h : |c| ≤ s.aux_sym_326 j) : aux_sym_1701 (s.aux_sym_326 j) (c : ℂ) := aux_lem_17504 h (aux_sym_105 (s.aux_sym_8675 j))
theorem aux_sym_6 {c : ℕ} (h : c ≤ s.aux_sym_326 j) : aux_sym_1701 (s.aux_sym_326 j) (c : ℂ) := Int.cast_natCast (R := ℂ) c ▸ aux_sym_5578 (by simpa using h)
theorem aux_sym_9003 : aux_sym_1701 (s.aux_sym_326 j) (1 : ℂ) := Nat.cast_one (R := ℂ) ▸ aux_sym_6 (aux_sym_105 (s.aux_sym_8675 j))
theorem aux_sym_543 : aux_sym_1701 (s.aux_sym_326 j) (0 : ℂ) := aux_sym_738 (aux_sym_105 (s.aux_sym_8675 j))
theorem aux_sym_6682 (h : aux_sym_1701 (s.aux_sym_326 j) x) (h' : aux_sym_1701 (s.aux_sym_326 j) y) : aux_sym_1701 (s.aux_sym_326 (j + 2)) (x - y) := by
  simpa [sub_eq_add_neg] using aux_sym_68 (up h) (aux_sym_255 (aux_sym_5578 (c := -1) (by simpa using aux_sym_105 (s.aux_sym_8675 j) (k := 1))) h')
theorem aux_sym_212 {R : ℕ} (h : aux_sym_1701 R x) : aux_sym_1701 R (star x) := aux_sym_2284 (starRingEnd ℂ) h
theorem aux_sym_9765 {n : ℕ} (h : aux_sym_1701 (s.aux_sym_326 j) x) (c : n ≤ s.aux_sym_326 j) : aux_sym_1701 (s.aux_sym_326 (j + 1)) (x ^ n) := by
  simpa using aux_sym_8505 (prod_lem_103 (s := range n) (f := fun _ => x) ((card_range n).trans_le c) fun _ _ => h) (s.aux_sym_212 j 4)
end
variable {F G : Sc} {R : ℕ} {E : aux_sym_6424}
theorem fin (h : aux_sym_10637 F G) (b : aux_sym_6058 R) (j : ℕ) (l : j ≤ 99 := by omega) : (aux_sym_6872 h.1 b).aux_sym_326 j ≤ G R := ((aux_sym_6872 h.1 b).up l).trans (h.2 R)
theorem aux_decl_362 (g : AuxStruct114 F) (R : ℕ) : A 1 R ≤ F R := aux_sym_4136 g (j := 1) (n := 1) (by omega) R
theorem AuxNs367.up {R' : ℕ} (h : AuxNs367 R E) (l : R ≤ R') : AuxNs367 R' E := h.trans (adjoin.mono _ _ _ fun _ a => ⟨a.1, aux_sym_8505 a.2 l⟩)

theorem gen (b : aux_sym_6058 R) (h : AuxNs367 R E) : ∃ ζ, aux_sym_1701 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧ adjoin ℚ {ζ} = E ∧ FiniteDimensional ℚ E ∧
    finrank ℚ E ≤ A 1 R := by
  obtain ⟨-, -, ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, -, aux_sym_6603⟩ := AuxNs4807.aux_lem_2981 AuxNs6209.aux_sym_1298 R {z ∈ E | aux_sym_1701 R z} b fun _ => And.right
  rw [show adjoin ℚ {z ∈ E | aux_sym_1701 R z} = E from le_antisymm (adjoin_le_iff.2 fun _ => And.left) h] at aux_sym_2634 aux_sym_6603
  have : FiniteDimensional ℚ E := aux_sym_2634 ▸ adjoin.finiteDimensional aux_sym_619.tower_top
  have := NumberField.of_module_finite ℚ E
  exact ⟨ζ, aux_sym_7014, aux_sym_619, aux_sym_2634, inferInstance, aux_sym_6603.1⟩
theorem finrank_eq_lem_54 [FiniteDimensional ℚ E] (β : Basis (Fin (finrank ℚ E)) ℚ E) : ∃ K : AuxStruct41 E, K.d = finrank ℚ E ∧ ∀ k, ∃ j, K.a k = β j := by
  choose s hs using fun φ : E →ₐ[ℚ] ℂ =>
    (aux_sym_9078.F.aux_lem_3728 E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 φ.toRingHom
  replace hs : ∀ φ (x : E), s φ x = φ x := hs
  let o := Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)
  have tr : ∀ x : E, ∑ t, s (o.symm t) x = (Algebra.trace ℚ E x : ℚ) := fun x => by
    simp only [hs]
    exact (o.symm.sum_comp fun φ => φ x).trans (trace_eq_sum_embeddings ℂ).symm
  refine ⟨⟨_, fun t => s (o.symm t), fun k => β k, fun k => β.traceDual k, fun k => ⟨(β k).2, (β.traceDual k).2⟩, fun σ =>
    ⟨o (σ.toRingHom.toRatAlgHom.comp E.val), fun x m => ?_⟩, fun x m => ⟨_, tr ⟨x, m⟩⟩, fun k l => ?_⟩, rfl, fun k => ⟨k, rfl⟩⟩
  · rw [o.symm_apply_apply]; exact (hs (σ.toRingHom.toRatAlgHom.comp E.val) ⟨x, m⟩).symm
  · simp only [← map_mul]
    refine (tr (β.traceDual k * β l)).trans ?_
    rw [β.trace_traceDual_mul]
    simp [apply_ite, eq_comm]
theorem sum_le_lem_282 {X : ℕ} (K : AuxStruct41 E) (d : K.d ≤ X) (a : aux_sym_8288 X K.a) (b : aux_sym_8288 X K.b) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (ε : Fin K.d → ℝ)
    (e : ∀ t, |ε t| = 1) : ∃ q : Fin K.d → ℤ, (∀ k, |q k| ≤ (aux_sym_9569 (aux_sym_9569 X) : ℕ)) ∧ ∀ t, 0 < ε t * (K.s t (∑ k, q k * K.a k)).re := by
  obtain ⟨c, h⟩ := K.sum_eq_lem_298 re ε
  have aux_sym_10648 : ∀ t z, aux_sym_1701 X z → ‖K.s t z‖ ≤ X + 1 := fun t z u => (AuxNs6209.aux_sym_1298 X _ (aux_sym_2284 (K.s t).toRingHom u)).1
  have dX : (K.d : ℝ) ≤ X := Nat.cast_le.2 d
  have aux_sym_2679 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have sl : ∀ f : Fin K.d → ℝ, (∀ k, f k ≤ X + 1) → ∑ k, f k ≤ X * (X + 1) := fun f u =>
    (sum_le_card_nsmul _ _ _ fun k _ => u k).trans (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  have aux_sym_3044 : ∀ k, |c k| ≤ X * (X + 1) := fun k => by
    have : (c k : ℂ) = ∑ t, K.s t (K.b k) * ε t := by
      simp only [← h, mul_sum, mul_left_comm _ (c _ : ℂ)]
      rw [sum_comm]
      simp [← mul_sum, K.du]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    exact (norm_sum_le _ _).trans (sl _ fun t => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, mul_one]; exact aux_sym_10648 t _ (b k))
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = X * (X + 1) + 1 := ⟨_, rfl⟩
  have aux_sym_3759 : 0 < N := by rw [hN]; positivity
  refine ⟨fun k => round (N * c k), fun k => ?_, fun t => ?_⟩
  · have u : N ≤ aux_sym_9569 X := le_trans (by rw [hN]; push_cast; nlinarith) (Nat.cast_le.2 (aux_le_lem_4 X))
    have v : ((aux_sym_9569 X : ℝ) + 2) * (aux_sym_9569 X + 2) ≤ aux_sym_9569 (aux_sym_9569 X) := by exact_mod_cast aux_le_lem_4 (aux_sym_9569 X)
    have w := abs_sub_abs_le_abs_sub (round (N * c k) : ℝ) (N * c k)
    rw [abs_sub_comm, abs_mul, abs_of_pos aux_sym_3759] at w
    have := abs_sub_round (N * c k)
    have := mul_le_mul u ((aux_sym_3044 k).trans (by linarith : _ ≤ (aux_sym_9569 X : ℝ))) (abs_nonneg _) (by positivity)
    refine (Int.cast_le (R := ℝ)).1 ?_
    push_cast
    nlinarith
  · have u : (K.s t (∑ k, (round (N * c k) : ℤ) * K.a k)).re = N * ε t - ∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re := by
      have := congrArg Complex.re (h t)
      simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      simp [← this, mul_sum, sub_mul, mul_assoc]
    have v : |∑ k, (N * c k - round (N * c k)) * (K.s t (K.a k)).re| ≤ X * (X + 1) := (abs_sum_le_sum_abs _ _).trans (sl _ fun k => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
        ((Complex.abs_re_le_norm _).trans (aux_sym_10648 t _ (a k))))
    rw [u]
    obtain ⟨v1, v2⟩ := abs_le.1 v
    rcases eq_or_eq_neg_of_abs_eq (e t) with q | q <;> rw [q] <;> linarith

section
variable (g : AuxStruct114 F) (lin : aux_sym_556 F) (b : aux_sym_6058 R) {j : ℕ} (h : AuxNs367 ((aux_sym_6872 g b).aux_sym_326 j) E)
include lin h
theorem aux_sym_6199 : ∃ K : AuxStruct41 E, K.d ≤ (aux_sym_6872 g b).aux_sym_326 (j + 3) ∧ aux_sym_8288 ((aux_sym_6872 g b).aux_sym_326 (j + 3)) K.a ∧ aux_sym_8288 ((aux_sym_6872 g b).aux_sym_326 (j + 3)) K.b := by
  classical
  obtain ⟨ζ, aux_sym_7014, aux_sym_619, rfl, _, aux_sym_6603⟩ := gen ((aux_sym_6872 g b).aux_sym_8675 j) h
  have l : A 1 ((aux_sym_6872 g b).aux_sym_326 j) ≤ (aux_sym_6872 g b).aux_sym_326 (j + 1) := (aux_decl_362 g _).trans ((aux_sym_6872 g b).aux_decl_289 j).ge
  let p := adjoin.powerBasis (K := ℚ) aux_sym_619.tower_top
  obtain ⟨K, d, a⟩ := finrank_eq_lem_54 (p.basis.reindex (finCongr p.finrank.symm))
  replace d := d.le.trans (aux_sym_6603.trans l)
  replace a : aux_sym_8288 ((aux_sym_6872 g b).aux_sym_326 (j + 2)) K.a := fun k => by
    obtain ⟨i, e⟩ := a k
    rw [e, Basis.reindex_apply, p.basis_eq_pow]
    exact (congrArg _ (IntermediateField.coe_pow _ _ _)).mpr (aux_sym_9765 (aux_sym_8505 aux_sym_7014 l) (i.2.le.trans (aux_sym_6603.trans l)))
  refine ⟨K, d.trans (aux_sym_6872 g b).up, fun k => up (a k), fun k => ?_⟩
  obtain ⟨y, aux_sym_2778, y2, -⟩ := ((lin _ _ _ (of fun l t => K.s t (K.a l)) (fun l => if l = k then 1 else 0) ⊤ ((aux_sym_6872 g b).aux_sym_8675 (j + 2))
    ((Fintype.card_fin _).trans_le (d.trans (aux_sym_6872 g b).up)) (fun l t => aux_sym_2284 (K.s t).toRingHom (a l))
    fun l => by dsimp only; split_ifs; exacts [aux_sym_9003, aux_sym_543]).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 (fun t => K.s t (K.b k))
    (funext fun l => K.symm.du l k)
  have e : ∑ l, (∑ u, K.s u (K.a l) * y u) * K.s k (K.b l) = y k := K.symm.aux_sym_378 y k
  replace aux_sym_2778 : ∀ l, ∑ u, K.s u (K.a l) * y u = if l = k then 1 else 0 := congrFun aux_sym_2778
  simp only [aux_sym_2778, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at e
  exact ((aux_sym_6872 g b).aux_decl_289 (j + 2)).symm ▸ aux_sym_7484 (K.s k).toRingHom (e.symm ▸ y2 k :)
theorem aux_sym_6061 (K : AuxStruct41 E) (w : Fin K.d → ℝ) (re : ∀ t, ∀ x ∈ E, (K.s t x).im = 0) (n : ∀ t, w t ≠ 0) :
    ∃ x ∈ E, aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 (j + 6)) x ∧ ∀ t, 0 < w t * (K.s t x).re := by
  obtain ⟨K', d, a, a'⟩ := aux_sym_6199 g lin b h
  choose c hc using fun t => K.aux_sym_5928 (K'.s t)
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := sum_le_lem_282 K' d a a' (fun t x m => hc t x m ▸ re _ x m) (fun t => w (c t) / |w (c t)|) fun t => by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (n _))]
  have m : ∑ k, q k * K'.a k ∈ E := sum_mem fun k _ => mul_mem (intCast_mem E _) (K'.mem k).1
  refine ⟨_, m, aux_sym_10448 (by simpa using d.trans (aux_sym_6872 g b).up) fun k _ => aux_sym_255 (aux_sym_5578 ((aux_sym_1323 k).trans (Int.ofNat_le.2 ((aux_sym_6872 g b).aux_sym_212 _ 2))))
    (up (a k)), fun t => ?_⟩
  obtain ⟨u, e⟩ := K'.aux_sym_5928 (K.s t)
  obtain rfl : t = c u := AuxStruct41.aux_sym_1952 fun x v => (e x v).trans (hc u x v)
  have := aux_sym_1492 u
  rwa [hc u _ m, div_mul_eq_mul_div, div_pos_iff_of_pos_right (abs_pos.2 (n _))] at this
variable (cm : aux_sym_3590 E)
include cm
theorem aux_sym_1168 (E' : aux_sym_6424) (e : ∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) : AuxNs367 ((aux_sym_6872 g b).aux_sym_326 (j + 4)) E' := fun x m => by
  obtain ⟨K, -, a, -⟩ := aux_sym_6199 g lin b h
  obtain ⟨q, -, u⟩ := K.exp ((e x).1 m).1
  have : x = ∑ k, (q k / 2 : ℚ) * (K.a k + star (K.a k)) := by
    have v := congrArg star u
    rw [((e x).1 m).2] at v
    simp only [star_sum, star_mul', star_ratCast] at v
    simp only [Rat.cast_div, Rat.cast_ofNat, div_mul_eq_mul_div, ← sum_div, mul_add, sum_add_distrib, u, v]
    ring
  rw [this]
  exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _ ⟨(e _).2 ⟨add_mem (K.mem k).1
    (LT.A.aux_lem_4229 cm (K.mem k).1), by rw [star_add, star_star, add_comm]⟩, aux_sym_68 (a k) (aux_sym_212 (a k))⟩)
theorem aux_sym_734 : ∃ θ ∈ E, aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 (j + 7)) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : aux_sym_5908, σ θ = ρ θ → LT.A.aux_sym_360 E σ ρ) ∧
    ∃ T : Finset aux_sym_5908, #T ≤ (aux_sym_6872 g b).aux_sym_326 (j + 7) ∧ (∀ ρ : aux_sym_5908, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  classical
  have := cm.1
  obtain ⟨E', -, e⟩ := LT.M.intermediate_field_complex_iff_lem E
  have h' := aux_sym_1168 g lin b h cm E' e
  obtain ⟨K, d, -⟩ := aux_sym_6199 g lin b h'
  obtain ⟨θ, aux_sym_7014, aux_sym_619, aux_sym_2634, -⟩ := gen ((aux_sym_6872 g b).aux_sym_8675 _) h'
  have m : θ ∈ E' := aux_sym_2634 ▸ mem_adjoin_simple_self ℚ θ
  have k : ∀ σ ρ : aux_sym_5908, σ θ = ρ θ → ∀ x ∈ E', σ x = ρ x := fun σ ρ u => (aux_sym_2634.ge.trans (adjoin_simple_le_iff.2 u) :
    E' ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q => (map_ratCast σ q).trans (map_ratCast ρ q).symm)
  refine ⟨θ, ((e θ).1 m).1, up (aux_sym_8505 aux_sym_7014 ((aux_decl_362 g _).trans ((aux_sym_6872 g b).aux_decl_289 _).ge)), aux_sym_619, ((e θ).1 m).2,
    fun σ ρ u x v w => k σ ρ u x ((e x).2 ⟨v, w⟩), univ.image K.s, card_image_le.trans (by simpa using d),
    fun ρ => (K.aux_sym_5928 ρ).elim fun t u => ⟨_, mem_image_of_mem _ (mem_univ t), (u θ m).symm⟩, fun σ u ρ v w => ?_⟩
  obtain ⟨⟨t, -, rfl⟩, t', -, rfl⟩ := And.intro (mem_image.1 u) (mem_image.1 v)
  exact congrArg _ (AuxStruct41.aux_sym_1952 (k _ _ w))
theorem aux_sym_168 : ∃ α ∈ E, aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 (j + 9)) α ∧ star α = -α ∧ ∀ σ τ : aux_sym_5908, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  classical
  obtain ⟨K, d, a, -⟩ := aux_sym_6199 g lin b h
  obtain ⟨θ, h_step_28617, h_step_41897, -, h_step_18029, h_step_46379, -⟩ := aux_sym_734 g lin b h cm
  have aux_sym_10448 := fun x => LT.A.aux_lem_4229 cm (a := x)
  obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ ≠ 0, δ ∈ E ∧ star δ = -δ ∧ aux_sym_1701 ((aux_sym_6872 g b).aux_sym_326 (j + 5)) δ := by
    obtain ⟨x, m, n⟩ := cm.2.1
    obtain ⟨q, -, rfl⟩ := K.exp m
    obtain ⟨k, u⟩ := not_forall.1 fun u : ∀ k, K.a k - star (K.a k) = 0 => n (Complex.conj_eq_iff_im.1 (show star _ = _ by
      simp only [star_sum, star_mul', star_ratCast, ← sub_eq_zero.1 (u _)]))
    exact ⟨_, u, sub_mem (K.mem k).1 (aux_sym_10448 _ (K.mem k).1), by simp, aux_sym_6682 (a k) (aux_sym_212 (a k))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (K.d * K.d + 1)).image (Nat.cast : ℕ → ℂ))
    (s := univ.image fun p : Fin K.d × Fin K.d => (K.s p.1 δ * K.s p.1 θ - K.s p.2 δ * K.s p.2 θ) / (K.s p.2 δ - K.s p.1 δ))
    (card_image_le.trans_lt (by simp [card_image_of_injective _ Nat.cast_injective]))
  obtain ⟨N, n, rfl⟩ := mem_image.1 u
  refine ⟨δ * (θ + N), mul_mem d1 (add_mem h_step_28617 (_root_.natCast_mem E N)), aux_sym_255 (up d3) (aux_sym_68 h_step_41897 (aux_sym_6 ((Nat.lt_succ_iff.1 (mem_range.1 n)).trans
    ((aux_sym_351 d d).trans (((aux_sym_6872 g b).aux_sym_212 _ 1).trans (aux_sym_6872 g b).up))))), by simp [d2, h_step_18029], fun σ τ e x m => ?_⟩
  simp only [map_mul, map_add, map_natCast] at e
  have e1 : τ δ = σ δ := by_contra fun z => by
    obtain ⟨⟨t, p⟩, t', p'⟩ := And.intro (K.aux_sym_5928 σ) (K.aux_sym_5928 τ)
    refine v (mem_image.2 ⟨(t, t'), mem_univ _, ?_⟩)
    rw [← p δ d1, ← p θ h_step_28617, ← p' δ d1, ← p' θ h_step_28617, div_eq_iff (sub_ne_zero.2 z)]
    linear_combination e
  have z := (map_ne_zero σ).2 d0
  have p := h_step_46379 σ τ (add_right_cancel (mul_left_cancel₀ z (e1 ▸ e)))
  have p1 := p _ (add_mem m (aux_sym_10448 x m)) (by rw [star_add, star_star, add_comm])
  have p2 := p _ (mul_mem d1 (sub_mem m (aux_sym_10448 x m))) (by rw [star_mul', star_sub, star_star, d2]; ring)
  simp only [map_mul, map_add, map_sub, e1] at p1 p2
  linear_combination (p1 + mul_left_cancel₀ z p2) / 2
end

theorem aux_lem_15373 (h : aux_sym_10637 F G) (lin : aux_sym_556 F) : auxDef_10206 G := fun R E b u => by
  obtain ⟨-, -, -, -, f, d⟩ := gen b u
  replace u : AuxNs367 ((aux_sym_6872 h.1 b).aux_sym_326 0) E := u
  refine ⟨f, d.trans ((aux_decl_362 h.1 R).trans (fin h b 1)), (aux_sym_6199 h.1 lin b u).imp fun K k => ⟨k.1.trans (fin h b _), fun i => aux_sym_8505 (k.2.1 i) (fin h b _),
    fun i => aux_sym_8505 (k.2.2 i) (fin h b _)⟩, fun K w p q => (aux_sym_6061 h.1 lin b u K w p q).imp fun x k => ⟨k.1, aux_sym_8505 k.2.1 (fin h b _), k.2.2⟩,
    fun cm => ⟨fun E' e => AuxNs367.up (aux_sym_1168 h.1 lin b u cm E' e) (fin h b _), (aux_sym_168 h.1 lin b u cm).imp fun x k => ⟨k.1, aux_sym_8505 k.2.1 (fin h b _), k.2.2⟩,
      (aux_sym_734 h.1 lin b u cm).imp fun x ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, T, aux_sym_7150, aux_sym_9378⟩ => ⟨aux_sym_5336, aux_sym_8505 aux_sym_5555 (fin h b _), aux_sym_3657, aux_sym_9236, aux_sym_4183, T, aux_sym_7150.trans (fin h b _), aux_sym_9378⟩⟩⟩

theorem aux_sym_7444 : auxDef_1194 := fun R E K ι _ _ b u v => by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    ⟨fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩, fun p j => ?_, fun j p => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.aux_sym_1904] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
  · rw [of_apply]; split_ifs; exacts [u _, aux_sym_738 (aux_sym_105 b)]
  · rw [of_apply]; split_ifs; exacts [v _, aux_sym_738 (aux_sym_105 b)]
end aux_sym_4729.aux_sym_5021.AuxNs2366
