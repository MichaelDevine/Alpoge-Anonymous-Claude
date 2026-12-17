import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.Z.AuxNs3119
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H aux_sym_4729.K
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
section
variable {b r r' r'' : ℕ} (B : aux_sym_6058 b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : aux_sym_7604 b G)
include B h h' g
theorem aux_decl_247 (c : Fin r') : aux_sym_7604 (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨h'⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).comp
  exact aux_lem_3209 B
theorem aux_decl_328 (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : aux_sym_7604 b G') (i j : Fin r'') :
    aux_sym_7604 (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨h'⟩
  have : aux_sym_2733 (aux_sym_4813 B) r'' 0 := ⟨h''⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g').comp
  exact aux_lem_3209 B
theorem aux_lem_570 {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : aux_sym_7604 b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    auxDef_1846 complexDef_579 (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_4813 B) r' 0 := ⟨h'⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g).aux_sym_3836.comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 B) g').aux_sym_3836.comp
  exact aux_lem_3209 B
end
variable {κ : Type} {x y z : κ → ℂ} {D : AuxStruct54} {C : D.AuxNs171} {b M a : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ}
theorem aux_sym_283 : aux_sym_5591 x z → aux_sym_5591 y z → aux_sym_5591 x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem aux_sym_297 (x : κ → ℂ) : aux_sym_5591 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem aux_decl_266 (h : aux_sym_5591 x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem aux_sym_2030 {c : κ} (n : x c ≠ 0) : aux_sym_5591 x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem aux_decl_233 (h : aux_sym_5591 x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← aux_decl_266 h, e, div_one]⟩
theorem aux_sym_5343 (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D 1 y = y := by simp [aux_sym_192]
theorem aux_eq_lem_16216 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_192 D (aux_sym_5088 γ) y = aux_sym_47 γ y := congrFun (aux_sym_122.aux_eq_lem_9447 γ) y
variable (l : AuxNs591 C b M 𝒜)
include l
theorem aux_sym_2187 : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem aux_sym_6713 : aux_sym_7604 b (aux_decl_598 C M 3 1) := l.lv.2 ▸ l.aux_sym_3724.1 0
theorem up {v u} (h : aux_decl_598 C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : aux_sym_5591 (C.θ M p) v) : aux_sym_5591 (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [aux_sym_5343] at t
  exact aux_sym_283 (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (aux_sym_2187 l)).1.sep _ m _ n).1 (aux_sym_283 e s)).imp fun _ =>
    And.imp_left fun k => aux_sym_2902.aux_sym_10111 (aux_sym_2187 l) k)) (aux_sym_283 (aux_sym_297 _) t)
theorem aux_sym_638 (B : aux_sym_6058 b) {M' α} (s : C.r M' ≤ b) (g : aux_sym_7604 b (aux_decl_598 C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    aux_sym_9152 ℂ (A 7 b) (aux_sym_138 (C.θ 3) c p) (aux_sym_138 (C.θ M') j (aux_sym_192 D α p) i) := by
  have := l.sz.1
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  refine aux_lem_11134 ((AuxNs366.aux_lem_6471 (Fin (C.r 3) → ℂ) ℂ _ (aux_lem_12693 B (aux_le_lem_2368 1 b)) (le_trans (by simp [aux_decl_368, AuxNs165.ι]; omega) (aux_le_lem_2368 1 b)) (P.aux_sym_105 (aux_lem_12693 B (aux_le_lem_2368 1 b)) (k := 1))
    _ (aux_decl_328 B (by omega) (by omega) (aux_sym_6713 l) s g i j) () _ _ ⟨_, _, ⟨p, m, aux_sym_297 _, (aux_sym_5343 p).symm ▸ aux_sym_2030 n⟩, ⟨p, m, aux_sym_297 _, aux_sym_297 _⟩, fun z => by simp [aux_sym_138, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => aux_sym_138 (C.θ M') j (aux_sym_192 D α (aux_sym_47 γ p)) i).mono ?_)).1 ((aux_eq_lem_9196 2 1 b).trans_le (aux_le_lem_6523 (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (aux_sym_283 (aux_sym_2030 n) (up l k o e))
  refine ⟨γ, (aux_decl_266 e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem aux_sym_2405 : auxDef_11346 := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨aux_lem_16257 ?_ (aux_le_lem_6523 (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => aux_sym_638 l B (by omega) (l.aux_sym_3724.1 j.1) m n _ _⟩⟩
  · convert aux_decl_247 B (by omega) (by omega) (aux_sym_6713 l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, aux_sym_297 _, (aux_sym_5343 p).symm ▸ aux_sym_2030 n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, aux_decl_233 (aux_sym_5343 p ▸ t) e⟩⟩
  · have := aux_sym_638 l B (by omega) (l.aux_sym_3724.2 1 (one_mem _)) m n i c₀
    rwa [aux_eq_lem_16216, aux_sym_122.aux_sym_324] at this
theorem aux_sym_734 (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (aux_sym_6212 ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem aux_sym_5789 (fr : complexDef_82) : auxDef_9714 := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (aux_sym_2187 l)
  obtain ⟨j, aux_sym_3336⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, aux_sym_4537⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => aux_sym_3336 (by simpa [e] using aux_sym_4537 j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (aux_sym_4537 i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => AuxNs366.aux_decl_395 _ (fun O _ => ¬ ∃ u v w, aux_decl_598 C M 3 1 (v, u) ∧ aux_decl_598 C M M (aux_sym_5088 γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (aux_lem_12693 B (aux_le_lem_2368 1 b)) (aux_lem_570 B (by omega) (by omega) (aux_sym_6713 l) (l.aux_sym_3724.2 γ t) c₀ c T)
    (fun n => ?_) p q ((aux_le_lem_6523 (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, aux_sym_2030 n, (aux_sym_5343 x).symm ▸ aux_sym_2030 c0⟩, ⟨x, m, aux_sym_2030 n, (aux_eq_lem_16216 γ x).symm ▸ aux_sym_2030 n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := aux_sym_734 N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, aux_sym_3055, u1, aux_sym_8753, aux_sym_10939, z⟩ => ?_⟩
  rw [aux_eq_lem_16216] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := aux_decl_233 e v1
  obtain ⟨n', rfl⟩ := aux_decl_233 e' aux_sym_3055
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => aux_sym_10939 (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← aux_decl_266 g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aux_sym_8753 d)))
end aux_sym_4729.Z.AuxNs3119
