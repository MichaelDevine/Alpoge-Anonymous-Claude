import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe
import Proofs.MvPolynomial.MvpolyMatrixLinIndepLe
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank11
set_option autoImplicit false

namespace AuxNs6005.G
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 AuxNs3482.C Function
open aux_sym_10583.aux_sym_5787 (aux_lem_9777 aeval_iff_lem_7)
open aux_sym_10004.K (aux_sym_332 Top aux_sym_7508 AuxNs292)
open AuxNs5267.AuxNs5404 (aux_sym_7026 aeval_eval_eq_of_mvpoly_lem_7 coeff_aeval_eq_of_mvpoly_lem_6)
open AuxNs5267.aux_sym_22 (AuxNs283 eval_eq_of_mvpoly_lem_21)
attribute [local irreducible] aux_sym_8248
variable {M δ e n x r : ℕ} {p : Ideal (AuxStruct153 M aux_sym_7787)} {S : AuxNs4500.aux_sym_22.MvpolyEvalStruct (M := M) aux_decl_372 δ e n} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {z : Fin (M + 1) → Ω}

def V (S : AuxNs4500.aux_sym_22.MvpolyEvalStruct (M := M) aux_decl_372 δ e n) (x : ℕ) : Set (AuxStruct153 M aux_sym_7787) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, aux_sym_9112 (AuxNs283 S.g) δ x a → eval a P = 0}
def aux_sym_7783 (S : AuxNs4500.aux_sym_22.MvpolyEvalStruct (M := M) aux_decl_372 δ e n) (x r : ℕ) : Set (Ideal (AuxStruct153 M aux_sym_7787)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem aux_sym_7783.aux_sym_19 {x' : ℕ} (h : x ≤ x') : aux_sym_7783 S x' r ⊆ aux_sym_7783 S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem aux_lem_9827 : aux_sym_10004.K.AuxNs6552 (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem aux_iff_lem_877 {u : Fin r → Fin (M + 1)} : AuxNs292 (z ∘ u) ↔ ∀ P, rename u P ∈ aux_sym_407 aux_sym_7787 z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem aux_iff_lem_800 : aux_sym_407 aux_sym_7787 z ∈ aux_sym_7783 S x r ↔ aux_sym_7508 (V S x) z ∧ (r : ℕ∞) ≤ aux_sym_332 aux_sym_7787 z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (aux_sym_10004.K.aux_iff_lem_1351.1 (aux_iff_lem_877.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, aux_iff_lem_877.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : aux_sym_7783 S x (r + 1) = ∅) (m : aux_sym_407 aux_sym_7787 z ∈ aux_sym_7783 S x r) : Top (V S x) z := ⟨(aux_iff_lem_800.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (aux_iff_lem_800.2 ⟨o, by exact_mod_cast k⟩))) (aux_iff_lem_800.1 m).2⟩
theorem aux_sym_9569 {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := aux_decl_769 6 0 ((Le.aux_decl_256 (aux_le_lem_4708 _ _)).pow (.aux_sym_224 h
  ((((Le.mul Le.aux_sym_373 (Le.aux_decl_256 (aux_le_lem_4708 _ _))).aux_sym_224 h').add Le.aux_sym_373).pow ((Le.mul (a := 1024) (b := 1024) Le.aux_sym_373 Le.aux_sym_373).aux_sym_224 (by norm_num)))))
theorem aux_sym_4293 (l : M + 2 ≤ x) (h : aux_sym_7783 S x (r + 1) = ∅) : (aux_sym_7783 S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := aux_sym_10004.K.AuxNs76.aux_lem_28062 (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (aux_lem_9827 (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (aux_sym_9569 b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := aux_lem_9777 p m.1
  exact g L z (top h m)
theorem aux_decl_321 (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : AuxStruct153 M aux_sym_7787, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra aux_sym_7787 L] (w : Fin (M + 1) → L), aux_sym_7508 (V S x) w → aux_sym_7026 w ρ ≠ 0 → ∀ P ∈ aux_sym_407 aux_sym_7787 z, aux_sym_7026 w P = 0 := by
  obtain ⟨c, b, g⟩ := aux_sym_10004.K.AuxNs76.aux_lem_10923 (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) aux_lem_9827 t
  refine ⟨ρ, a.trans (aux_sym_9569 b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := aux_sym_7787)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := aux_sym_7787) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (poly_aeval_of_mvpoly_lem_13 w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem aeval_eq_zero_lem_35 {P : AuxStruct153 M aux_sym_7787} (h : aux_sym_7026 z P = 0) : aeval z P = 0 := by
  simpa [h] using (aeval_eval_eq_of_mvpoly_lem_7 (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (aux_sym_407 aux_sym_7787 z) := fun P m j =>
  let ⟨_, _, a, b⟩ := aux_decl_321 l t
  (coeff_aeval_eq_of_mvpoly_lem_6 P j).symm.trans (by rw [b Ω z t.1 (mt aeval_eq_zero_lem_35 a) P m, Polynomial.coeff_zero])

variable (A : AuxNs4500.aux_sym_22.MvpolyEvalStruct (M := M) aux_decl_372 δ e n)
theorem aux_sym_115 (l : e ≤ x) {a : AuxNs6005.auxDef_7064 M} (o : aux_sym_7508 (V A x) a) (h : AuxNs283 A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : aux_sym_7783 A x (r + 1) = ∅) (m : p ∈ aux_sym_7783 A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ aux_sym_7783 A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := aux_lem_9777 p m.1
  have t := top h (aux_sym_7783.aux_sym_19 (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (aux_sym_407 aux_sym_7787 z).comap (bind₁ A.g) = aux_sym_407 aux_sym_7787 (aux_sym_387 A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine aux_iff_lem_800.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (eval_eq_of_mvpoly_lem_21 _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (aux_iff_lem_800.1 m).2.trans (aux_sym_10004.K.aux_le_lem_6629 ?_)⟩
  obtain ⟨N, g, c⟩ := aux_sym_340.aux_lem_435 (I := aux_sym_407 aux_sym_7787 z) (F := A.g) fun a o => aux_sym_115 A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine aux_sym_10004.K.aux_sym_6566.2 (aux_sym_10583.aux_sym_5787.of_subalgebra_lem_16 _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (aux_sym_340.aux_le_lem_5747 O z i).trans ((pow_le_one_iff (by omega)).1 ((aux_sym_340.aux_sym_308 (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem aux_sym_3750 (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : aux_sym_7783 A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc aux_sym_7787 := fun a => (RatFunc.X : RatFunc aux_sym_7787) • (algebraMap aux_sym_7787 _ ∘ (A.u a).1)
  have ev : ∀ a {P : AuxStruct153 M aux_sym_7787} {d}, P.IsHomogeneous d → (P ∈ aux_sym_407 aux_sym_7787 (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [aeval_iff_lem_7, AuxNs.aeval_eq_lem_68 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := aux_sym_7783 A x 1) (f := fun a => aux_sym_407 aux_sym_7787 (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (aux_sym_9112.mono l' ((A.aux_sym_10448 a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, aux_iff_lem_877.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap aux_sym_7787 _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (aux_sym_4293 l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem aux_decl_214 (l : ℕ) : ∃ g : Fin (M + 1) → AuxStruct153 M aux_sym_7787, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ AuxNs283 g = (AuxNs283 A.g)^[l] ∧
    ∀ p : Ideal (AuxStruct153 M aux_sym_7787), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X aux_sym_7787 j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => eval_eq_of_mvpoly_lem_21 g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem aux_sym_376 (cut : AuxNs4361) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : aux_sym_7783 A x (r + 2 + 1) = ∅)
    (ne : (aux_sym_7783 A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : aux_sym_9860 M κ δ'), D.AuxNs149 (T 40 x) G := by
  have x1 := aux_le_lem_4708 40 x
  have aux_sym_10825 := hG.trans (aux_le_lem_4708 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ aux_sym_7783 A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ aux_sym_7783 A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : AuxNs6005.auxDef_7064 M, p ≤ aux_sym_407 aux_sym_7787 a → (AuxNs283 A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (aux_sym_7783.aux_sym_19 (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => aux_sym_115 A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (eval_eq_of_mvpoly_lem_21 A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, aux_sym_5270, aux_sym_5336, aux_sym_9551⟩ : ∃ p k, p ∈ aux_sym_7783 A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (aux_sym_7783.aux_sym_19 (aux_decl_769 3 9 (((Le.aux_decl_256 (by omega)).pow
      (Le.aux_decl_256 ((aux_decl_548 a).trans aux_sym_10825))).mul (Le.aux_decl_256 le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => aux_sym_7783.aux_sym_19 ((x1.trans aux_sym_10825).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (aux_sym_4293 (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := aux_sym_7783.aux_sym_19 (up _) st
  have m := aux_sym_7783.aux_sym_19 (x1.trans aux_sym_10825) st
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := aux_decl_214 A k
  obtain ⟨L, _, _, z, rfl, -⟩ := aux_lem_9777 p m.1
  have t := top h m
  have aux_sym_6987 : M + δ ^ k ≤ T 40 x := aux_decl_769 3 6 ((Le.aux_decl_256 (aux_sym_8093 6)).add ((Le.aux_decl_256 (aux_sym_8093 6)).pow (Le.aux_decl_256 aux_sym_5336)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg aux_sym_7787 (AuxStruct153 M aux_sym_7787 ⧸ aux_sym_407 aux_sym_7787 z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ aux_sym_7787 (aux_sym_407 aux_sym_7787 z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ aux_sym_407 aux_sym_7787 z, bind₁ g P ∈ aux_sym_407 aux_sym_7787 z := fun P a => ((aux_sym_8244 _).symm.trans aux_sym_9551).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow aux_sym_5270.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, aux_sym_6987, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, aux_sym_7167, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := aux_sym_10004.K.AuxNs76.aux_lem_14115 (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((aux_iff_lem_800.1 m).2.trans (aux_sym_10004.K.card_lem_15 z))
    refine cut aux_sym_7787 L _ _ (T 6 x) (z ∘ u) z ⟨aux_iff_lem_877.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 0)).add (Le.aux_decl_256 (aux_sym_8093 0))), fun i => ?_⟩ aux_sym_7787 a
      fun P w y => v P w (y.trans (aux_sym_2321 40 le_rfl))
    obtain ⟨χ, c1, c2, aux_sym_10146⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) aux_lem_9827 t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), aux_iff_lem_877.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (aux_sym_9569 b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← aux_sym_10146]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, aux_sym_9112.aux_sym_256⟩
    obtain ⟨p', p1, p2⟩ := aux_sym_22.aux_lem_14639 (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : AuxNs283 g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [aeval_iff_lem_7, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := aux_decl_321 (by omega) t
  obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, aux_decl_769 1 0 ((Le.aux_decl_256 (aux_sym_8093 0 aux_sym_7167)).add (Le.aux_decl_256 (aux_sym_8093 0 ((Finset.mem_range_succ_iff.1 aux_sym_7635).trans
    ((aux_decl_548 r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => aeval_eq_zero_lem_35 (aux_sym_1252 aux_sym_7787 a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans aux_sym_10825))) (fun s => w ((coeff_aeval_eq_of_mvpoly_lem_6 ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 aux_sym_4725
  show aux_sym_9112 (AuxNs283 g) _ G a
  rw [g2]
  exact (v'.mono (aux_le_lem_4708 9 G)).aux_decl_214 k

theorem aux_sym_27 (cut : AuxNs4361) : auxDef_12687 := fun G _ le M δ e n k₀ two l aux_sym_7269 A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (auxDef_268 G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := auxDef_268 G) (fun x => (aux_le_lem_4708 40 x).trans ((le _).trans (aux_le_lem_4708 12 _))) i
  have step : ∀ x r, k₀ ≤ x → aux_sym_7783 A x (r + 2 + 1) = ∅ → aux_sym_7783 A (auxDef_268 G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := aux_sym_376 A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → aux_sym_7783 A ((auxDef_268 G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := aux_lem_9777 p m.1
      have := Nat.cast_le.1 ((aux_iff_lem_800.1 m).2.trans (aux_sym_10004.K.card_lem_15 z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (auxDef_268 G)^[M] k₀ ≤ (auxDef_268 G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (aux_sym_3750 A (by omega) ((c.trans ((aux_le_lem_4708 9 _).trans aux_sym_7269)).trans n.le_succ) (this M 0 rfl)).not_ge ((aux_le_lem_5015 (by omega) c).trans aux_sym_7269)

end AuxNs6005.G
