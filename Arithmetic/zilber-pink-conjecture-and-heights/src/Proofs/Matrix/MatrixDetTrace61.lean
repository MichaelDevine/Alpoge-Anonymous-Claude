import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.Matrix.MatrixTraceSubmoduleLe5
import Proofs.Matrix.MatrixRingHomComplexIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs3076
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_3620 (aux_sym_6058 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem aux_lem_7544 (h : aux_sym_4554 B q) : aux_sym_4554 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem prod_of_finset_lem_4 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, aux_sym_4554 B (f i)) : aux_sym_4554 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact aux_lem_19297 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : aux_sym_6058 R) (l : Fintype.card κ ≤ R) (h : AuxNs643 j R M)
include g l h
theorem det_lem_50 : aux_sym_3383 (j + 5) R M.det := by
  rw [det_apply]
  refine aux_sym_3383.aux_sym_39 g (Fintype.card_perm (α := κ) ▸ (Le.aux_decl_256 l).aux_lem_357) fun σ => ?_
  have : aux_sym_3383 (j + 2) R (∏ i, M (σ i) i) := ⟨_, prod_of_finset_lem_4 _ fun i => (h _ i).aux_sym_249 g, Le.pow (fun _ => le_rfl) (.aux_decl_256 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.aux_sym_191
theorem aux_lem_736 : AuxNs643 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine AuxNs643.smul ((det_lem_50 g l h).imp fun _ a => ⟨aux_lem_7544 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_lem_50 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [aux_sym_3383.aux_sym_62, aux_sym_3383.aux_lem_591 False aux_sym_3383.aux_sym_62, h u v]
end
theorem aux_sym_378 : aux_sym_556 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := aux_decl_248 A
  have m : ∀ j, AuxNs643 j R (A.submatrix id f) := fun j x y => .aux_decl_256 (h _ _) le_rfl
  have t : ∀ j, AuxNs643 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => aux_sym_3383.aux_sym_302 (k := 0) g (AuxNs643.mul g (l.trans lb) (AuxNs643.mul g (l.trans lb) (fun x y => AuxNs643.aux_sym_62 x (f y))
    (aux_lem_736 g (l.trans lb) (AuxNs643.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem aux_lem_22365 {n R' : ℕ} {L : MatrixSumStruct n} (s : aux_sym_270 L R') (g : aux_sym_6058 R) (l : R' ≤ R) {v : aux_sym_3583 n ℚ} (h : ∀ i, aux_sym_3383 j R (v i)) :
    AuxNs643 (j + 4) R (ad L ℚ v) := AuxNs643.aux_sym_39 g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => AuxNs643.smul (h i) fun x y =>
  .aux_decl_256 (aux_lem_20228 ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem aux_sym_3763 (lin : aux_sym_556) {a : Type} [Fintype a] {n k : ℕ} (g : aux_sym_6058 R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, aux_sym_4554 (E k R) (A x y)) : ∃ π : aux_sym_5046 n ℚ, AuxNs643 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : aux_sym_3583 n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (aux_sym_3620.aux_sym_8093 k l)) h
  refine ⟨1 - G * A, AuxNs643.aux_sym_62.aux_sym_60 (AuxNs643.mul (j := 0) (g.E _) (aux_sym_3620.up la k.le_succ) (fun x y => .aux_decl_256 (p x y) le_rfl) fun x y =>
    .aux_decl_256 (h x y) (aux_sym_3620.aux_le_lem_9176 k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : aux_sym_5046 n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem aux_sym_5615 : aux_decl_692 := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => aux_decl_503 g (b i)
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_3583 D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, aux_sym_3383 4 R (v i) := fun i => ⟨_, aux_iff_lem_1300.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (aux_sym_6589 i).symm⟩,
    (((Le.aux_decl_256 (j := 0) le_rfl).pow .aux_sym_373).mul (.aux_decl_256 le_rfl)).add .aux_sym_373⟩
  simp only [aux_sym_6589] at a2
  obtain ⟨x, x1, -, aux_sym_9368, aux_sym_9616⟩ := aux_sym_9159.aux_iff_lem_1532 D y m (aux_sym_8218 v) (by
    have := aux_sym_3679 g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := aux_sym_8218 v - y) a2
    rwa [show (of fun i j => _) = aux_sym_9261 D.L ℝ from Matrix.ext fun i j => by simp [aux_sym_9261, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, aux_sym_838⟩ := aux_sym_3763 lin (k := 1) g (aux_sym_3620.aux_sym_8093 1 c) s.1 fun x y => aux_sym_3383.aux_sym_302 (k := 0) g (aux_lem_22365 s g le_rfl p x y)
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_3763 lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (aux_sym_3620.up (j := 1) (aux_sym_3620.aux_sym_10407 g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.aux_decl_256 (j := 0) c).add .aux_sym_373).mul (.aux_decl_256 c)).mono))) s.1 fun i k =>
    aux_sym_3383.aux_sym_302 g (aux_lem_22365 (j := 6) s (g.E 2) (aux_sym_3620.aux_le_lem_6896 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.aux_decl_256 (aux_sym_3383.aux_sym_302 (k := 0) g (p l)) (aux_sym_3620.aux_le_lem_9176 one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (aux_sym_8753 l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => aux_sym_3383.aux_sym_302 g (u1 i k)⟩
  · rw [aux_sym_838 ℚ (uᵀ k) (z none k), sum_eq_of_finset_lem_161, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [aux_sym_8511, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [aux_sym_10939 ℝ x (funext fun i => congrFun (show aux_sym_4062 (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← aux_eq_lem_11692]
      rcases i with ⟨_ | i, _⟩
      · exact (aux_sym_9368 x x1).2 rfl
      · exact (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (aux_sym_9616 _ ((aux_eq_lem_7051 _ _).trans ((congrArg aux_sym_8218 (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end aux_sym_4729.B.AuxNs3076
