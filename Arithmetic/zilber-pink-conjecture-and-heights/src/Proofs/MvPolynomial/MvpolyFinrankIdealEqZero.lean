import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero8
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.Matrix.MatrixComplexFinset9

set_option autoImplicit false
namespace AuxNs5875.H.AuxNs3972
open MvPolynomial aux_sym_4729 aux_sym_4729.AuxNs924
open aux_sym_4729.K (aux_sym_10768 aux_sym_5)

theorem aux_sym_10578 {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | AuxNs30 R f}) :
    aux_sym_7604 R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → AuxNs165.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | AuxNs30 R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (of_mvpoly_lem_49 j p) (mvpoly_lem_295 (aux_sym_738 b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem aux_sym_6466 (aux_sym_407 : K.auxDef_9569) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : aux_sym_6058 R) (c : Fintype.card κ ≤ R) (d : aux_sym_7604 R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : aux_sym_7604 (A 9 R) T := by
  have k := ((aux_sym_407 Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (aux_lem_27983 u)).2 q (.inr o)).2 (·.elim)
  have l := aux_le_lem_2368 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.aux_sym_3812 u l) ((e x).1 h).1, aux_sym_10578 (le_trans (K.P.aux_sym_105 b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem aux_sym_158 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (aux_sym_407 : K.auxDef_9569) : auxDef_10406 := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := aux_lem_18279 n1 (aux_sym_6806 P κ X θ 𝒯 m).1 y z
  aux_sym_6466 aux_sym_407 b c d o e
theorem of_complex_lem_205 {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : aux_sym_6058 R) (h : AuxNs893.aux_sym_6599 x R R) (i) : aux_sym_1701 (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, aux_sym_838⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : aux_sym_6058 (A 8 R) := b.trans (aux_le_lem_2368 8 R)
  have u : aux_sym_1701 (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (aux_le_lem_2368 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (aux_sym_5 (aux_sym_10768 b) _ 8)), aux_sym_838⟩
  have v : aux_sym_1701 (A 8 R) ((n : ℤ) : k) := aux_lem_17504 ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (aux_sym_5 (aux_sym_10768 b) _ 8)))) (le_trans (by decide) g)
  have w := aux_sym_8505 (aux_lem_24486 (aux_lem_4805 v) u (le_trans (by decide) g)) ((aux_le_lem_5047 g).trans_eq (aux_eq_lem_6854 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.aux_sym_2284 (algebraMap k ℂ) w

end AuxNs5875.H.AuxNs3972
