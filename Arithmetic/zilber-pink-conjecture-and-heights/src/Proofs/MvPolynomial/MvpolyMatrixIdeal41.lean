import Proofs.MvPolynomial.MvpolySubmoduleComplexLe
import Proofs.MvPolynomial.MvpolyPolySubmodule41

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs1202
open MvPolynomial Finset aux_sym_4729.AuxNs924 Matrix
open scoped Classical
variable {α β σ : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : auxDef_12410.W}

def aux_sym_7729 (R : ℕ) (f : α → ℂ) : Prop := ∃ P, AuxNs30 R P ∧ ∀ a, f a = ev a P
theorem aux_sym_7729.mono (h : aux_sym_7729 R f) (l : R ≤ R') : aux_sym_7729 R' f := h.imp fun _ h => ⟨aux_sym_2248 h.1 l, h.2⟩
theorem aux_sym_7729.co (l : 1 ≤ R) (j : AuxNs165.ι ℂ α) : aux_sym_7729 R fun a : α => AuxNs165.e a j := ⟨X j, aux_sym_10128 l j, fun _ => (eval_X j).symm⟩
theorem aux_sym_7729.aux_sym_256 (l : 1 ≤ R) : aux_sym_7729 R fun _ : α => 0 := ⟨C 0, mvpoly_lem_295 (aux_sym_738 l), fun _ => (eval_C 0).symm⟩
theorem aux_sym_7729.eq (h : aux_sym_7729 R f) (h' : aux_sym_7729 R g) (q : Eqv auxDef_12410 R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem aux_exists_lem_516 (aux_sym_3597 : K.auxDef_12621) (b : aux_sym_6058 R) (n : aux_decl_368 ℂ α ≤ R) (n' : aux_decl_368 ℂ β ≤ R) {S : α × β → Prop} (h : aux_sym_7604 R S) :
    aux_sym_7604 (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (aux_sym_3597 α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : aux_decl_368 ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem aux_sym_7729.mul (h : aux_sym_7729 R f) (h' : aux_sym_7729 R g) : aux_sym_7729 (aux_sym_9569^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, aux_lem_8308 n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (aux_sym_6589 : ∀ j, aux_sym_7729 R (v · j))
include n' aux_sym_6589
theorem aux_sym_7729.ev {T : MvPolynomial σ ℂ} (t : AuxNs30 R T) : aux_sym_7729 (aux_sym_9569^[28] R) fun a => eval (v a) T := by
  choose P p e using aux_sym_6589
  exact ⟨bind₁ P T, of_mvpoly_card_lem_2 n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem aux_sym_7729.aux_sym_5331 (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, aux_sym_7729 R (c · m)) :
    aux_sym_7729 (aux_sym_9569^[28] R) fun a => eval (v a) (aux_sym_5331 N (c a)) := by
  choose P p e using aux_sym_6589
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, sum_of_card_lem_2 (R := aux_sym_9569^[24] R) (le_trans ?_ (aux_lem_25700 (k := 1) (by omega) R)) fun m _ =>
    aux_lem_8308 (R := aux_sym_9569^[16] R) (n.trans (aux_sym_2349 _ _)) (aux_sym_2248 (p' m) (aux_sym_2349 _ _)) (prod_mem_lem_28 (R := aux_sym_9569^[8] R) (n.trans (aux_sym_2349 _ _))
      (n'.trans (aux_sym_2349 _ _)) fun j _ => ?_) (l.trans (aux_sym_2349 _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact aux_sym_32 (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using prod_mem_lem_28 n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [aux_eq_lem_3523, aux_sym_4729.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l aux_sym_6589 in
theorem aux_sym_303 (he : K.mvpolyMatrixSubmoduleDef_3) (b : aux_sym_6058 R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, aux_sym_5336, f, f1, f2⟩ := aux_sym_1281 {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := aux_le_lem_2368 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, aux_sym_2778, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := aux_sym_5336.trans (aux_sym_32 (x := R) (by omega) (by omega))
    have := aux_le_lem_4 (aux_sym_9569 R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ aux_sym_9569 (aux_sym_9569 R) by nlinarith) (aux_le_lem_5047 (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (aux_eq_lem_6854 1 1 R)), ?_⟩
  rw [← e1, ← aux_sym_2778, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end aux_sym_4729.Z.AuxNs1202
