import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Norm.NormLe3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.K
open MvPolynomial AuxNs924 P
variable {R d i j k l : ℕ} {s : Sc} {K α σ : Type} [Field K] [AuxNs165 K α]
theorem aux_le_lem_74 (x : ℕ) : 9 * x ≤ ack 5 x := by
  have := @Nat.lt_two_pow_self x
  refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans (ack_succ_right_le_ack_succ_left 4 x))
  rw [ack_three, add_assoc, add_assoc, pow_add]; omega
def aux_sym_4813 (b : aux_sym_6058 R) : Sc := ⟨(ack 5)^[2], R, (ack_mono_right 5).iterate 2,
  fun x b => ((aux_decl_436 1 b).le x b).trans (ack_mono_right 5 (lt_ack_right 5 x).le), b⟩
instance {b : aux_sym_6058 R} : aux_sym_2733 (aux_sym_4813 b) R 0 := ⟨le_rfl⟩
theorem aux_le_lem_1210 (b : aux_sym_6058 R) (j : ℕ) (h : j ≤ 9999 := by omega) : (aux_sym_4813 b).aux_sym_326 j ≤ A 1 R := by
  have e : ∀ r c, ack 6 (r + c) = (ack 5)^[c] (ack 6 r) := fun r c => by
    induction c with
    | zero => rfl
    | succ c t => rw [Function.iterate_succ_apply', ← t, ← add_assoc, ack_succ_succ]
  have : 65536 ≤ R := b
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 2 * j := ⟨R - 2 * j, by omega⟩
  exact ((congrFun (Function.iterate_mul _ 2 j) _).ge.trans ((ack_mono_right 5).iterate _
    ((show r + 2 * j ≤ 9 * r by omega).trans ((aux_le_lem_74 r).trans (ack_le_ack (by omega) le_rfl))))).trans_eq (e r _).symm
theorem aux_lem_26598 [CharZero K] {T : aux_sym_4578 K} (ρ : ∀ w, aux_sym_4970.aux_sym_3505 (T.r w)) (c : ∀ w w', aux_sym_4970.Core (T.r w) (T.r w')) (b : aux_sym_6058 R) : aux_sym_5171 T (aux_sym_4813 b) :=
  ⟨fun _ β _ _ R o p q _ _ _ _ h => have : 65536 ≤ R := o
    aux_sym_4970.aux_exists_lem_520 ρ c (by omega) p q (aux_sym_3812 h ((aux_sym_4970.aux_lem_11896 4 _ R).trans (ack_mono_right 5
      ((show R + (7 * aux_decl_368 K β + 14) ≤ 9 * R by omega).trans (aux_le_lem_74 R)))))⟩
instance {b : aux_sym_6058 R} : aux_sym_5171 auxDef_12410 (aux_sym_4813 b) := aux_lem_26598 (T := auxDef_12410) (fun _ => aux_sym_4970.aux_eq_lem_10982) (fun _ _ => aux_sym_4970.aux_eq_lem_5874) b
instance {b : aux_sym_6058 R} : aux_sym_5171 auxDef_4665 (aux_sym_4813 b) := aux_lem_26598 (T := auxDef_4665) (fun _ => AuxNs366.aux_le_lem_7129) (fun _ _ => aux_sym_491.aux_sym_216) b
instance {b : aux_sym_6058 R} : aux_sym_5171 complexDef_579 (aux_sym_4813 b) := aux_lem_26598 (T := complexDef_579) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => aux_sym_5849.aux_sym_1168 (v := w.1.valuation))
  (fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => aux_sym_5849.aux_sym_216 (aux_sym_5849.aux_sym_4826 w.2) (aux_sym_5849.aux_sym_4826 w'.2)) b
theorem aux_le_lem_3231 (b : aux_sym_6058 R) (n : ℕ) [h : aux_sym_2733 (aux_sym_4813 b) n j] (l : j ≤ 9999 := by first | decide | omega) : n ≤ A 1 R := h.le.trans (aux_le_lem_1210 b j l)
theorem aux_lem_3209 (b : aux_sym_6058 R) {T : aux_sym_4578 K} {S : T.W → α → Prop} [h : aux_sym_7622 T (aux_sym_4813 b) S j] (l : j ≤ 9999 := by first | decide | omega) :
    auxDef_1846 T (A 1 R) S := aux_lem_13039 h.h (aux_le_lem_1210 b j l)
theorem aux_lem_9572 {φ : α × K → K} (h : aux_sym_7951 K R φ) {a : α} {z : K} (e : φ (a, z) = 0) (n : ∃ t, φ (a, t) ≠ 0) : aux_sym_9152 K R a z := fun _ =>
  (h ()).imp fun _ p => ⟨p.1, (p.2 _).symm.trans e, n.imp fun _ u v => u ((p.2 _).trans v)⟩

variable [Fintype σ] [DecidableEq σ]
abbrev aux_sym_5412 (σ : Type) (d : ℕ) := σ → Fin (d + 1)
def aux_sym_1403 (m : aux_sym_5412 σ d) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i
theorem aux_injective_lem_199 : Function.Injective (aux_sym_1403 : aux_sym_5412 σ d → _) := fun _ _ h => funext fun i => Fin.ext (DFunLike.congr_fun h i)
def aux_sym_9551 (c : aux_sym_5412 σ d → K) : MvPolynomial σ K := ∑ m, monomial (aux_sym_1403 m) (c m)
theorem eval_sum_eq_lem_15 (x : σ → K) (c : aux_sym_5412 σ d → K) : eval x (aux_sym_9551 c) = ∑ m, c m * ∏ i, x i ^ (m i).1 := by
  simp [aux_sym_9551, aux_sym_1403, eval_monomial, Finsupp.prod_fintype]
theorem coeff_eq_lem_174 (c : aux_sym_5412 σ d → K) (m) : (aux_sym_9551 c).coeff (aux_sym_1403 m) = c m := by simp [aux_sym_9551, coeff_sum, coeff_monomial, aux_injective_lem_199.eq_iff]
theorem coeff_eq_zero_lem_10 (c : aux_sym_5412 σ d → K) {μ} (h : μ ∉ Set.range (aux_sym_1403 : aux_sym_5412 σ d → _)) : (aux_sym_9551 c).coeff μ = 0 :=
  (coeff_sum _ _ _).trans (Finset.sum_eq_zero fun m _ => (coeff_monomial _ _ _).trans (if_neg fun e => h ⟨m, e⟩))
theorem coeff_eq_of_mvpoly_lem_9 {P : MvPolynomial σ K} (h : P.totalDegree ≤ d) : aux_sym_9551 (fun m : aux_sym_5412 σ d => P.coeff (aux_sym_1403 m)) = P := MvPolynomial.ext _ _ fun μ => by
  by_cases q : μ ∈ Set.range (aux_sym_1403 : aux_sym_5412 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact coeff_eq_lem_174 _ m
  · exact (coeff_eq_zero_lem_10 _ q).trans (by_contra fun n => q ⟨fun i => ⟨μ i, Nat.lt_succ_of_le ((monomial_le_degreeOf i (mem_support_iff.2
      (Ne.symm n))).trans ((degreeOf_le_totalDegree P i).trans h))⟩, Finsupp.ext fun _ => rfl⟩)
theorem mvpoly_card_le_lem_12 (c : aux_sym_5412 σ d → K) : (aux_sym_9551 c).totalDegree ≤ Fintype.card σ * d := totalDegree_finsetSum_le fun m _ =>
  (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    (Finset.sum_le_card_nsmul _ _ d fun i _ => Nat.le_of_lt_succ (m i).2))
theorem of_card_lem_56 {c : aux_sym_5412 σ d → K} (h : ∀ m, aux_sym_1701 R (c m)) (l : Fintype.card σ * d ≤ R) : AuxNs30 R (aux_sym_9551 c) := ⟨(mvpoly_card_le_lem_12 c).trans l, fun μ => by
  by_cases q : μ ∈ Set.range (aux_sym_1403 : aux_sym_5412 σ d → _)
  · obtain ⟨m, rfl⟩ := q; exact (coeff_eq_lem_174 c m).symm ▸ h m
  · exact (coeff_eq_zero_lem_10 c q).symm ▸ aux_sym_738 (aux_lem_863 (h 0))⟩
instance aux_sym_360.aux_sym_9551 {f : α → σ → K} {g : α → aux_sym_5412 σ d → K} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j] [aux_sym_2733 s (Fintype.card σ) k] [aux_sym_2733 s d l] :
    aux_sym_360 K s (fun a => eval (f a) (aux_sym_9551 (g a))) (max (max i j) (max k l) + 9) := by
  have := h.p; have := h'.p
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.p.c⟩
  exact aux_sym_360.aux_decl_314 ⟨aux_sym_5 s _ _, aux_sym_68 s _⟩ fun a => eval_sum_eq_lem_15 _ _
theorem aux_sym_360.aux_sym_1783 {P : MvPolynomial σ K} (p : AuxNs30 R P) [aux_sym_2733 s R j] [aux_sym_2733 s (Fintype.card σ) k] (α : Type) [AuxNs165 K α] (f : α → σ → K) (i : ℕ)
    [h : aux_sym_3623 K s f i] : aux_sym_360 K s (fun a => eval (f a) P) (max i (max j k) + 9) := by
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.p.c⟩
  have : aux_sym_8737 K s (fun m : aux_sym_5412 σ R => P.coeff (aux_sym_1403 m)) j := ⟨fun m => aux_sym_8505 (p.2 _) (aux_sym_5 s _ _)⟩
  have := aux_sym_360.aux_sym_9551 (s := s) (f := f) (g := fun (_ : α) (m : aux_sym_5412 σ R) => P.coeff (aux_sym_1403 m)) (j := max i j) (h' := ⟨aux_sym_360.const⟩)
  exact this.up.aux_decl_314 fun a => by rw [coeff_eq_of_mvpoly_lem_9 p.1]
theorem aux_lem_21178 (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ K} (p : AuxNs30 R P) (q : AuxNs30 R Q) {x : σ → K} {z : K}
    (u : eval x Q ≠ 0) (e : z * eval x Q = eval x P) : aux_sym_9152 K (A 1 R) x z := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card σ) 0 := ⟨n⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) p
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) q
  exact aux_lem_9572 (φ := fun a : (σ → K) × K => a.2 * eval a.1 Q - eval a.1 P) (mono (aux_sym_68 (aux_sym_4813 b) 30) (aux_le_lem_1210 b 30)) (sub_eq_zero.2 e)
    ⟨z + 1, by rwa [← e, add_mul, one_mul, add_sub_cancel_left]⟩
theorem complex_mem_of_mvpoly_ideal_lem (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {q : Ideal (MvPolynomial σ ℂ)} (h : q = Ideal.span {f ∈ q | AuxNs30 R f}) :
    aux_sym_7604 (A 1 R) fun x : σ → ℂ => x ∈ zeroLocus ℂ q := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card σ) 0 := ⟨n⟩
  intro _ x _ y e m
  rw [h, zeroLocus_span]
  intro f t
  obtain ⟨P, p, u⟩ := mono (aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) t.2 _ id _).h (aux_le_lem_1210 b _ (by decide)) ()
  have := (e P 0 p (C_0 (σ := σ × Unit) (R := ℂ) ▸ mvpoly_lem_295 (aux_sym_738 (aux_lem_863 (p.2 0))))).1 (((u x).symm.trans (m f t.1)).trans (map_zero _).symm)
  exact (u y).trans (this.trans (map_zero _))
end aux_sym_4729.K
