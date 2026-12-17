import Proofs.MvPolynomial.MvpolyMatrixLinIndepLe
import Proofs.MvPolynomial.MvpolyMatrixLinIndep2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.C.AuxNs5729
open MvPolynomial hiding funext
open Module aux_sym_10004.AuxNs3998
open Matrix hiding map
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372)
noncomputable section

theorem aux_eq_lem_7967 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* aux_sym_7787) (x : ι → L) : aux_decl_372 (j ∘ x) = aux_sym_10004.aux_sym_2211 x :=
  aux_sym_10004.X.finrank_eq_of_number_field_ring_hom_lem_3 j x
theorem aux_lem_32687 {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → aux_sym_7787} {y : κ → aux_sym_7787}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : aux_decl_372 y ≤ aux_decl_372 x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := aux_sym_10004.X.number_field_ring_hom_eq_lem_3 x y
  rw [aux_eq_lem_7967, aux_eq_lem_7967]
  exact aux_sym_10004.aux_le_lem_9645 fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem coeff_finsupp_eq_lem_11 {L : Type} [Field L] {m : ℕ} {P : Fin 3 → aux_sym_10004.AuxNs223 L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    aux_sym_10004.T.aux_sym_8190 (fun p : aux_sym_10004.T.aux_sym_6119 m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold aux_sym_10004.T.aux_sym_8190 aux_sym_10004.aux_sym_6281
  exact aux_decl_412 (σ := Fin (1 + 1)) (b i)
theorem ht : aux_sym_4554 (k := aux_sym_7787) @aux_decl_372 where
  sub := aux_lem_32687
  mul := aux_sym_10004.X.aux_sym_7893
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := aux_sym_10004.X.number_field_ring_hom_eq_lem_3 A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      aux_eq_lem_7967, aux_eq_lem_7967, aux_eq_lem_7967]
    cases isEmpty_or_nonempty κ
    · exact (aux_sym_10004.aux_le_lem_9645 fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (aux_sym_10004.aux_le_lem_8466 _)))
    · exact aux_sym_10004.card_sum_le_lem_47 A x
  smul := fun x _ => aux_sym_10583.aux_eq_lem_2850 x
  one := aux_sym_10583.aux_sym_10840 1
  mono := aux_sym_10004.X.eval_le_lem_14
  small := fun {ρ κ _} R J aux_sym_9461 a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' aux_sym_7787 R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := aux_sym_10004.X.number_field_ring_hom_eq_lem_3 (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := aux_sym_10004.small (fun b c => A (b, c)) aux_sym_9461 (fun b => (aux_eq_lem_7967 j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => aux_sym_6643 (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (aux_eq_lem_7967 j w).trans_le aux_sym_2416⟩
    have : R l ∈ Submodule.span aux_sym_7787 (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (aux_sym_3055 b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := coeff_finsupp_eq_lem_11 b
    refine (aux_sym_10004.T.coeff_le_of_eval_lem a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (aux_lem_32687 fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem aux_sym_4572 {P : ι → aux_sym_123 N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem aux_sym_8427 {P : ι → aux_sym_123 N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : aux_sym_2664 e P := fun G h c => by
  obtain ⟨r, q, aux_sym_1323, aux_sym_1492⟩ := AuxNs.aux_lem_346 P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← aux_sym_1492, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_4572 n)
  obtain ⟨t, u⟩ := (aux_sym_10004.aux_sym_328.aux_sym_9569 aux_sym_7787 N (r + e)).aux_lem_538 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (aux_sym_1323 i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem le_of_card_eval_lem {P : ι → aux_sym_123 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (auxDef_7064 1)} (aux_sym_10007 : aux_sym_10004.AuxStruct27 (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, aux_decl_372 x + aux_decl_372 (fun i => eval x (P i)) ≤ S) :
    aux_sym_6589 @aux_decl_372 P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, aux_sym_9538 P t → aux_decl_372 t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.aux_sym_6920 g (aux_sym_4572 n) (aux_sym_8427 g n) (fun G u => aux_sym_10004.aux_iff_lem_112.1 aux_sym_10007 G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (aux_sym_10583.aux_le_lem_7207 _)) (le_mul_of_one_le_left (aux_sym_10583.aux_le_lem_7207 _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := aux_sym_8663 (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.aux_sym_554 m0 g (aux_sym_8427 g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem aux_lt_lem_1313 (φ : ℕ → aux_sym_5412 1) (k : ℕ) {t} (u : aux_sym_9538 (comp φ k).F t) : ∃ i < k, aux_sym_9538 (φ i).F ((comp φ i).aux_sym_387 t) := by
  induction k with
  | zero => exact (aux_lem_23865 u).elim
  | succ k ih => exact (aux_sym_9538.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure AuxNs2746 (f : aux_sym_5412 2) (J : ℕ) extends AuxStruct76 f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (auxDef_7064 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, aux_sym_10004.AuxStruct27 (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, aux_decl_372 t ≤ τ ∧ aux_decl_372 (aux_sym_283 (ι j) t) ≤ U
  aux_sym_4418 : ∀ j < 3 * J, ∀ t ∈ X j, aux_decl_372 ((φ j).aux_sym_387 t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * aux_decl_372 z ≤ aux_decl_372 ((φ j).aux_sym_387 z) + C₀ * (τ + 1)
namespace AuxNs2746
variable {f : aux_sym_5412 2} {J j k : ℕ} (c : AuxNs2746 f J) {t : auxDef_7064 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : aux_sym_5412 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem AuxNs280 : 1 ≤ c.D := (c.pr 0).aux_sym_233.trans_le (c.le 0 (Nat.zero_le _))
theorem aux_sym_4170 : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem AuxNs238 : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem AuxNs1597 : c.τ + c.U ≤ f.d ^ J * c.W := aux_sym_1252 (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem aux_decl_16 (a : j + k ≤ 3 * J) {B n u : ℕ} (b : aux_decl_372 ((c.Φ j k).aux_sym_387 t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : aux_decl_372 t ≤ n * c.θ u := by
  have h_step_31902 := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * aux_decl_372 t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * aux_decl_372 ((c.Φ j k).aux_sym_387 t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).aux_sym_387 t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).aux_sym_387 t = (c.φ (j + k)).aux_sym_387 ((c.Φ j k).aux_sym_387 t) from AuxNs.aux_sym_328.aux_eq_lem_12705 _ _ _]
      exact aux_decl_167 (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (aux_lem_50 (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).aux_sym_233) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (aux_sym_10583.aux_le_lem_7207 _) (aux_sym_10583.aux_le_lem_7207 _) (Nat.cast_nonneg _) b h_step_31902 c.aux_sym_4170).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast AuxNs5729.aux_decl_242 c.AuxNs280 n1 e) (zero_le_one.trans (h_step_31902.trans c.aux_sym_4170))
theorem aux_le_lem_38 (a : j ≤ 3 * J) : aux_sym_6589 @aux_decl_372 (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, aux_sym_9538 (c.ι j) t → aux_decl_372 t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  le_of_card_eval_lem (Fintype.card_fin 3).le (c.pr j).aux_sym_233 (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.AuxNs238
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : aux_sym_123 2} (v : V.IsHomogeneous e) : ∃ x : aux_sym_7787, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (aux_sym_158 f _ c.toAuxStruct76 j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (AuxNs.aeval_eq_lem_68 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem aux_sym_1389 (a : j ≤ 2 * J) {V : aux_sym_123 2} (v : V.IsHomogeneous e) (aux_sym_6527 : e ≤ k) {H n u : ℕ} (h : aux_decl_427 V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (aux_sym_283 (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : aux_decl_372 t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.aux_decl_16 b ((ht.root v (c.pr _).hom.1 (mt (aux_iff_lem_35 (c.pr _) v).1 q) _ (((c.Φ j J).aeval_eq_lem_87 t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((aux_eq_lem_13378 _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.AuxNs1597 (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (aux_decl_457 c.AuxNs280 (c.le _ b) aux_sym_6527)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.AuxNs238))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 aux_sym_6527) (c.aux_le_lem_38 b).1 (aux_sym_10583.aux_le_lem_7207 _) (Nat.cast_nonneg _)))
theorem aux_decl_162 (a : j ≤ 2 * J) {V : aux_sym_123 2} (v : aux_sym_789 k V) {u : ℕ} (h : aux_decl_427 V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (aux_sym_283 (c.ι j) t) ((f.pow J).pull V) = 0) : aux_decl_372 t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.aux_sym_1389 a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (aux_sym_6544 c.AuxNs280 (Nat.pow_pos f.d_pos))
theorem aux_decl_177 {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (aux_sym_283 (c.ι j) t) (c.q i) = 0) : aux_decl_372 t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.AuxNs280
  have s := c.AuxNs238
  obtain ⟨G, aux_sym_4746, aux_sym_10825, G2, aux_sym_8878⟩ := ht.sum_ne_zero_of_eval_lem (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => aux_sym_283 (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [aux_sym_10583.aux_sym_10840, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (aux_sym_10583.aux_le_lem_7207 _) (Nat.cast_nonneg _)) (fun x => by simp [aux_eq_lem_13378, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := aux_sym_10004.aux_iff_lem_112.1 (c.gen _ l) _ _ ((aux_sym_10825 ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [aux_eq_lem_13378] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (aux_sym_10825 ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), aux_iff_lem_35 (c.pr i) ((f.pow J).aux_lem_10327 (aux_sym_10825 ()))] at w
  have r := aux_sym_8663 (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.aux_sym_1389 b (aux_sym_10825 ()) d (H := 72 * c.D ^ 6) ((ht.le_of_coeff_lem_14 (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at aux_sym_8878 r ⊢; linarith)) (fun v => by
      have := (c.aux_lem_504 (S := {i + J, j + J}) (fun y => aux_sym_4746 (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (aux_iff_lem_35 p (aux_sym_10825 ())).1 g⟩, by omega, v⟩)).trans (aux_sym_10825 ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).aux_sym_233
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (aux_sym_1186 (u := u) d1 (Nat.pow_pos f.d_pos))
theorem aux_sym_9222 (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : AuxNs3719 (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : aux_decl_372 t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.AuxNs280
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have h_step_31902 := c.one.1
  obtain ⟨x, -, w⟩ := (aux_sym_158 f _ c.toAuxStruct76 j J l).2
  have y := (aux_sym_9538.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.aux_eq_lem_181 k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, aux_sym_7635, y⟩ := aux_lt_lem_1313 _ _ y
    have s : j + i < 3 * J := by omega
    refine c.aux_decl_16 s.le (((le_of_card_eval_lem (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).aux_sym_8135 ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.aux_sym_4418 _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.aux_sym_4170.trans (le_mul_of_one_le_left
      (zero_le_one.trans (h_step_31902.trans c.aux_sym_4170)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.aux_decl_16 l (((c.aux_le_lem_38 l).2 _ y).trans (mul_le_mul_of_nonneg_left c.AuxNs1597 (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end AuxNs2746

end
end AuxNs3482.C.AuxNs5729
