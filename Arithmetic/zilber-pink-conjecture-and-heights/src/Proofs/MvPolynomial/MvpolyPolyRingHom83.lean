import Proofs.MvPolynomial.MvpolyPolyRingHomMem4
import Proofs.MvPolynomial.MvpolyPolyMatrix181
import Proofs.General.AuxLeLemmas198
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs2689
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def aux_sym_1437 (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem aux_sym_7644.X (i : κ) : aux_sym_7644 (aux_sym_1437 ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem aux_sym_7644.aux_sym_377 (h : aux_sym_7644 (aux_sym_1437 ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem aux_sym_7644.aux_decl_121 (h : aux_sym_7644 (aux_sym_1437 ζ κ) n Q) (o : κ) : aux_sym_7644 (aux_sym_1437 ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem aux_decl_268 {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.aux_sym_7269 n).trans (AuxNs4961.aux_eq_lem_3028 ▸ ack_mono_right 6 h)
theorem aux_decl_162 {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (aux_decl_268 h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : AuxNs4220 ζ F)
include L
theorem aux_sym_3896 (R : ℕ) : R ≤ F R := (AuxNs4961.aux_sym_151 le_rfl).trans (L.aux_sym_8744.le R)
theorem aux_lem_6499 (h : aux_sym_7644 (aux_sym_1437 ζ κ) n Q) (l : n ≤ A 8 R) : aux_sym_4942 ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := aux_decl_162 l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.aux_decl_53.1.trans (this.1.trans (L.aux_sym_8744.le R)), fun m => (p.aux_decl_53.2 m).trans (Nat.cast_le.2 (this.2.trans (L.aux_sym_8744.le R)))⟩, e.symm⟩
theorem of_mvpoly_complex_lem_46 (B : aux_sym_6058 R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : aux_sym_4942 ζ R Q) (l : r ≤ R) : aux_sym_7644 (aux_sym_1437 ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := aux_sym_3896 L R
  have h1 := L.up.1.trans (L.aux_sym_8744.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (aux_decl_162 (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := AuxNs4961.aux_sym_9569 (B.trans h0) (le_add_self.trans h2) h2
  have h4 := AuxNs4961.up (k := 1 + 1) h2
  exact ((aux_sym_7644.aux_sym_9445 p.1 p.2 (m := s + (R + 1)) (by simpa using l)).of_ring_hom_lem_111
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (aux_decl_162 (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem eval_eq_of_complex_lem_16 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (aux_sym_347 Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold aux_sym_347
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem mvpoly_eq_lem_125 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (aux_sym_347 Q p).derivative = aux_sym_347 (pderiv none Q) p := by
  unfold aux_sym_347
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem aux_ne_zero_lem_892 (h : Q ≠ 0) {x : V r} (hx : x ∈ aux_sym_6279 ρ r) : ∃ x ∈ aux_sym_6279 ρ r, aux_sym_347 Q x ≠ 0 := by_contra fun c => h (by
  refine aux_eq_zero_lem_472 (x := fun o => o.elim 0 x) ?_
  filter_upwards [(aux_lem_20870.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := eval_eq_of_complex_lem_16 Q (fun i => y (some i)) (y none)
  rw [show aux_sym_347 Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def aux_sym_10665 (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem aux_sym_94 {x : V a} (hx : x ∈ aux_sym_6279 ρ a) : IsDomain (aux_sym_10665 (aux_sym_6279 ρ a)) := by
  haveI : Nonempty (aux_sym_6279 ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (aux_sym_10665 (aux_sym_6279 ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact aux_lem_22108 aux_lem_20870 aux_lem_4602 x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : aux_sym_10665 S →+* ℂ := (Pi.evalRingHom _ x).comp (aux_sym_10665 S).val.toRingHom
def aux_sym_304 (γ : Fin r → aux_sym_10665 S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (aux_sym_10665 S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem alg_hom_complex_eq_lem_30 (γ : Fin r → aux_sym_10665 S) (c : ℂ) : (aux_sym_304 γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [aux_sym_304, Polynomial.algebraMap_apply]
theorem aux_eq_lem_13362 (γ : Fin r → aux_sym_10665 S) : (aux_sym_304 γ).toRingHom (X none) = .X := by simp [aux_sym_304]
theorem aux_eq_lem_12933 (γ : Fin r → aux_sym_10665 S) (i : Fin r) : (aux_sym_304 γ).toRingHom (X (some i)) = .C (γ i) := by simp [aux_sym_304]
theorem aux_lem_18129 (γ : Fin r → aux_sym_10665 S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (aux_sym_304 γ Q).map (ev x) = aux_sym_347 Q fun i => ev x (γ i) := by
  unfold aux_sym_347 aux_sym_304
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem eval_eq_lem_117 (γ : Fin r → aux_sym_10665 S) (x : S) (b : aux_sym_10665 S) : ev x ((aux_sym_304 γ Q).eval b) = (aux_sym_347 Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← aux_lem_18129, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem aux_lem_11204 {γ : Fin r → aux_sym_10665 S} {b : aux_sym_10665 S} {U : Set (aux_sym_10665 S)} (h : aux_sym_7644 (aux_sym_1437 ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (aux_sym_347 Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (aux_sym_347 Q fun i => ev x (γ i)) ≠ 0) : aux_sym_9507 U (8 * 2 ^ n) b := by
  have := (h.of_ring_hom_lem_111 (aux_sym_304 γ).toRingHom (W := aux_sym_6045 U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (alg_hom_complex_eq_lem_30 γ _).symm⟩, .inl (aux_eq_lem_13362 γ), .inr ⟨_, v i, (aux_eq_lem_12933 γ i).symm⟩])).aux_decl_138
  exact ⟨aux_sym_304 γ Q, fun e => c (by rw [← aux_lem_18129, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (eval_eq_lem_117 γ x b).trans (z x))⟩

theorem aux_sym_1110 : auxDef_768 := fun s ζ F R L B a m ρ g h Q la lm hg hh aux_sym_4870 aux_sym_3395 z ⟨x, hx, c⟩ => by
  classical
  haveI := aux_sym_94 hx
  let ξ : Fin a → aux_sym_10665 (aux_sym_6279 ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → aux_sym_10665 (aux_sym_6279 ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, aux_sym_838⟩ := aux_sym_9507.aux_sym_8097 (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := aux_sym_4870 i
      obtain ⟨y, hy, c⟩ := aux_ne_zero_lem_892 a2 hx
      exact aux_lem_11204 (γ := ξ) (of_mvpoly_complex_lem_46 L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (eval_eq_of_complex_lem_16 _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (aux_lem_11204 (γ := γ) (of_mvpoly_complex_lem_46 L B aux_sym_3395 lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (aux_sym_7644.aux_sym_3081 p1 p2).lift (U := aux_sym_1437 ζ _) (aux_sym_304 ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, aux_eq_lem_13362 ξ⟩, ⟨_, ⟨.inl i, rfl⟩, alg_hom_complex_eq_lem_30 ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, aux_eq_lem_12933 ξ i⟩])
  have aux_sym_8407 : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (AuxNs4961.aux_sym_151 (by simpa using lm.trans (aux_sym_3896 L R)))
  have aux_sym_6691 := (aux_lem_28344 _ _).trans ((ack_mono_right 6 (aux_decl_162 (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq AuxNs4961.aux_eq_lem_3028.symm)
  refine ⟨P, aux_lem_6499 (R := F R) L a1 (AuxNs4961.up (aux_decl_162 aux_sym_6691 ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (eval_eq_of_complex_lem_16 _ _ _).symm.trans ((eval_eq_lem_117 ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ aux_sym_838).trans (map_zero _)))

theorem of_complex_eval_lem (L : AuxNs4220 ζ F) (B : aux_sym_6058 R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (aux_sym_8942 : r ≤ R) (hg : AnalyticOnNhd ℂ g (aux_sym_6279 ρ a))
    (hh : AnalyticOnNhd ℂ h (aux_sym_6279 ρ a)) (aux_sym_4870 : ∀ i, aux_sym_9214 ζ R (aux_sym_6279 ρ a) (g · i)) (z : (aux_sym_6279 ρ a).Nonempty → ∃ Q, aux_sym_4942 ζ R Q ∧
      (∀ x ∈ aux_sym_6279 ρ a, (aux_sym_347 Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ aux_sym_6279 ρ a, aux_sym_347 Q (g x) ≠ 0) : aux_sym_9214 ζ (F (F R)) (aux_sym_6279 ρ a) h := by
  rcases (aux_sym_6279 ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, aux_lem_6499 L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact aux_sym_1110 s ζ F R L B a r ρ g h Q la aux_sym_8942 hg hh aux_sym_4870 a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : aux_sym_7644 (aux_sym_1437 ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, aux_sym_7644 (aux_sym_1437 ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (aux_sym_347 P p).eval (f p) = 0) ∧ ∃ p ∈ Y, aux_sym_347 P p ≠ 0 := by
  classical
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.aux_sym_377)) fun v aux_sym_6589 => by
      choose w aux_sym_3055 aux_sym_2416 using fun i => mem_image.1 (aux_sym_6589 i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (aux_sym_3055 i)), by rwa [funext aux_sym_2416]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, aux_sym_7644 (aux_sym_6045 (aux_sym_1437 ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := aux_sym_6045 (aux_sym_1437 ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((aux_sym_7644.aux_sym_121 _).mono (aux_sym_3055 (some i))).aux_sym_60 (g (some i)))))).aux_decl_138
  have ex : ∃ k, ∃ p ∈ Y, aux_sym_347 ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => aux_sym_2416 (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← eval_eq_of_complex_lem_16, show aux_sym_347 _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have aux_sym_7933 : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← eval_eq_of_complex_lem_16]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt aux_sym_7933)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from aux_sym_7933 ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← eval_eq_of_complex_lem_16, show aux_sym_347 _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, aux_sym_7933, ← eval_eq_of_complex_lem_16] at c2
  exact c2

theorem of_complex_deriv_lem [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (aux_sym_8942 : r ≤ R)
    (aux_sym_5420 : ∀ i, AnalyticOnNhd ℂ (u i) (aux_sym_6279 ρ a) ∧ aux_sym_9214 ζ R (aux_sym_6279 ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, aux_sym_360 1 (aux_sym_6279 ρ a) f (u i)) →
      ∀ j i, aux_sym_360 R (aux_sym_6279 ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ aux_sym_6279 ρ a, φ x k = u i x) : aux_sym_567 ζ R ρ φ :=
  ⟨la, aux_sym_8942, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .aux_decl_157 fun i => ⟨(aux_sym_5420 _).1, fun j => pl _ _
    (fun i => .aux_lem_528 ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (aux_sym_5420 _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem aux_sym_6542 {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : aux_sym_4937 R (aux_sym_6279 ρ a) f) (h : ∀ i, aux_sym_360 1 (aux_sym_6279 ρ a) f' (f · i))
    (k : aux_sym_360 1 (aux_sym_6279 ρ a) f g) (j : Fin a) : aux_sym_360 (1 + R) (aux_sym_6279 ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.aux_sym_1508 aux_lem_20870 n j).comp h).mono (mul_one _).le

theorem aux_sym_158 : auxDef_10406 := fun s ζ F R L B a r ρ φ H => by
  have l1 := aux_sym_3896 L R
  have aux_sym_1247 := l1.trans (aux_sym_3896 L _)
  have aux_sym_2187 := (aux_sym_3896 L (F (F R))).trans (aux_sym_3896 L _)
  have aux_sym_3490 : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((AuxNs4961.up (aux_decl_162 le_rfl h).1).trans (L.aux_sym_8744.le _)).trans aux_sym_2187
  have aux_sym_10256 : R < 2 ^ A 3 (F R) := (AuxNs4961.aux_sym_151 l1).trans_lt Nat.lt_two_pow_self
  have aux_sym_6523 := (A 3 (F R)).lt_two_pow_self
  have aux_sym_5420 := H.aux_sym_5420
  have aux_sym_4870 := H.aux_sym_4870
  refine ⟨aux_sym_5420, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' aux_sym_8942 h Q aux_sym_9766 q => ?_⟩ <;>
    obtain ⟨la, h_step_16284, m, lm, f, n, g, e⟩ := H
  · have h_step_44612 := K.aux_sym_5420
    have h_step_40670 := K.aux_sym_4870
    obtain ⟨la', -, m', h_step_23911, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp h_step_44612 u)
    refine of_complex_deriv_lem (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (aux_sym_3490 _ (by simp; omega)) (aux_sym_3490 _ (by omega)) (aux_sym_3490 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, of_complex_eval_lem L (B.trans aux_sym_1247) (la'.trans aux_sym_1247) (la.trans aux_sym_1247) h_step_44612 (c i)
          (fun i => (h_step_40670 i).mono aux_sym_1247 subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, aux_sym_8407, aux_sym_6691, _, ⟨x, hx, rfl⟩, aux_sym_5404⟩ := shift aux_lem_20870 u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (of_mvpoly_complex_lem_46 L B a1 la) a2 a3
        exact ⟨P, aux_lem_6499 L aux_sym_8407 (AuxNs4961.up (aux_decl_162 (aux_decl_162 (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => aux_sym_6691 _ ⟨x, hx, rfl⟩, x, hx, aux_sym_5404⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (aux_sym_1247.trans aux_sym_2187) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((aux_sym_360.aux_sym_39 univ fun l _ => (aux_sym_6542 n' (fun i => p (.inr i)) (.aux_lem_528 (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (aux_sym_3490 _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (h_step_44612 x hx).differentiableAt
        refine (complex_deriv_eq_lem_26 (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, complex_deriv_eq_lem_26 d2]; rfl
      · exact (aux_sym_6542 n' (fun i => p (.inr i)) (.aux_sym_353 i) j).mono (aux_sym_3490 _ (by omega))
  · obtain ⟨-, h_step_34525, m', h_step_23911, f', n', g', e'⟩ := K
    refine of_complex_deriv_lem (Sum.elim (fun i w => f w i) fun i w => f' w i) (aux_sym_3490 _ (by simp; omega)) (aux_sym_3490 _ (by omega)) (aux_sym_3490 _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (aux_sym_1247.trans aux_sym_2187) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (aux_sym_1247.trans aux_sym_2187) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(aux_sym_6542 n (fun i => p (.inl i)) (.aux_sym_353 i) j).mono (aux_sym_3490 _ (by omega)),
        (aux_sym_6542 n' (fun i => p (.inr i)) (.aux_sym_353 i) j).mono (aux_sym_3490 _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have h_step_21060 := analyticOnNhd_pi_iff.1 aux_sym_9766
    have aux_sym_7481 : ∀ i, ∀ x ∈ aux_sym_6279 ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [h_step_21060 i x hx, analyticOnNhd_pi_iff.1 aux_sym_5420 _ x hx]
    have q0 := fun i => of_mvpoly_complex_lem_46 L B (q i).1 h_step_16284
    have aux_sym_1492 : ∀ i, ∀ x ∈ aux_sym_6279 ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [mvpoly_eq_lem_125, eval_eq_of_complex_lem_16] at this
    have aux_sym_1197 : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (aux_sym_6279 ρ a) := fun i x hx =>
      (complex_analytic_of_mvpoly_lem_9 (aux_sym_7481 i x hx) _).inv (aux_sym_1492 i x hx)
    have aux_sym_6347 : ∀ i, aux_sym_9214 ζ (F (F R)) (aux_sym_6279 ρ a) (h · i) := fun i => of_complex_eval_lem L B la h_step_16284 aux_sym_5420 (h_step_21060 i) aux_sym_4870 fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => mvpoly_deriv_of_complex_lem_2 (fun o => (aux_sym_7481 i x hx o).differentiableAt.hasFDerivAt) P
    refine of_complex_deriv_lem (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (aux_sym_3490 _ (by simp; omega)) (aux_sym_3490 _ (by omega)) (aux_sym_3490 _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (aux_sym_1247.trans aux_sym_2187) subset_rfl fun _ _ => rfl⟩
      · exact ⟨h_step_21060 i, (aux_sym_6347 i).mono aux_sym_2187 subset_rfl fun _ _ => rfl⟩
      · have aux_sym_2758 : ∀ x y, (aux_sym_347 (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [eval_eq_of_complex_lem_16, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨aux_sym_1197 i, of_complex_eval_lem L (B.trans aux_sym_1247) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans aux_sym_1247)
          ((AuxNs4961.up (aux_decl_162 (j := 3) le_rfl (by omega)).1).trans (L.aux_sym_8744.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => aux_sym_7481 i x hx _) (aux_sym_1197 i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            aux_lem_6499 L (((aux_sym_7644.X none).mul (((q0 i).aux_decl_121 none).of_ring_hom_lem_111
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).aux_sym_60 .one)
            (AuxNs4961.up (aux_decl_162 (j := 3) le_rfl (by omega)).1), fun x hx => (aux_sym_2758 x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (aux_sym_1492 i x hx))), x, hx, fun c => by
                have := (aux_sym_2758 x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [aux_sym_6347 i, (aux_sym_4870 _).mono aux_sym_1247 subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have aux_sym_9569 : ∀ i o, aux_sym_360 1 (aux_sym_6279 ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (aux_sym_360.aux_lem_528 (e _)).comp fun i => p (.inl i)]
      have h_step_33492 := fun l => aux_sym_6542 n (fun i => p (.inl i)) (.aux_lem_528 (e l)) j
      have aux_sym_4184 : ∀ i, aux_sym_360 (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (aux_sym_6279 ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (aux_sym_360.aux_sym_39 univ fun l _ => (aux_sym_360.aux_sym_1783 ((mvpoly_lem_181 _ (some l)).trans (q0 i).aux_sym_377) (aux_sym_9569 i)).mul (h_step_33492 l))).aux_sym_191.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (aux_lem_20870.mem_nhds hx) fun y hy => (eval_eq_of_complex_lem_16 _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (aux_sym_1492 i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (aux_sym_6542 n (fun i => p (.inl i)) (.aux_sym_353 i) j).mono (aux_sym_3490 _ (by omega))
      · exact (aux_sym_4184 i).mono (aux_sym_3490 _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).aux_sym_191.mul (aux_sym_360.aux_sym_39 univ fun o _ =>
          (aux_sym_360.aux_sym_1783 ((mvpoly_lem_181 _ o).trans ((mvpoly_lem_181 _ none).trans (q0 i).aux_sym_377)) (aux_sym_9569 i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (aux_sym_3490 _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [aux_sym_4184 i, (h_step_33492 _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (aux_sym_1492 i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end aux_sym_4729.AuxNs475.AuxNs2689
