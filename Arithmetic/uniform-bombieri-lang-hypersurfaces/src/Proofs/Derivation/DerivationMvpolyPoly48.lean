import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.MvPolynomial.MvpolyPolyLocalization5
import Proofs.MvPolynomial.MvpolyPolyRingHom59
import Proofs.MvPolynomial.MvpolyOptionAevalIff
import Proofs.MvPolynomial.MvpolyPolyFinset15
import Proofs.IntermediateField.IntermediateFieldMvpolyFinset4
import Proofs.MvPolynomial.MvpolyPolyRingHom57
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq24
set_option autoImplicit false
open MvPolynomial aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open AuxNs3482 (aux_decl_769 aux_sym_8093 aux_le_lem_4708 aux_le_lem_10082 aux_le_lem_5015)
open AuxNs3482.B.Z (aux_lem_8377 aux_sym_768 aux_sym_10347 aux_sym_8407 aux_lem_2348 aux_sym_1517 aux_lem_31030 coeff_of_mvpoly_option_lem aux_sym_5461 aeval_of_mvpoly_option_lem_5)
open Fintype (card)
open scoped Classical
noncomputable section
namespace AuxNs5378.K
namespace aux_sym_7951

variable {ι σ κ : Type} {g g' : ℕ}
theorem aeval_of_mvpoly_lem_15 {P : MvPolynomial σ ℤ} (b : aux_sym_388 g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, aux_sym_388 g' (f i)) :
    aux_sym_388 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := AuxNs3482.aux_sym_3452 σ κ g g' P P
  exact k b f h
theorem card_sum_of_mvpoly_lem_2 [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, aux_sym_388 g (f i)) :
    aux_sym_388 (g + card κ) (∑ i, f i) ∧ aux_sym_388 (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := AuxNs3482.aux_sym_3452 σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem coeff_of_mvpoly_lem_6 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : aux_sym_388 g R) (m : σ →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := AuxNs3482.aux_sym_3452 σ κ g g 0 0
  exact k R b m
theorem aux_sym_4440 {P : MvPolynomial σ ℤ} (b : aux_sym_388 g P) : aux_sym_388 g (-P) ∧ ∀ i, aux_sym_388 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := AuxNs3482.aux_sym_3452 σ σ g g P P
  exact ⟨k b, k' b⟩
theorem aux_decl_148 (g : ℕ) : g + 65536 ≤ AuxNs3482.T 0 g := le_rfl
theorem aux_decl_162 (k g : ℕ) : 1 ≤ AuxNs3482.T k g := le_trans (by decide : 1 ≤ 65536) (AuxNs3482.aux_lem_30024 k g)
theorem aux_sym_8463 {k a : ℕ} (h : a ≤ AuxNs3482.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (aux_le_lem_5916 (c := 0) (aux_le_lem_2112 0 g) e)
theorem aux_decl_268 (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : AuxNs3482.T j (AuxNs3482.T k g) ≤ AuxNs3482.T n g := AuxNs3482.aux_decl_548 (aux_le_lem_10082 le_rfl) h le_rfl
theorem aux_lem_9971 {a : aux_sym_7787} (h : AuxStruct196 g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := AuxNs3705.poly_aeval_iff_lem_2.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem aux_lem_21553 {P : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g P) : 1 ≤ g := aux_lem_9971 (h.2 0)

def aux_sym_7322 (g : ℕ) : Finset aux_sym_7787 := (AuxNs3705.aux_sym_4293 g).choose
theorem aux_iff_lem_362 {a : aux_sym_7787} : a ∈ aux_sym_7322 g ↔ AuxStruct196 g a := (Set.ext_iff.1 (AuxNs3705.aux_sym_4293 g).choose_spec.1 a).symm
theorem card_le_lem_139 : card (aux_sym_7322 g) ≤ AuxNs3482.T 10 g := (Fintype.card_coe _).trans_le (AuxNs3705.aux_sym_4293 g).choose_spec.2
theorem aux_sym_13 [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ aux_sym_7322 g) ≤ AuxNs3482.T 11 g :=
  Fintype.card_sum.trans_le (aux_decl_769 1 10 (.add (.aux_decl_256 (aux_sym_8093 10 c)) (.aux_decl_256 card_le_lem_139)))
theorem aux_sym_5871 [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g Q) : ∃ P : MvPolynomial (σ ⊕ aux_sym_7322 g) ℤ,
    aux_sym_388 (AuxNs3482.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra aux_sym_7787 B] (ξ : σ → B),
      aux_sym_3994 (Sum.elim ξ fun n : aux_sym_7322 g => algebraMap aux_sym_7787 B n) P = aeval ξ Q := by
  have x : ∀ {j}, AuxNs3482.Le j (AuxNs3482.T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, aux_iff_lem_362.2 (h.2 m)⟩),
    aux_lem_8377 (aux_sym_6047.aux_sym_2836 fun m k => aux_sym_6047.aux_sym_2756 m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (aux_sym_6047.aux_decl_429 h.1) _).trans
      (aux_decl_769 4 0 (.add (.add x .aux_sym_373) (.pow (.add x .aux_sym_373) (x.aux_sym_224 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem of_mvpoly_card_lem_9 [Fintype ι] {c : ι → aux_sym_7787} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, AuxStruct196 g (c i)) (b : aux_sym_388 g H) :
    AuxStruct196 (AuxNs3482.T 20 g) (aux_sym_3994 c H) :=
  AuxNs4861.aux_sym_225.2 ((AuxNs6474.aux_sym_299 aux_sym_7787 Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => AuxNs4861.aux_sym_225.1 (h i)).2.1 _
    ⟨H, 1, b, aux_sym_8407, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem aux_sym_8214 [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ aux_sym_7787} (c : card κ ≤ g) (b : aux_sym_388 g H)
    (h : ∀ i, AuxNs30 g (f i)) : AuxNs30 (AuxNs3482.T 31 g) (aux_sym_3994 f H) := by
  refine ⟨(mvpoly_le_lem_312 f H fun i => (h i).1).trans (aux_decl_769 1 0 (.mul (.aux_decl_256 (aux_sym_8093 0 b.1)) (.aux_decl_256 (aux_le_lem_4708 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => aux_sym_5871 c (h i)
  have r : aux_sym_3994 f H = aux_sym_3994 (Sum.elim X fun n : aux_sym_7322 g => algebraMap aux_sym_7787 (MvPolynomial κ aux_sym_7787) n) (aeval F H) :=
    (congrArg (fun c => aux_sym_3994 c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (aeval_eq_of_mvpoly_lem_202 _ F H).symm
  rw [r, mvpoly_alg_hom_eq_lem_38 (fun n : aux_sym_7322 g => (n : aux_sym_7787))]
  exact (of_mvpoly_card_lem_9 card_le_lem_139 (fun n => (aux_iff_lem_362.1 n.2).mono (aux_le_lem_4708 10 g)) (coeff_of_mvpoly_lem_6 (aux_lem_8377 (aeval_of_mvpoly_lem_15 b hF)
    (aux_decl_769 2 4 (.add (.aux_decl_256 (aux_le_lem_4708 4 g)) (.mul (.aux_decl_256 (aux_le_lem_4708 4 g)) (.aux_decl_256 le_rfl))))) m)).mono (aux_decl_268 20 10 31)
theorem of_mvpoly_card_lem [Fintype σ] [Fintype κ] {P : MvPolynomial σ aux_sym_7787} {f : σ → MvPolynomial κ aux_sym_7787} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : AuxNs30 g P) (hf : ∀ i, AuxNs30 g (f i)) : AuxNs30 (AuxNs3482.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := aux_sym_5871 c h
  have : AuxNs30 (AuxNs3482.T 31 (AuxNs3482.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine aux_sym_8214 (aux_sym_8093 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (aux_le_lem_4708 4 g), (mvpoly_lem_295 (aux_lem_21553 h) (aux_iff_lem_362.1 n.2)).mono (aux_le_lem_4708 4 g)]
  exact this.mono (aux_decl_268 31 4 36)
theorem of_mvpoly_card_lem_18 [Fintype σ] {P : MvPolynomial σ aux_sym_7787} {f : σ → MvPolynomial σ aux_sym_7787} (c : card σ ≤ g) (h : AuxNs30 g P)
    (hf : ∀ i, AuxNs30 g (f i)) (b : ℕ) : AuxNs30 ((AuxNs6474.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := AuxNs6474.aux_sym_2349 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (of_mvpoly_card_lem (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (AuxNs6474.aux_le_lem_1850 0 (by omega) le_rfl)
theorem aux_lem_32971 {P : MvPolynomial σ aux_sym_7787} (h : AuxNs30 g P) (i : σ) : AuxNs30 (AuxNs3482.T 21 g) (pderiv i P) := by
  refine ⟨(aux_decl_266 P i).1.trans (aux_sym_8093 21 h.1), fun m => ?_⟩
  have := aux_decl_148 g
  obtain e | ⟨m', n, l, e⟩ := (aux_decl_266 P i).2 m
  · rw [e]; exact aux_lem_28408 (aux_decl_162 _ _)
  · rw [e]
    exact (of_mvpoly_card_lem_9 (g := AuxNs3482.T 0 g) (Fintype.card_unit.trans_le (aux_decl_162 _ _)) (fun _ => (h.2 m').mono (aux_le_lem_4708 0 g)) (aux_lem_8377 (aux_sym_1517 (aux_sym_768 ())
      (aux_sym_10347 (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (aux_decl_268 20 0 21)
theorem aux_lem_28422 {H : MvPolynomial σ ℤ} (b : aux_sym_388 g H) : AuxNs30 (g + 2) (map (algebraMap ℤ aux_sym_7787) H) :=
  ⟨(mvpoly_le_of_ring_hom_lem _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), aux_sym_10735 _, aux_lem_2348 (g := g + 1) (aux_lem_8377 (aux_sym_768 ()) (by omega))
    (aux_lem_8377 (aux_sym_10347 ((aux_le_lem_2551 H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem mvpoly_le_of_card_lem [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ aux_sym_7787 | AuxNs30 g P}.encard ≤ (AuxNs3482.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ aux_sym_7787 | AuxNs30 g P} ⊆ (fun H => aux_sym_3994 (Sum.elim X fun n : aux_sym_7322 g => algebraMap aux_sym_7787 (MvPolynomial σ aux_sym_7787) n) H) ''
      {H | aux_sym_388 (AuxNs3482.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := aux_sym_5871 c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((AuxNs3482.B.AuxNs3579.aux_sym_1184 _ _).trans (Nat.cast_le.2
    (aux_le_lem_10082 (k := 12) (aux_decl_769 1 11 (.add (.aux_decl_256 (aux_le_lem_5015 (by omega) le_rfl)) (.aux_decl_256 (aux_sym_13 c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : aux_sym_9536 g (φ ∘ t) (φ β)) : aux_sym_6190 g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [aux_sym_5461, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := aux_lem_9450 _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((aeval_of_mvpoly_option_lem_5 β t H).trans e')
  exact ⟨_, a, coeff_of_mvpoly_option_lem b j, (aux_sym_5461 ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent aux_sym_7787 y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem aux_lem_3669 : ¬ aux_sym_6190 g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ aux_sym_7787).injective_int) P e)
include c
theorem alg_hom_le_lem_41 : (1 ≤ g → ∀ t, aux_sym_1601 y g (y t)) ∧ ∀ a, AuxStruct196 g a → aux_sym_1601 y g (algebraMap aux_sym_7787 K a) :=
  (AuxNs6474.aux_sym_299 K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem aux_sym_4176 [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, aux_sym_1601 y g (w l)) {a : K} (h : AuxNs7 g w a) : aux_sym_1601 y (AuxNs3482.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, aux_sym_9583, aux_sym_2418⟩ := aux_sym_5871 c' hp
  obtain ⟨Q, bQ, aux_sym_1855⟩ := aux_sym_5871 c' hq
  rw [← aux_sym_1855 K w] at n e
  rw [← aux_sym_2418 K w] at e
  refine ((AuxNs6474.aux_sym_299 K κ (σ ⊕ aux_sym_7322 g) (AuxNs3482.T 11 g) y (Sum.elim w fun n : aux_sym_7322 g => algebraMap aux_sym_7787 K n) i (aux_sym_8093 11 c) (aux_sym_13 c') ?_).2.1 a
    ⟨P, Q, aux_lem_8377 aux_sym_9583 (aux_le_lem_5015 (by omega) le_rfl), aux_lem_8377 bQ (aux_le_lem_5015 (by omega) le_rfl), n, e⟩).mono (aux_decl_268 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (aux_le_lem_4708 11 g), ((alg_hom_le_lem_41 i c).2 _ (aux_iff_lem_362.1 n.2)).mono (aux_le_lem_4708 11 g)]
theorem aux_sym_5614 : {a | aux_sym_1601 y g a}.encard ≤ (AuxNs3482.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := AuxNs4765.aux_sym_4293 (c := g) (aux_lem_3669 i)
  have x : ∀ {j}, AuxNs3482.Le j (AuxNs3482.T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have a : g + card (Option κ) ≤ AuxNs3482.T 2 g := by
    rw [Fintype.card_option]; exact aux_decl_769 2 0 (.add x (.add (x.aux_sym_224 c) .aux_sym_373))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (aux_decl_769 1 11 (.mul (.aux_decl_256 (aux_le_lem_10082 (j := 8) (k := 2) a)) (.aux_decl_256 (aux_le_lem_4708 11 g))))
theorem aux_sym_5143 {a : K} (h : aux_sym_1601 y g a) (δ : Derivation aux_sym_7787 K K) (hδ : ∀ t, aux_sym_1601 y g (δ (y t))) : aux_sym_1601 y (AuxNs3482.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  obtain ⟨ρ, b, e, n⟩ := AuxNs3482.B.AuxNs3579.aux_sym_947 K κ y a g (aux_lem_3669 i) h.2
  have x : ∀ {j}, AuxNs3482.Le j (AuxNs3482.T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have aux_sym_647 : AuxNs3482.Le 4 (AuxNs3482.T 0 g) (2 * (2 ^ g * g)) := .mul .aux_sym_373 (.mul (.pow .aux_sym_373 x) x)
  have k := aux_sym_10004.aux_sym_10866.aux_decl_49 δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((AuxNs6474.aux_sym_299 K κ (Option κ ⊕ κ) (AuxNs3482.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (aux_sym_8093 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      aux_lem_8377 (aux_sym_4440 (card_sum_of_mvpoly_lem_2 fun t => aux_sym_1517 (aux_sym_768 _) (aux_lem_31030 ((aux_sym_4440 b).2 _) _)).1).1 (aux_decl_769 6 0 (.add (.add .aux_sym_373 aux_sym_647) (x.aux_sym_224 c))),
      aux_lem_8377 (aux_lem_31030 ((aux_sym_4440 b).2 _) _) (aux_decl_769 4 0 aux_sym_647), by rw [aeval_rename]; exact n, ?_⟩).mono (aux_decl_268 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact aux_decl_769 2 0 (.add (.add (x.aux_sym_224 c) .aux_sym_373) (x.aux_sym_224 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (aux_le_lem_4708 6 g), (alg_hom_le_lem_41 i (aux_sym_8093 6 c)).1 (aux_decl_162 _ _) t, (hδ t).mono (aux_le_lem_4708 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem of_mvpoly_card_lem_20 [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ aux_sym_7787} (o : P ≠ 0) (h : AuxNs30 g P) (e : aeval z P = 0) :
    aux_sym_6190 (AuxNs3482.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := aux_sym_4111 aux_sym_7787 σ
  have := aux_decl_148 g
  have s := (aux_sym_4176 i (aux_sym_8093 0 c) (aux_sym_8093 0 c) ((alg_hom_le_lem_41 i (aux_sym_8093 0 c)).1 (aux_decl_162 _ _)) (aeval_lem_68 (h.mono (aux_le_lem_4708 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ aux_sym_7787 →ₐ[aux_sym_7787] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact aux_lem_9357 (aux_decl_268 32 0 33) r
end aux_sym_7951
open aux_sym_7951
theorem aux_lem_27874 : auxDef_4762 := fun K σ κ _ _ _ _ g c => by
  have h_step_11504 : card σ ≤ g := by omega
  have h_step_21435 : card κ ≤ g := by omega
  have := aux_decl_148 g
  refine ⟨fun P h => ⟨fun e => ⟨(aux_decl_427 P e).trans h.1, fun m => ?_⟩, fun i => (aux_lem_32971 h i).mono (aux_sym_8463 le_rfl),
    fun f hf => (of_mvpoly_card_lem h_step_11504 h_step_21435 h hf).mono (aux_sym_8463 le_rfl), fun f hf b l => (of_mvpoly_card_lem_18 h_step_11504 h hf b).mono
      ((AuxNs6474.aux_lem_28344 0 (by omega) le_rfl).trans (aux_le_lem_7966 (c := 0) (aux_le_lem_2112 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => aux_lem_28422 b, (mvpoly_le_of_card_lem h_step_11504).trans (Nat.cast_le.2 (aux_sym_8463 le_rfl)),
    (aux_sym_9569 (mvpoly_le_of_card_lem h_step_11504) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (aux_sym_8463 (k := 23) (aux_decl_769 2 21 (.pow .aux_sym_373 (.aux_decl_256 le_rfl))))),
    fun z ⟨P, o, h, e⟩ => aux_lem_9357 (aux_sym_8463 le_rfl) (of_mvpoly_card_lem_20 h_step_11504 o h e), fun y i => ⟨(aux_sym_5614 i h_step_21435).trans (Nat.cast_le.2 (aux_sym_8463 le_rfl)),
      fun w hw => ⟨fun a h => (aux_sym_4176 i h_step_21435 h_step_11504 hw h).mono (aux_sym_8463 le_rfl), fun δ hδ l => (aux_sym_5143 i h_step_21435 (hw l) δ hδ).mono (aux_sym_8463 le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, aux_lem_28408 (aux_lem_21553 h)]
  · rw [eq_of_mvpoly_lem_262]
    exact (of_mvpoly_card_lem (aux_sym_8093 0 h_step_11504) (aux_sym_8093 0 h_step_21435) (h.mono (aux_le_lem_4708 0 g)) fun i => aux_sym_10128 (by omega) _).mono (aux_sym_8463 (aux_decl_268 36 0 37))
  · rw [← mvpoly_coeff_eq_lem_61 (κ := σ)]
    exact ((of_mvpoly_card_lem h_step_11504 h_step_11504 h fun i => mvpoly_lem_295 (aux_lem_21553 h) (ha i)).2 0).mono (aux_sym_8463 le_rfl)
  · rw [← (sum_prod_eq_lem_38 f).1]
    exact (aux_sym_8214 (aux_sym_8093 0 h_step_11504) (aux_lem_8377 (card_sum_of_mvpoly_lem_2 aux_sym_768).1 (by omega)) fun l => (hf l).mono (aux_le_lem_4708 0 g)).mono (aux_sym_8463 (aux_decl_268 31 0 32))
  · rw [← (sum_prod_eq_lem_38 f).2]
    exact (aux_sym_8214 h_step_11504 (aux_lem_8377 (card_sum_of_mvpoly_lem_2 aux_sym_768).2 (by omega)) hf).mono (aux_sym_8463 le_rfl)
end AuxNs5378.K
