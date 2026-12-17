import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.MvPolynomial.MvpolyCardCoeff3
set_option autoImplicit false

namespace AuxNs6474
open MvPolynomial aux_sym_1217.aux_sym_7037 aux_sym_1217.AuxNs333 AuxNs3482 AuxNs3482.B.Z
open Fintype (card)
namespace aux_sym_9507
theorem aux_sym_241 {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (auxDef_6344 M k) := by
  unfold auxDef_6344
  exact .pow (Le.mono (.add (.add hk hM) .aux_sym_373) (by omega)) (.mul .aux_sym_373 (.pow (.add hM .aux_sym_373) .aux_sym_373))
theorem aux_sym_9841 {σ : Type} (a b : σ) : aux_sym_388 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem aux_sym_5391 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : aux_sym_6190 g t) : aux_sym_6190 g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (aux_sym_5461 φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def aux_sym_4960 (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem aux_iff_lem_1346 {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (aux_sym_4960 H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, aux_sym_4960, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem aux_sym_196 [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, aux_sym_9536 k y (w l))
    (b : aux_sym_388 k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : aux_sym_9536 (auxDef_6344 M (k + 2)) y a := by
  choose H H0 aux_sym_5258 aux_sym_9913 using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (aux_sym_4960 H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact aux_lem_8377 (aux_lem_31030 b _)
    · exact aux_lem_8377 (aux_lem_31030 (aux_sym_5258 l) _)
    · exact aux_lem_2348 (aux_sym_1517 (aux_lem_31030 (coeff_of_mvpoly_option_lem b _) _) (aux_sym_768 _)) aux_sym_8407
    · exact aux_lem_2348 (aux_sym_1517 (aux_lem_31030 (coeff_of_mvpoly_option_lem (aux_sym_5258 l) _) _) (aux_sym_768 _)) aux_sym_8407)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := aux_iff_lem_1346.1 s
      have := aux_sym_4293 (u := c ∘ some) (aux_iff_lem_877.1 i) (by
        rintro (_ | t)
        exacts [aux_lem_8860 (by rintro _ ⟨l, rfl⟩; exact aux_sym_1293 (p l).1 (p l).2) (aux_sym_1293 q r), aux_sym_3511 ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (aux_iff_lem_1346.2 ⟨w, fun l => ⟨aux_sym_9913 l, lead i (H0 l)⟩, e, n⟩)⟩
end aux_sym_9507

theorem aux_sym_299 : auxDef_9491 := fun L τ κ _ _ _ _ g y w i aux_sym_8299 h_step_21435 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap AuxNs5292.aux_sym_4014 L).injective
  have : Algebra.IsAlgebraic ℤ AuxNs5292.aux_sym_4014 := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have aux_sym_9054 : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent AuxNs5292.aux_sym_4014 u → AlgebraicIndependent ℚ u := fun i =>
    aux_iff_lem_877.2 (i.restrictScalars (algebraMap ℤ AuxNs5292.aux_sym_4014).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  have aux_sym_9616 : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .aux_sym_373 x) .aux_sym_373) .aux_sym_373
  have F : B.AuxStruct302 (2 * g) y w := ⟨aux_sym_9054 i, by omega, fun l => aux_sym_10828 (h l).2 (by omega)⟩
  have aux_sym_638 : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), aux_sym_388 (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → aux_sym_1601 y (T 20 g) a := fun R a j b e n =>
    ⟨aux_sym_8299.trans (aux_le_lem_4708 _ _), aux_sym_10828 (aux_sym_9507.aux_sym_196 (M := 2 * g + 1) (aux_sym_9054 i) (fun l => aux_sym_10828 (h l).2 (by omega)) b e n (by omega))
      (aux_decl_769 (3 + 4 + 2) 0 (aux_sym_9507.aux_sym_241 (aux_sym_9616.aux_sym_224 (by omega)) aux_sym_9616))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨aux_sym_8299.trans (aux_le_lem_4708 _ _), aux_sym_10828 (B.aux_sym_299 L τ κ _ y w a F (aux_lem_6435 (t := w) id q (by omega)))
      (aux_decl_769 (8 + (3 + 1)) 0 (Le.T 8 (aux_sym_9616.aux_sym_224 (by omega))))⟩,
    fun a aux_sym_5892 ⟨_, H, H0, b, e⟩ => aux_sym_638 H a (optionEquivLeft ℤ κ H).natDegree (aux_lem_8377 b) e (lead (aux_sym_9054 aux_sym_5892) H0),
    fun n => aux_sym_10828 (F.aux_sym_242 (u := w) (k := 2 * g + 1) (fun l => aux_lem_1877 l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars AuxNs5292.aux_sym_4014))
      (aux_decl_769 (3 + 4 + 2) 0 (aux_sym_9507.aux_sym_241 (.mul .aux_sym_373 (.mul .aux_sym_373 x)) aux_sym_9616)),
    fun g1 t => ⟨aux_sym_8299, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), aux_lem_8377 (aux_sym_9507.aux_sym_9841 _ _), by simp⟩,
    fun c e => ⟨aux_sym_8299, aux_sym_3986 (f := fun _ : Unit => none) (fun _ _ _ => rfl) (aux_sym_9507.aux_sym_5391 (algebraMap AuxNs5292.aux_sym_4014 L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact aux_sym_638 R a j ((aux_sym_3452 κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((aeval_of_mvpoly_option_lem_5 a w R).symm.trans e) hj
end AuxNs6474
