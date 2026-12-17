import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyCard
import Proofs.Valuation.ValuationMvpolyPoly3
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AuxNs3482.B
open MvPolynomial aux_sym_1217.aux_sym_7037 aux_sym_1217.AuxNs333 Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem aux_lem_8377 (h : aux_sym_388 g P) (l : g ≤ g' := by omega) : aux_sym_388 g' P := (aux_sym_3452 σ σ g g' P P).1 l h
theorem aux_sym_768 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ 0 0 0 0).2.2.1 i
theorem aux_sym_10347 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ g 0 0 0).2.2.2.1 m h
theorem aux_sym_3389 : aux_sym_388 g (0 : MvPolynomial σ ℤ) := (aux_sym_3452 σ σ g 0 0 0).2.1
theorem aux_sym_8407 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := aux_sym_10347 Nat.one_le_two_pow
theorem aux_lem_2348 (h : aux_sym_388 g P) (h' : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (aux_sym_3452 σ σ g 0 P _).2.2.2.2.2.1 h ((aux_sym_3452 σ σ g 0 Q 0).2.2.2.2.1 h')
theorem aux_sym_1517 (h : aux_sym_388 g P) (h' : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := (aux_sym_3452 σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem aux_lem_31030 (h : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) := (aux_sym_3452 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem coeff_of_mvpoly_option_lem {R : MvPolynomial (Option σ) ℤ} (h : aux_sym_388 g R) (j) : aux_sym_388 g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((aux_sym_3452 σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem aux_sym_3986 {f : σ → τ} (i : f.Injective) (h : aux_sym_6190 g (t ∘ f)) (l : g ≤ g') : aux_sym_6190 g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, aux_lem_8377 (aux_lem_31030 b f), (aeval_rename _ _ _).trans c⟩
theorem aux_sym_10828 (h : aux_sym_6190 g t) (l : g ≤ g') : aux_sym_6190 g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, aux_lem_8377 b, c⟩
theorem aux_lem_1877 (i : τ) [Nontrivial A] (l : 1 ≤ g) : AuxNs6360 g t (t i) := ⟨X i, 1, aux_lem_8377 (aux_sym_768 i), aux_sym_8407, by simp, by simp⟩
theorem aux_lem_6435 (f : σ → τ) {a} (h : AuxNs6360 g (t ∘ f) a) (l : g ≤ g') : AuxNs6360 g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, aux_lem_8377 (aux_lem_31030 a f), aux_lem_8377 (aux_lem_31030 b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : auxDef_3761 := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := aux_decl_128 γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), aux_lem_8377 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := aux_sym_9845 Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (aux_iff_lem_877.2 i)
  · rwa [← aux_sym_5461, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← aux_sym_5461, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem AuxStruct302.aux_decl_413 (F : AuxStruct302 g y w) (q : ∀ i, AuxNs6360 k (Sum.elim y w) (u i)) (aux_sym_3824 : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : aux_sym_6190 (auxDef_6344 M (k + 2)) u := by
  choose H H0 aux_sym_5258 aux_sym_9913 using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (aux_sym_376 H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact aux_lem_8377 (aux_lem_31030 (aux_sym_5258 l) _)
    · exact aux_lem_8377 (aux_lem_2348 (aux_sym_1517 (aux_lem_31030 (coeff_of_mvpoly_option_lem (aux_sym_5258 l) _) _) (aux_sym_768 _)) aux_sym_8407)
    · exact aux_lem_2348 (aux_sym_1517 (aux_lem_31030 (hb i) _) (aux_sym_768 _)) (aux_lem_8377 (aux_lem_31030 (ha i) _))
    · exact aux_lem_2348 (aux_sym_1517 (aux_lem_31030 (hb i) _) (aux_sym_768 _)) aux_sym_8407)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using card_le_of_aeval_lem s i)
  exact ⟨μ, o, m, h L u (option_aeval_iff_lem.2 ⟨y, w, fun l => ⟨aux_sym_9913 l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem AuxStruct302.aux_sym_242 (F : AuxStruct302 g y w) (q : ∀ i, AuxNs6360 k w (u i)) (aux_sym_3824 : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    aux_sym_6190 (auxDef_6344 (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := aux_lem_20612 (aux_iff_lem_877.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.aux_decl_413 (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [aux_lem_1877 (t := Sum.elim y w) (.inl t) (by omega), aux_lem_6435 (t := Sum.elim y w) .inr (q l) le_rfl]) aux_sym_3824.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (aux_sym_3452 T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, aux_decl_4 i e a⟩

theorem aux_sym_299 : auxDef_9491 := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine aux_sym_10828 (F.aux_decl_413 (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [aux_lem_6435 (t := Sum.elim y w) .inr q (by omega), aux_lem_1877 (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
    unfold auxDef_6344
    exact aux_decl_769 8 0 (.pow (.add (.add (.add (.add x .aux_sym_373) .aux_sym_373) (.add (.mul .aux_sym_373 x) .aux_sym_373)) .aux_sym_373)
      (.mul .aux_sym_373 (.pow (.add (.add (.mul .aux_sym_373 x) .aux_sym_373) .aux_sym_373) .aux_sym_373)))

end AuxNs3482.B
