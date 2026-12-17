import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.MvPolynomial.MvpolyPolyRingHom59
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs2186.AuxNs5740.Y
open MvPolynomial IntermediateField Set GT AuxNs5378 AuxNs6474 aux_sym_1217.aux_sym_7037 Function
open aux_sym_10583 (aux_sym_407)
open AuxNs (aux_sym_7787)
open Fintype (card)
variable {K σ : Type} [Field K] [Fintype σ] {w : σ → K} {g n : ℕ}

theorem aux_sym_60 {ι : Type} (y : ι → K) [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (j : E →+* K) (x : ι → E), j ∘ x = y ∧ adjoin ℚ (range x) = ⊤ := by
  let E := Subfield.closure (range y)
  let x : ι → E := fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, E.subtype, x, rfl, top_le_iff.1 fun a _ => ?_⟩
  obtain ⟨b, m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (range x)).toSubfield.map E.subtype)).2
    (range_subset_iff.2 fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ m
theorem aux_decl_210 {k ι : Type} [Field k] [Algebra k K] [Finite ι] {y : ι → K} (top : adjoin k (range y) = ⊤) :
    ∃ (r : ℕ) (φ : Fin r → ι), IsTranscendenceBasis k (y ∘ φ) := by
  have := isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range y))⟩
  obtain ⟨T, hT, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset hT).to_subtype
  choose φ hφ using fun i => hT ((Finite.equivFin T).symm i).2
  exact ⟨_, φ, (funext hφ : y ∘ φ = (↑) ∘ (Finite.equivFin T).symm) ▸ (isTranscendenceBasis_equiv _).2 b⟩
theorem aux_lem_28184 {A B ι : Type} [Field A] [CharZero A] [Field B] [CharZero B] (j : A →+* B) (x : ι → A) (P : MvPolynomial ι ℚ) :
    aeval (j ∘ x) P = 0 ↔ aeval x P = 0 := by
  rw [show aeval (j ∘ x) P = j (aeval x P) from (comp_aeval_apply x j.toRatAlgHom P).symm, map_eq_zero]

variable [Algebra aux_sym_7787 K]
theorem aux_lem_18428 (ids : auxDef_7507) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (s : AuxNs1704 g w) (top : adjoin aux_sym_7787 (range w) = ⊤) (gt : auxDef_13048 aux_sym_7787 K) (e : Fin (card σ) ≃ σ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin n → Fin (card σ)) (j : E →+* K), j ∘ x = w ∘ e ∧
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, aux_sym_9536 (U 40 (g + g)) (x ∘ T) (x b)) ∧ auxDef_13048 ℚ E ∧
      IsTranscendenceBasis aux_sym_7787 (w ∘ e ∘ T) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  obtain ⟨E, _, _, j, x, hx, aux_sym_4382⟩ := aux_sym_60 (w ∘ e)
  obtain ⟨n, T, b⟩ := aux_decl_210 (y := w ∘ e) (by rwa [e.surjective.range_comp])
  have le := Fintype.card_le_of_injective T (Injective.of_comp b.1.injective)
  rw [Fintype.card_fin (card σ)] at le
  have sz : ∀ b, aux_sym_9536 (U 40 (g + g)) (x ∘ T) (x b) := fun l => by
    obtain ⟨H, h0, h1, h2⟩ := ((ids K σ (Fin n) (g + g) (add_le_add s.1 (le.trans s.1)) w _ b.1).2.2 (s.mono le_self_add)
      (range_comp_subset_range (e ∘ T) w) (e l) (mem_algebraicClosure_iff.2 (b.isAlgebraic_field.isAlgebraic _))).2
    refine ⟨H, h0, h1, (map_eq_zero j).1 ((comp_aeval_apply _ j.toIntAlgHom H).trans (Eq.trans ?_ h2))⟩
    congr 2
    ext o
    cases o
    exacts [congrFun hx _, congrFun hx _]
  have i : AlgebraicIndependent ℚ (x ∘ T) := .of_comp j.toRatAlgHom (by
    rw [show j.toRatAlgHom ∘ x ∘ T = (w ∘ e) ∘ T from congrArg (· ∘ T) hx]
    exact b.1.restrictScalars (algebraMap ℚ aux_sym_7787).injective)
  have tb : IsTranscendenceBasis ℚ (x ∘ T) := i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin ℚ (range (x ∘ T))) E).restrictScalars ℚ)).2
      (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (of_not_not fun c => ?_))) (aux_sym_4382.ge trivial))⟩)
  · refine ⟨E, _, inferInstance, n, x, T, j, hx, aux_sym_4382, tb, sz, aux_sym_9054 ℚ aux_sym_7787 K E j.toRatAlgHom (show FG ⊤ from aux_sym_4382 ▸ fg_adjoin_of_finite (finite_range x))
      ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨x (e.symm l), by simpa using congrFun hx (e.symm l)⟩))),
        b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg⟩ gt, b⟩
  · obtain ⟨H, h0, -, h2⟩ := sz l
    exact h0 ((((i.option_iff_transcendental _).2 c).restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h2)

theorem aux_decl_200 (ids : auxDef_7507) (aux_sym_9054 : aux_sym_9017.AuxNs5791) (s : AuxNs1704 g w) (gt : auxDef_13048 aux_sym_7787 (adjoin aux_sym_7787 (range w))) (nb : adjoin aux_sym_7787 (range w) ≠ ⊥)
    (e : Fin (card σ) ≃ σ) : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin (n + 1) → Fin (card σ)),
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, aux_sym_9536 (U 40 (g + g)) (x ∘ T) (x b)) ∧ auxDef_13048 ℚ E ∧
      AlgebraicIndependent aux_sym_7787 (w ∘ e ∘ T) ∧ ∀ y : σ → aux_sym_7787, aux_sym_407 aux_sym_7787 w ≤ aux_sym_407 aux_sym_7787 y → ∀ (F : Type) [Field F] [CharZero F] (φ : F →+* aux_sym_7787)
        (y' : Fin (card σ) → F), φ ∘ y' = y ∘ e → aux_sym_407 ℚ x ≤ aux_sym_407 ℚ y' := by
  let A := adjoin aux_sym_7787 (range w)
  let u : σ → A := fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin aux_sym_7787 (range u) = ⊤ := lift_injective A (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have id : aux_sym_407 aux_sym_7787 u = aux_sym_407 aux_sym_7787 w := Ideal.ext fun P => (map_eq_zero_iff A.val Subtype.val_injective).symm.trans
    (Eq.congr_left (comp_aeval_apply u A.val P))
  obtain ⟨E, _, _, n, x, T, j, hx, a1, a2, a3, aux_sym_6438, b⟩ := aux_lem_18428 ids aux_sym_9054 (w := u) ⟨s.1, id ▸ s.2⟩ top gt e
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 A).injective
  cases n with
  | zero =>
    have := b.isEmpty_iff_isAlgebraic.1 inferInstance
    refine (nb (eq_bot_iff.2 fun a m => ?_)).elim
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := aux_sym_7787) (K := A)).2 ⟨a, m⟩
    exact IntermediateField.mem_bot.2 ⟨c, congrArg Subtype.val e⟩
  | succ n =>
    refine ⟨E, _, inferInstance, n, x, T, a1, a2, a3, aux_sym_6438, b.1.map' (f := A.val) Subtype.val_injective, fun y h F _ _ φ y' e' P p => ?_⟩
    have := (id.trans_le h) (x := rename e (map (algebraMap ℚ aux_sym_7787) P)) (by
      change aeval u _ = 0
      rw [aeval_rename, aeval_map_algebraMap, ← hx]
      exact (aux_lem_28184 j x P).2 p)
    change aeval y _ = 0 at this
    rw [aeval_rename, aeval_map_algebraMap, ← e'] at this
    exact (aux_lem_28184 φ y' P).1 this

theorem aux_sym_62 (aux_sym_5331 : auxDef_4762) (h_step_40174 : mvpolyIdealOptionDef) {f : Fin (n + 1) → σ} (i : AlgebraicIndependent aux_sym_7787 (w ∘ f)) (c : card σ ≤ g) :
    ∃ P ∉ aux_sym_407 aux_sym_7787 w, AuxNs30 (U 4 g) P ∧ ∀ y : σ → aux_sym_7787, (aux_sym_6190 g (y ∘ f) ∨ AuxStruct196 (U 1 g) (y (f 0))) → eval y P = 0 := by
  have aux_sym_8407 : g + 65536 ≤ U 1 g := aux_le_lem_7045 0 g
  have aux_sym_6691 : g + 65536 ≤ U 2 g := aux_le_lem_7045 1 g
  have aux_sym_4494 := Injective.of_comp i.injective
  obtain ⟨P, p1, p2, aux_sym_838⟩ := ((h_step_40174 K σ Empty (U 2 g) (by simp; omega)).2.2.1 (aux_sym_407 aux_sym_7787 w) (RingHom.ker_isPrime _)).1
  refine ⟨P, p1, p2.mono (aux_sym_604 le_rfl), fun y h => ?_⟩
  suffices ∃ Q ≠ 0, AuxNs30 (U 2 g) Q ∧ aeval (y ∘ f) Q = 0 by
    obtain ⟨Q, q0, aux_sym_1323, aux_sym_1492⟩ := this
    obtain ⟨R, rfl⟩ := aux_sym_838 (rename f Q) (fun c => q0 (i.eq_zero_of_aeval_eq_zero Q ((aeval_rename _ _ _).symm.trans c))) (aux_sym_1323.aux_sym_9758 (by omega) aux_sym_4494)
    rw [map_mul, eval_rename, ← coe_aeval_eq_eval]
    exact mul_eq_zero_of_left aux_sym_1492 _
  have le := (Fintype.card_le_of_injective f aux_sym_4494).trans c
  rcases h with ⟨H, h0, h1, h2⟩ | h
  · exact ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ aux_sym_7787).injective_int)).2 h0,
      ((aux_sym_5331 K _ Empty g (by simpa using le)).2.2.1 H h1).mono (by omega), by rwa [aeval_map_algebraMap]⟩
  · have := ((aux_sym_5331 K (Fin (n + 1)) (Fin 2) (U 1 g) (by rw [Fintype.card_fin 2]; omega)).2.1 ![C (y (f 0)), monomial (Finsupp.single 0 1) ((-1 : ℤ) : aux_sym_7787)]
      (Fin.forall_fin_two.2 ⟨mvpoly_lem_295 (by omega) h, aux_lem_8133 (by omega) (aux_lem_14828 (by simp; omega)) (by simp; omega)⟩)).1
    refine ⟨_, fun c => ?_, this.mono (aux_sym_604 le_rfl), by simp [eval_monomial]⟩
    simpa [eval_monomial] using congrArg (MvPolynomial.eval fun _ => y (f 0) + 1) c

theorem aux_sym_1319 (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* aux_sym_7787), Module.finrank ℚ F ≤ U 1 g ∧
    (NumberField.discr F).natAbs ≤ U 1 g ∧ (∀ a ∈ aux_sym_789 g, ∃ b, φ b = a) ∧ ∀ b (c : ℕ), g ≤ c → Height.logHeight₁ b ≤ c → AuxStruct196 (U 1 c) (φ b) := by
  obtain ⟨i, a, b⟩ := (aux_sym_373 g).2.2.2.2.2.2
  refine ⟨aux_sym_789 g, _, i, (aux_sym_789 g).subtype, a.trans (aux_le_lem_5916 (aux_le_lem_2112 0 _)), b.trans (aux_le_lem_5916 (aux_le_lem_2112 0 _)), fun a m => ⟨⟨a, m⟩, rfl⟩,
    fun x c l h => ((aux_sym_373 c).2.2.1 _ (aux_le_lem_3194 l x.2) ?_).mono (aux_le_lem_5916 (aux_le_lem_2112 0 _))⟩
  have e : AuxNs5292.aux_decl_69 x.1 = Height.logHeight₁ x / Module.finrank ℚ (aux_sym_789 g) := AuxNs5292.aux_sym_6541.finrank_eq_lem_77 ⟨aux_sym_789 g, i.to_finiteDimensional⟩ x
  exact e.trans_le ((div_le_self (Height.zero_le_logHeight₁ x) (Nat.one_le_cast.2 Module.finrank_pos)).trans h)
end AuxNs2186.AuxNs5740.Y
