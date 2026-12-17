import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom6
import Proofs.Submodule.SubmoduleIdealEventually

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.aux_sym_8426
open MvPolynomial IntermediateField aux_sym_10725
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : AuxStruct217 k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem aux_le_lem_3765 (hS : S.AuxNs5212) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.aux_decl_367 l D) ∧ 0 < S.aux_decl_367 l D ∧
    S.aux_decl_367 l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.aux_decl_367 l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.aux_lem_24541 hS l h h'
  have : S.aux_decl_367 l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem aux_iff_lem_1773 (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.AuxNs190 (S.push^[l] D) ↔ S.AuxNs190 D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.iff_of_ideal_lem_6 ih.1 ih.2.1).trans ih.2.2⟩
theorem aux_eq_lem_13999 (hS : S.AuxNs5212) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.aux_decl_367 (a + b) D = S.aux_decl_367 a D * S.aux_decl_367 b (S.push^[a] D) ∧ S.aux_decl_367 0 D = 1 := by
  have hp := aux_iff_lem_1773 h h' a
  refine ⟨(aux_le_lem_3765 hS _ h h').2.2.2 _ (S.aux_lem_24896 hS (aux_le_lem_3765 hS a h h').1 (aux_le_lem_3765 hS b hp.1 hp.2.1).1), ?_⟩
  have := aux_le_lem_3765 hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem aux_sym_8037 {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  aux_sym_321 hO ht (aeval_of_mvpoly_lem_49 t P)
omit [IsAlgClosed k] in
theorem aux_lem_21873 (h : auxDef_1495 O x D) (l : ℕ) : auxDef_1495 O (S.aux_sym_387^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => aux_sym_8037 ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem aux_eq_lem_12102 (h : S.auxDef_4875 y) (b : ℤ) (l : ℕ) : S.aux_sym_387^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem aux_decl_243 (h : S.AuxNs124 y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.aux_sym_387^[l] (y' b) = S.aux_sym_387^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [aux_eq_lem_12102 h.fld_1271, aux_eq_lem_12102 h.fld_2404, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← aux_eq_lem_12102 h.fld_1271,
    ← aux_eq_lem_12102 h.fld_2404, ha]
theorem aux_sym_10118 (h : S.aux_sym_7508 x) (h' : S.aux_sym_7508 x') {l l' : ℕ} (he : S.aux_sym_387^[l] x = S.aux_sym_387^[l'] x') (a : Ω) :
    IsIntegral (aux_sym_5923 k x) a ↔ IsIntegral (aux_sym_5923 k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.aux_sym_7508 x → (IsIntegral (aux_sym_5923 k x) a ↔ IsIntegral (aux_sym_5923 k (S.aux_sym_387^[l] x)) a) := fun x l h =>
    ⟨aux_sym_9195 (aux_lem_2082 h l),
      aux_sym_9195 fun j => isIntegral_algebraMap (x := (⟨_, aux_sym_707 x l j⟩ : aux_sym_5923 k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem eventually_filter_eq_of_mvpoly_lem (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.auxDef_4875 w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.aux_sym_387^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, aux_eq_lem_12102 hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem alg_hom_eq_lem_146 [IsAlgClosed Ω] (h_step_54887 : S.aux_sym_9507 Ω) (h : S.auxDef_4875 y) (h' : S.auxDef_4875 y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.auxDef_4875 w → Algebra.IsAlgebraic (aux_decl_204 k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    aux_lem_18200 (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (h_step_54887 _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := aux_eq_lem_4319 (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (eventually_filter_eq_of_mvpoly_lem (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [aux_sym_407, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem eq_of_alg_hom_lem_48 {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : aux_sym_407 k (f ∘ w) = aux_sym_407 k w := by
  ext P
  simp only [aux_sym_407, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem eq_of_alg_hom_lem_123 {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : aux_sym_407 k (τ ∘ w) = aux_sym_407 k w := eq_of_alg_hom_lem_48 (τ : Ω →ₐ[k] Ω) w
theorem of_alg_hom_lem_218 (h : S.auxDef_4875 y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.auxDef_4875 fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (eq_of_alg_hom_lem_123 τ _).trans (h.1 _), fun b => ?_⟩
  show S.aux_sym_387^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [eq_of_alg_hom_lem_267, aux_eq_lem_12102 h]
  congr 2; push_cast; ring
theorem of_alg_hom_lem_43 (hS : S.AuxNs5212) (h : S.AuxNs124 y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.AuxNs124 (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  AuxStruct217.AuxNs124.aux_lem_26693 S hS h (of_alg_hom_lem_218 h.fld_1271 τ c) (of_alg_hom_lem_218 h.fld_2404 τ c) c fun b => by
    rw [← Sum.comp_elim, eq_of_alg_hom_lem_123]
omit [IsAlgClosed k] in
theorem aux_lem_3513 (h : S.auxDef_4875 y) : S.AuxNs124 y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem aux_sym_2927 [IsAlgClosed Ω] (h_step_54887 : S.aux_sym_9507 Ω) (h : S.AuxStruct27 x) (h' : S.AuxStruct27 x') (hc : auxDef_1495 V x D) (hc' : auxDef_1495 O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ AuxNs1162 k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := aux_eq_lem_4319 (k := k) (h.trans h'.symm) (h_step_54887 _ h) (h_step_54887 _ h')
  rw [← hτ] at hc'
  have h0 := (ring_hom_comap_iff_of_mvpoly_lem_3 τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := aux_sym_1573 (V := V) (O := O.comap (τ : Ω →+* Ω)) (aux_sym_5923 k x) (aux_lem_3963 h) (aux_lem_33373 (h_step_54887 _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := aux_lem_22892.1 ha; exact aux_sym_8037 hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := aux_lem_22892.1 ha; exact aux_sym_8037 h0.1 h0.2.1 P)
    (fun a ha aux_sym_6589 => by obtain ⟨P, rfl⟩ := aux_lem_22892.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 aux_sym_6589)))
  refine ⟨τ * ρ, ?_, fun a ha aux_sym_6589 => (aux_iff_lem_1553 _ _ _).2 ((aux_iff_lem_1553 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha aux_sym_6589))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem aux_exists_lem_149 [IsAlgClosed Ω] (h_step_54887 : S.aux_sym_9507 Ω) (h : S.AuxStruct27 x) (hc : auxDef_1495 O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, auxDef_1495 V x D ∧ AuxNs1162 k x V O := by
  obtain ⟨V, hV⟩ := aux_lem_14695 x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := aux_sym_2927 h_step_54887 h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (ring_hom_comap_iff_of_mvpoly_lem_3 τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha aux_sym_6589 => ?_⟩
  have := (aux_iff_lem_1553 _ _ _).1 (h2 _ (aux_sym_221 h3 ha) ((aux_iff_lem_1553 _ _ _).1 aux_sym_6589))
  simpa using this
theorem aux_lem_11204 (h : S.AuxStruct27 x) (ha : Algebra.IsAlgebraic (S.aux_sym_4696 x) Ω) : S.aux_sym_9507 Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.aux_sym_4696 x) (A := Ω)
  have e2 := trdeg_add_eq k (S.aux_sym_4696 x') (A := Ω)
  have aux_sym_7858 : Algebra.trdeg k (S.aux_sym_4696 x) = S.n := (S.aux_iff_lem_112 (aux_lem_16266 h)).1 h
  have aux_sym_755 : Algebra.trdeg k (S.aux_sym_4696 x') = S.n := (S.aux_iff_lem_112 (aux_lem_16266 h')).1 h'
  rw [trdeg_eq_zero (A := Ω), aux_sym_7858] at e1
  rw [aux_sym_755, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem aux_eq_lem_7581 (S : AuxStruct217 k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.aux_lem_7490
  have := aux_eq_lem_10747 w l
  rw [(aux_iff_lem_798 (aux_lem_16266 hw) l).2 hw, hw] at this
  exact this.symm
theorem aux_lem_18361 (hS : S.AuxNs5212) : {c | S.AuxNs190 c ∧ S.AuxNs1192 c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.aux_lem_3393 hS
  exact (S.aux_mem_lem_762 (g := bind₁ S.F Δ) fun h => h1 ((aux_eq_lem_7581 S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem aux_lem_22123 {l l' : ℕ} (h : l ≤ l') : S.aux_sym_3679 O l x ⊆ S.aux_sym_3679 O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem aux_lt_lem_761 [IsAlgClosed Ω] (hS : S.AuxNs5212) (h : S.AuxStruct27 x) (hc : auxDef_1495 V x D) (hc' : auxDef_1495 O x D') (hb : AuxNs1162 k x V O) {l : ℕ}
    (h₁ : x' ∈ S.aux_sym_3679 O l x) (h₂ : x' ∉ S.aux_sym_3679 V l x) : S.aux_decl_367 l D < S.aux_decl_367 l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (aux_sym_5923 k w) (w i) := fun w i => by simpa using aeval_of_mvpoly_lem_49 (k := k) w (X i)
  rw [← (aux_le_lem_3765 hS l (le_of_mvpoly_ideal_lem_9 hc).1 ((aux_lem_16266 h).trans (le_of_mvpoly_ideal_lem_9 hc).2)).1 Ω x V h hc,
    ← (aux_le_lem_3765 hS l (le_of_mvpoly_ideal_lem_9 hc').1 ((aux_lem_16266 h).trans (le_of_mvpoly_ideal_lem_9 hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.aux_lem_16053 l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((aux_sym_10118 hw.1 (aux_lem_16266 h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem alg_hom_eq_lem_350 (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.aux_sym_4696 (τ ∘ x) = (S.aux_sym_4696 x).map (τ : Ω →ₐ[k] Ω) := by
  rw [AuxStruct217.aux_sym_4696, AuxStruct217.aux_sym_4696, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem of_alg_hom_lem_153 (τ : Ω ≃ₐ[k] Ω) (h : S.AuxNs4222 x x' D) : S.AuxNs4222 (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [alg_hom_eq_lem_350] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((ring_hom_comap_iff_of_mvpoly_lem_3 τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((comap_lem_5 _ _ _ _).1 e.le) ((comap_lem_5 _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem of_ideal_lem_35 {C : Set (Ideal S.R)} {i : ℕ} (h : S.aux_sym_311 C (S.push^[i] D)) : S.aux_sym_311 C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end aux_sym_10583.aux_sym_8426
