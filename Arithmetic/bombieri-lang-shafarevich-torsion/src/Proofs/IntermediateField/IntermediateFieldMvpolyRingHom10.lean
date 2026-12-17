import Proofs.MvPolynomial.MvpolyExpCardLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {E : IntermediateField ℚ aux_sym_7787}
def aux_sym_4831 (E : IntermediateField ℚ aux_sym_7787) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap aux_sym_7787 Ω c) = algebraMap aux_sym_7787 Ω c
theorem aux_sym_6736.aux_decl_416 {P : aux_sym_3505 N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : aux_sym_4831 E g)
    (h : aux_sym_6736 P k ξ η) : aux_sym_6736 P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : aux_sym_7787 →+* aux_sym_7787, ∀ c, algebraMap aux_sym_7787 Ω (g₀ c) = g.symm (algebraMap aux_sym_7787 Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 Ω).injective
    haveI : IsScalarTower ℚ aux_sym_7787 Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal aux_sym_7787, g'.restrictNormal_commutes aux_sym_7787⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι aux_sym_7787), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, AuxNs292 x → AuxNs292 (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap aux_sym_7787 Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem mem_of_ring_hom_lem_14 (fix : auxDef_10392) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin aux_sym_7787 (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, aux_sym_4831 E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin aux_sym_7787 (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 (IntermediateField.adjoin aux_sym_7787 (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap aux_sym_7787 _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem aeval_of_mvpoly_lem_33 [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι aux_sym_7787} {D : ℕ} (h : p.totalDegree ≤ D) :
    aux_sym_4240 aux_sym_7787 z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (aux_sym_9734 O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem aux_decl_26 (int : AuxNs2474) (fix : auxDef_10392) (aux_sym_6495 : auxDef_2625) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (E : IntermediateField ℚ aux_sym_7787)
    (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (ξ h_step_565 : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    AuxNs6552 S T → aux_sym_774 S N → AuxNs292 ξ → h_step_565 ∈ C → C.card ≤ T → (∀ η ∈ C, AuxNs292 η ∧ aux_sym_7508 S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, aux_sym_4831 E g → g ∘ h_step_565 ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : aux_sym_918 N, aux_sym_9773 E A ∧ aux_sym_9773 E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ h_step_565 C l h d aux_sym_6589 i m cd hC st => ?_⟩
  obtain ⟨i0, aux_sym_543⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, aux_sym_4831 E g → g ∘ h_step_565 ∈ C → g (∑ η ∈ C, (h_step_565 l - η l)) = ∑ η ∈ C, (g (h_step_565 l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, aux_sym_4831 E g → g ∘ h_step_565 = h_step_565 → g (∑ η ∈ C, (h_step_565 l - η l)) = ∑ η ∈ C, (h_step_565 l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (h_step_565 l) = h_step_565 l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : aux_sym_918 N, r.totalDegree ≤ T ^ c ∧ aeval h_step_565 r ≠ 0 ∧ aux_sym_4240 aux_sym_7787 h_step_565 (T ^ c) (aeval h_step_565 r * (h_step_565 l - η l)) := by
    intro η hη
    have o : aux_sym_7508 (aux_sym_448 S) (aux_sym_6603 ξ h_step_565 ξ η) := aux_iff_lem_1655.2 ⟨aux_sym_543, aux_sym_543, (hC η hη).2⟩
    have j := aux_lem_15681 i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, aux_sym_1252, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (aux_lem_7790 d) (aux_lem_30791 aux_sym_6589 j o)
      (fun s => aux_sym_6566.1 (aux_lem_2867 aux_sym_6589 j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (aux_sym_1252 (1, l) O hO) (aux_sym_1252 (3, l) O hO)⟩
  choose! r r1 r2 aux_sym_1252 using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin aux_sym_7787 (range h_step_565)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (aux_sym_6566.1 (((aux_sym_6589.eq i (hC η hη).1 (hC η hη).2).trans
      (aux_sym_6589.eq i i0 aux_sym_543).symm).le (aux_lem_17425 _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (mvpoly_prod_lem_4 s fun η hη => r1 η (hs hη)).trans
    (aux_sym_611 h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := mvpoly_aeval_le_lem i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (aeval_mem_of_mvpoly_lem_28 (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (mem_of_ring_hom_lem_14 fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval h_step_565), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (aeval_of_mvpoly_lem_33 h_step_565 (dp _ (C.erase_subset η)) O hO) (aux_sym_1252 η hη O hO)
  obtain ⟨A', B', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := aux_sym_6495 N E Ω h_step_565 _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => aux_ne_zero_lem_664 (r2 η hη)) (a1.trans (aux_lem_19528 h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (aux_sym_2354 h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, AuxNs292 x → aux_sym_407 aux_sym_7787 x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := aux_decl_416 ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ aux_sym_4226
  rw [map_mul, show τ (∑ η ∈ C, (h_step_565 l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (aeval_eq_of_mvpoly_lem_4 τ.toAlgHom h_step_565 B')).trans (this.trans (aeval_eq_of_mvpoly_lem_4 τ.toAlgHom h_step_565 A').symm)
theorem aux_sym_360.aux_sym_39 {O : ValuationSubring Ω} {r : Ω → aux_sym_7787} (P : aux_sym_360 O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.aux_sym_256
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : mvpolyAevalEvalDef_3) (hq : aux_sym_7776) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → aux_sym_7787)
    (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (ξ h_step_565 : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : aux_sym_918 N) (Dg : aux_sym_3505 N) (H : ℝ), 2 ≤ T → AuxNs6552 S T → aux_sym_774 S N → AuxNs292 ξ → h_step_565 ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → aux_sym_3755 (N := N) μ P cc → aux_sym_9773 E A → aux_sym_9773 E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → AuxNs4233 ξ h_step_565 (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, AuxNs292 η ∧ aux_sym_7508 S (Sum.elim ξ η) ∧
      aux_sym_4509 ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → aux_decl_307 b ≤ H ∧
        ∀ i, μ.aux_sym_246 (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ h_step_565 C l A B Dg H h d aux_sym_6589 i m c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_8905 h_step_37086 h_step_25589 dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : aux_sym_918 N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, aux_sym_360 O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → aux_decl_307 (r ∘ η) ≤ H ∧
        ∀ i, μ.aux_sym_246 (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := hC η hη
    obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := int T S Ω _ Sum.inl q h d (aux_sym_6589.aux_sym_1534 i o) (aux_subset_lem_77 i (aux_sym_1168 ξ η) (aux_sym_6589 Ω ξ η i o)) aux_sym_1323 aux_sym_1492
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_1252 O r P a b
    rw [Sum.comp_elim] at aux_sym_619
    exact ⟨fun l => aux_sym_7014 (.inr l), aux_sym_4257 _ _ (P.aux_le_lem_2025 a fun l => aux_sym_7014 (.inr l)) aux_sym_619⟩
  choose! ρ r1 r2 aux_sym_1252 using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (aux_lem_19528 h
    ((totalDegree_rename_le _ _).trans ((mvpoly_prod_lem_4 C r1).trans (aux_sym_611 h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := aux_lem_13450 j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ h_step_565 = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => aux_sym_1252 η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have aux_sym_6886 : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (aux_sym_8037 Q.aux_sym_7136 (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.aux_sym_39 C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, aux_decl_69 (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := aux_sym_8905 _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (eval_mem_of_mvpoly_lem_2 h_step_37086 (dg _ _ p).2) (eval_mem_of_mvpoly_lem_2 h_step_25589 (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg aux_decl_69 (aux_sym_6886 _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans aux_sym_10046, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.aux_sym_2268 x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ h_step_565) A / eval (r ∘ h_step_565) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl aux_sym_6886]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) aux_sym_10146]
theorem ne_zero_of_eval_lem {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} {L W i t : ℕ} {U : ℝ} (s : aux_sym_2788 f L W U) (hi : i ≤ L)
    (aux_sym_7136 : ∀ j < L, ∀ l, aux_sym_9773 E ((f j).F l)) {ψ} {B : aux_sym_918 N} (h : AuxNs790 E (W ^ t) ψ B) {b : Fin N → aux_sym_7787} (o : AuxNs149 f 0 i b)
    (n : eval (aux_sym_1032 f 0 b i) B ≠ 0) : ∃ B', AuxNs790 E (W ^ (t + 3 * i + 1)) (fun y => ψ (aux_sym_1032 f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := h
  obtain ⟨p, p1, p2, aux_sym_838⟩ := mvpoly_aeval_ne_zero_lem_36 (aux_sym_333 f 0 i) A a3
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := mvpoly_aeval_ne_zero_lem_36 (aux_sym_333 f 0 i) B aux_sym_6438
  have v : ∀ j < i, ∀ l, aux_sym_9773 E ((f (0 + j)).F l) := fun j _ => aux_sym_7136 _ (by omega)
  have d : ∀ p : aux_sym_918 N, p.totalDegree ≤ W ^ t * (aux_sym_333 f 0 i).d → (p * aux_sym_6987 f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (aux_lem_19528 s.two (k.trans (aux_sym_611 s.two le_rfl (s.aux_le_lem_6814 (by omega)).2 le_rfl))
      (s.mvpoly_le_lem_344 (by omega)) (by omega))
  refine ⟨q * aux_sym_6987 f 0 i, ⟨p * aux_sym_6987 f 0 i, (intermediateFieldMvpolySubringDef E _).mul_mem (p2 E a1 (aux_lem_29887 v)) (aux_lem_29193 v),
    (intermediateFieldMvpolySubringDef E _).mul_mem (aux_sym_1492 E a2 (aux_lem_29887 v)) (aux_lem_29193 v), d p p1, d q aux_sym_1323, fun y k => ?_⟩,
    mul_ne_zero (aux_ne_zero_lem_664 ((aux_sym_4257 _ b o.aux_sym_333.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.aux_sym_333.1) (o.aux_sym_333.2 ▸ n)))) (aux_ne_zero_lem_664 (aeval_iff_lem_9.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (aeval_iff_lem_9.2 k.2).aux_sym_333
  have e1 : eval y p = _ * eval _ A := aux_sym_838 _ y o.1
  have e2 : eval y q = _ * eval _ B := aux_sym_4257 _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact aux_sym_6135 _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end aux_sym_10004.K
