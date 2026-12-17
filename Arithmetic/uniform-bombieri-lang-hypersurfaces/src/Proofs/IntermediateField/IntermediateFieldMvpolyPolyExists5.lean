import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace AuxNs5378.K
namespace aux_sym_5171

theorem alg_hom_exists_lem (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem aux_sym_7269 (L L' : Type) [Field L] [Field L'] [Algebra aux_sym_7787 L] [Algebra aux_sym_7787 L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[aux_sym_7787] Ω) ∧ Nonempty (L' →ₐ[aux_sym_7787] Ω) := by
  let _ : Algebra aux_sym_7787 ℂ := (IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := alg_hom_exists_lem aux_sym_7787 L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := alg_hom_exists_lem aux_sym_7787 F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem aux_lem_5391 (a : aux_sym_7787) : ∀ᶠ R in Filter.atTop, AuxStruct196 R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_7787).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra aux_sym_7787 F] [Field Ω] [Algebra aux_sym_7787 Ω] {g : ℕ}
theorem eventually_filter_of_mvpoly_lem (P : MvPolynomial σ aux_sym_7787) : ∀ᶠ R in Filter.atTop, AuxNs30 R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, aux_lem_5391 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => aux_lem_5391 (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def aux_sym_10910 (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) aux_sym_7787, AuxNs30 g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem aux_sym_10910.aux_lem_230 [IsAlgClosed F] (h : F →ₐ[aux_sym_7787] Ω) {z : σ → F} {b : Ω} (r : aux_sym_10910 g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) aux_sym_7787 →ₐ[aux_sym_7787] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem aux_sym_10910.small (aux_sym_5331 : auxDef_4762) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : aux_sym_10910 g a b) : ∃ c, AuxStruct196 (U 1 g) c ∧ algebraMap aux_sym_7787 Ω c = b := by
  obtain rfl : a = Algebra.ofId aux_sym_7787 Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.aux_lem_230 _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (aux_sym_5331 aux_sym_7787 Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.aux_sym_9758 o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, aux_sym_10453.map (Algebra.ofId aux_sym_7787 Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem aux_sym_60 (aux_sym_5331 : auxDef_4762) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ aux_sym_7787} (p : AuxNs30 g P) (q : AuxNs30 g Q) : AuxNs30 (U 2 g) (P - Q) := by
  have l := aux_le_lem_2112 1 g
  have a := ((aux_sym_5331 aux_sym_7787 σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : aux_sym_7787), Q]
    (Fin.forall_fin_two.2 ⟨mvpoly_lem_295 (by omega) (aux_lem_14828 (by simp; omega)), q⟩)).2
  have b := ((aux_sym_5331 aux_sym_7787 σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [aux_eq_lem_10980] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (aux_sym_9900 : aux_sym_9636)
include aux_sym_9900
theorem up {P : MvPolynomial σ aux_sym_7787} (p : AuxNs30 g P) : aux_sym_4729.AuxNs30 (U 1 g) (map (algebraMap aux_sym_7787 Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap aux_sym_7787 Ω).injective] using p.1.trans (aux_le_lem_2112 1 g), fun m => by
    rw [coeff_map]; exact (aux_sym_9900 Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem aux_decl_44 {P : MvPolynomial σ Ω} (p : aux_sym_4729.AuxNs30 g P) : ∃ Q, AuxNs30 (U 1 g) Q ∧ map (algebraMap aux_sym_7787 Ω) Q = P := by
  have i := (algebraMap aux_sym_7787 Ω).injective
  have l := aux_le_lem_7045 0 g
  choose c n e using fun m => (aux_sym_9900 Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap aux_sym_7787 Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (aux_le_lem_2112 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : aux_sym_4729.aux_sym_4578 Ω} {α : Type} [aux_sym_4729.AuxNs165 Ω α] {w w' : T.W} {a a' : α}
omit aux_sym_9900 [IsAlgClosed Ω] in
theorem aux_lem_7174 (a : α) (P) : aux_sym_4729.ev a (map (algebraMap aux_sym_7787 Ω) P) = aeval (aux_sym_4729.AuxNs165.e (K := Ω) a) P := eval_map _ _ _

theorem aeval_iff_lem_6 (h : aux_sym_4729.Eqv T (U 1 g) w a w' a') (P Q) (p : AuxNs30 g P) (q : AuxNs30 g Q) :
    T.r w (aeval (aux_sym_4729.AuxNs165.e a) P) (aeval (aux_sym_4729.AuxNs165.e a) Q) ↔ T.r w' (aeval (aux_sym_4729.AuxNs165.e a') P) (aeval (aux_sym_4729.AuxNs165.e a') Q) := by
  simpa only [aux_lem_7174] using h _ _ (up aux_sym_9900 p) (up aux_sym_9900 q)

theorem aux_lem_14324 (h : ∀ P Q, AuxNs30 (U 1 g) P → AuxNs30 (U 1 g) Q → (T.r w (aeval (aux_sym_4729.AuxNs165.e a) P) (aeval (aux_sym_4729.AuxNs165.e a) Q) ↔
    T.r w' (aeval (aux_sym_4729.AuxNs165.e a') P) (aeval (aux_sym_4729.AuxNs165.e a') Q))) : aux_sym_4729.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := aux_decl_44 aux_sym_9900 p
  obtain ⟨Q', q', rfl⟩ := aux_decl_44 aux_sym_9900 q
  simpa only [aux_lem_7174] using h P' Q' p' q'

theorem aux_lem_23413 {w w'} (h : aux_sym_4729.Eqv (auxDef_8884 Ω) (U 2 g) w a w' a') : aux_sym_10453 g (aux_sym_4729.AuxNs165.e (K := Ω) a) (aux_sym_4729.AuxNs165.e (K := Ω) a') := fun P p => by
  have l := aux_le_lem_7045 0 g
  have := aeval_iff_lem_6 aux_sym_9900 (g := U 1 g) (by rwa [aux_eq_lem_10980]) P 0 (p.mono (aux_le_lem_2112 1 g)) (aux_lem_18550 (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def aux_sym_3583 (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : aux_sym_4729.AuxNs165 Ω (aux_sym_3583 Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem aux_exists_lem_537 {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : aux_sym_8288 (U 3 g) O z O' z') :
    ∃ w', aux_sym_8288 g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := aux_le_lem_7045 0 g
  obtain ⟨w', e⟩ := (aux_sym_9900 Ω σ κ g c ‹_›).2.1 (aux_sym_3583 Ω σ) (aux_sym_3583 Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (aux_lem_14324 aux_sym_9900 (h.aux_sym_19 (aux_sym_604 (aux_le_lem_4935 le_rfl)))) w
  exact ⟨w', aeval_iff_lem_6 aux_sym_9900 e⟩

theorem aux_exists_lem_225 (aux_sym_5331 : auxDef_4762) {z z' : σ → Ω} (w : κ → Ω) (h : aux_sym_10453 (U 6 g) z z') : ∃ w' : κ → Ω, aux_sym_10453 g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := aux_le_lem_7045 1 g
  have l' : g + 65536 ≤ U 4 g := aux_le_lem_7045 3 g
  have m : U 1 (aux_sym_4729.A 1 (U 2 g)) ≤ U 4 g := aux_sym_604 (aux_le_lem_4935 le_rfl)
  obtain ⟨w', e⟩ := (aux_sym_9900 Ω σ κ g c ‹_›).1 (aux_sym_3583 Ω σ) (aux_sym_3583 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (aux_lem_14324 aux_sym_9900 fun P Q p q => by
      have := h (P - Q) ((aux_sym_60 (σ := σ) aux_sym_5331 (by omega) (p.mono m) (q.mono m)).mono (aux_sym_604 le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', aux_lem_23413 aux_sym_9900 e⟩

theorem aux_sym_7314 [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : aux_sym_7622 g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, aux_sym_10910 (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, aux_sym_10910 (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := aux_le_lem_7045 1 g
  have r : ∀ b : κ → Ω, aux_sym_4729.aux_sym_9152 Ω (α := aux_sym_3583 Ω σ) (β := aux_sym_3583 Ω κ) (aux_sym_4729.A 2 (U 2 g)) a b → ∀ j, aux_sym_10910 (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := aux_decl_44 aux_sym_9900 p
    rw [aux_lem_7174] at e n
    exact ⟨Q, q.mono (aux_sym_604 (aux_le_lem_4935 le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (aux_sym_9900 Ω σ κ g c ‹_›).2.2.1 ‹_› (aux_sym_3583 Ω σ) (aux_sym_3583 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (aux_lem_23413 aux_sym_9900 e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (aux_le_lem_4935 le_rfl)⟩⟩

omit c [IsAlgClosed Ω] aux_sym_9900 [Fintype σ] in
theorem aux_mem_lem_958 {S : Set (σ → Ω)} (d : aux_sym_7622 g S) : aux_sym_7622 (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).aux_sym_9758 (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem aux_sym_283 (aux_sym_5331 : auxDef_4762) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → aux_sym_7787, (∀ i, AuxStruct196 (U 7 g) (a i)) ∧ aux_sym_10453 g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := aux_sym_7269 Ω Ω
  have l : g + 65536 ≤ U 1 g := aux_le_lem_7045 0 g
  obtain ⟨b, m, r⟩ := (aux_sym_7314 aux_sym_9900 (σ := Empty) (κ := σ) (by simp; omega) (aux_mem_lem_958 (S := {x : σ → Ω' | aux_sym_10453 g z x}) fun _ _ e h => aux_sym_10453.trans h e)
    (a := Empty.elim) (b := f ∘ z) (aux_sym_10453.map f z)).1
  choose a n e using fun j => (r j).small aux_sym_5331 ((Nat.le_add_left 1 g).trans (aux_le_lem_2112 _ _))
  obtain rfl : b = Algebra.ofId aux_sym_7787 Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (aux_sym_604 (aux_sym_604 (b := 1) (c := 6) (by omega))), aux_sym_10453.trans m (aux_sym_10453.map _ a).symm⟩

end aux_sym_5171
open aux_sym_5171
theorem aux_lem_15294 (aux_sym_9900 : aux_sym_9636) (aux_sym_5331 : auxDef_4762) : aux_sym_1728 := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := aux_le_lem_7045 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (aux_sym_283 aux_sym_9900 aux_sym_5331 (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono aux_sym_2393, p.2⟩,
    fun S d aux_sym_4494 => ?_, fun O O' z z' w o o' h => aux_exists_lem_537 aux_sym_9900 c w o o' (h.aux_sym_19 aux_sym_2393)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := aux_sym_7269 L F
    obtain ⟨b, e⟩ := aux_exists_lem_225 aux_sym_9900 c aux_sym_5331 (f ∘ w) (((aux_sym_10453.map f z).symm.trans (h.aux_sym_19 aux_sym_2393)).trans (aux_sym_10453.map f' z'))
    obtain ⟨b', m, r⟩ := (aux_sym_7314 aux_sym_9900 c (S := {x | aux_sym_10453 g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => aux_sym_10453.trans h e) e).1
    choose w' k using fun j => (r j).aux_lem_230 f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((aux_sym_10453.map f _).trans ?_).trans (aux_sym_10453.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := aux_sym_7269 aux_sym_7787 aux_sym_7787
    let j := Algebra.ofId aux_sym_7787 Ω
    have i : Function.Injective fun a : σ → aux_sym_7787 => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, aux_sym_10453 g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, aux_sym_10453.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite aux_sym_4494).2 fun a _ =>
        Filter.eventually_all.2 fun i => eventually_filter_of_mvpoly_lem (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := aux_sym_283 aux_sym_9900 aux_sym_5331 (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.aux_sym_19 r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (aux_sym_7314 aux_sym_9900 (σ := Empty) (κ := σ) (by simp; omega) (aux_mem_lem_958 (S := {b : σ → Ω | ∃ a ∈ S, aux_sym_10453 g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, aux_sym_10453.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, aux_sym_10453 g a b}.Countable from e ▸ (aux_sym_4494.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (aux_sym_604 (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small aux_sym_5331 ((Nat.le_add_left 1 g).trans (aux_le_lem_2112 _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (aux_sym_604 (aux_sym_604 (b := 1) (c := 6) (by omega)))

end AuxNs5378.K
