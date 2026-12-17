import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs5082.C
open Set aux_sym_9017 Cardinal
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open aux_sym_10583 (Over)
variable {k K M F σ τ : Type} [Field k] [Field K] [Field M] [Field F] [Algebra K M] {y t : M} {O : ValuationSubring M}
section
open Polynomial
theorem pm (o : Over K O) (m : y ∈ O) (p : K[X]) : aeval y p ∈ O := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem m n)
theorem aux_decl_215 (o : Over K O) {c : K} (h : c ≠ 0) : O.valuation (algebraMap K M c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (o c)) (by
  have := (O.valuation_le_one_iff _).2 (o c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 h))] at this)
theorem aux_decl_421 (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 = 0) : O.valuation (aeval y p) ≤ O.valuation y := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 h
  rw [map_mul, aeval_X, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o ((O.valuation_le_one_iff _).1 l.le) q))
theorem aux_decl_233 (o : Over K O) (l : O.valuation y < 1) {p : K[X]} (h : p.coeff 0 ≠ 0) : O.valuation (aeval y p) = 1 := by
  have := (aux_decl_421 o l (p := p - C (p.coeff 0)) (by simp)).trans_lt l
  rw [map_sub, aeval_C, ← aux_decl_215 o h] at this
  exact (Valuation.map_eq_of_sub_lt _ this).trans (aux_decl_215 o h)
variable (g : IntermediateField.adjoin K {y} = ⊤)
include g
theorem val (t : M) : ∃ c : K, ∀ O : ValuationSubring M, Over K O → O.valuation y < 1 → t ∈ O → O.valuation (t - algebraMap K M c) ≤ O.valuation y := by
  classical
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  obtain ⟨p', q', a, b, u⟩ := extract_gcd p q
  generalize gcd p q = d at a b
  subst a b
  by_cases z : aeval y d = 0 ∨ aeval y q' = 0
  · exact ⟨0, fun O _ _ _ => by rcases z with z | z <;> simp [z]⟩
  rw [not_or] at z
  rw [map_mul, map_mul, mul_div_mul_left _ _ z.1]
  refine ⟨p'.coeff 0 / q'.coeff 0, fun O o l m => ?_⟩
  by_cases h : q'.coeff 0 = 0
  · rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 z.2),
      aux_decl_233 o l fun h' => not_isUnit_X (isUnit_of_dvd_unit (dvd_gcd (X_dvd_iff.2 h') (X_dvd_iff.2 h)) u)] at m
    exact absurd ((aux_decl_421 o l h).trans_lt l) m.not_gt
  have := aux_decl_421 o l (p := p' - q' * C (p'.coeff 0 / q'.coeff 0)) (by rw [coeff_sub, coeff_mul_C, mul_div_cancel₀ _ h, sub_self])
  rwa [map_sub, map_mul, aeval_C, ← mul_div_cancel₀ (aeval y p') z.2, ← mul_sub, map_mul, aux_decl_233 o l h, one_mul] at this
theorem aux_sym_3790 (o : Over K O) (l : O.valuation y < 1) {a : M} (h : O.valuation a < 1) : O.valuation a ≤ O.valuation y := by
  obtain ⟨c, e⟩ := val g a
  have e := e O o l ((O.valuation_le_one_iff _).1 h.le)
  by_cases z : c = 0
  · simpa [z] using e
  · exact absurd ((Valuation.map_eq_of_sub_lt _ ((e.trans_lt l).trans_eq (aux_decl_215 o z).symm)).trans (aux_decl_215 o z)) h.ne
theorem aux_sym_10015 (tr : Transcendental K y) (n : t ∉ range (algebraMap K M)) : Transcendental K t := fun a => by
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_simple_iff K t).1 (g.ge trivial)
  have z : aeval y q ≠ 0 := fun z => n ⟨0, by simp [e, z]⟩
  have q0 : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 fun h => z (by rw [h, map_zero])
  have r := transcendental_iff.1 (tr.extendScalars (algebraicClosure K M)) (p.map (algebraMap K _) - C ⟨t, mem_algebraicClosure_iff.2 a⟩ * q.map (algebraMap K _)) (by
    rw [map_sub, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, aeval_C, sub_eq_zero]
    exact (div_mul_cancel₀ _ z).symm.trans (congrArg (· * _) e.symm))
  have s := congrArg (fun r => algebraMap _ M (coeff r q.natDegree)) (sub_eq_zero.1 r)
  simp only [coeff_C_mul, coeff_map, map_mul, ← IsScalarTower.algebraMap_apply] at s
  exact n ⟨p.coeff q.natDegree / q.coeff q.natDegree, by rw [map_div₀, s, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 q0)]; rfl⟩
theorem aux_lem_2822 : IntermediateField.adjoin K {y⁻¹} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self K _))))
theorem aux_sym_6825 {J : K} (h : J ≠ 0) : IntermediateField.adjoin K {y * algebraMap K M J} = ⊤ := top_unique (g.ge.trans (IntermediateField.adjoin_simple_le_iff.2 (by
  have := div_mem (IntermediateField.mem_adjoin_simple_self K (y * algebraMap K M J)) (IntermediateField.algebraMap_mem _ J)
  rwa [mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 h)] at this)))
end
theorem aux_decl_118 (tr : Transcendental K y) {c : K} (h : c ≠ 0) : Transcendental K (algebraMap K M c * y) := fun a => tr (by
  have := (isAlgebraic_algebraMap (A := M) c⁻¹).mul a
  rwa [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).2 h)] at this)
variable [Algebra F M]
theorem hom {Y : σ → M} (G : M) {φ : M} (h : φ ∈ Algebra.adjoin F (range Y)) : ∃ N, ∀ A : ℕ → M → Prop, (∀ c, A 0 (algebraMap F M c)) → A 1 G → (∀ i, A 1 (G * Y i)) →
    (∀ n a b, A n a → A n b → A n (a + b)) → (∀ n n' a b, A n a → A n' b → A (n + n') (a * b)) → A N (G ^ N * φ) := by
  induction h using Algebra.adjoin_induction with
  | mem x m => obtain ⟨i, rfl⟩ := m; exact ⟨1, fun A _ _ a _ _ => by simpa using a i⟩
  | algebraMap r => exact ⟨0, fun A a _ _ _ _ => by simpa using a r⟩
  | add x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    have w (n) : A n (G ^ n) := by
      induction n with
      | zero => simpa using a 1
      | succ n i => rw [pow_succ]; exact e _ _ _ _ i b
    convert d _ _ _ (e _ _ _ _ (p A a b c d e) (w N')) (e _ _ _ _ (w N) (q A a b c d e)) using 1
    ring
  | mul x x' _ _ p q =>
    obtain ⟨N, p⟩ := p
    obtain ⟨N', q⟩ := q
    refine ⟨N + N', fun A a b c d e => ?_⟩
    convert e _ _ _ _ (p A a b c d e) (q A a b c d e) using 1
    ring
theorem aux_sym_357 {Y : σ → M} (a : Algebra.IsAlgebraic (Algebra.adjoin F (range Y)) M) {n : ℕ} (h : Algebra.trdeg F M = n) : ∃ e : Fin n → σ, IsTranscendenceBasis F (Y ∘ e) := by
  obtain ⟨s, m, b⟩ := exists_isTranscendenceBasis_subset (R := F) (range Y)
  obtain ⟨ε⟩ := Cardinal.eq.1 ((mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  choose f hf using fun a : s => m a.2
  exact ⟨f ∘ ε, by rw [← Function.comp_assoc, show Y ∘ f = (↑) from funext hf]; exact b.comp_equiv ε⟩
variable [Algebra k F] [Algebra k M] [IsScalarTower k F M]
theorem aux_lem_2477 {s s' : Set M} (a : Algebra.IsAlgebraic (Algebra.adjoin k s) M) (h : s ⊆ IntermediateField.adjoin F s') : Algebra.IsAlgebraic (Algebra.adjoin F s') M :=
  IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => (a.isAlgebraic x).ringHom_of_comp_eq ((RingHom.id M).restrict _ (IntermediateField.adjoin F s')
    (Algebra.adjoin_le (S := (IntermediateField.adjoin F s').toSubalgebra.restrictScalars k) h)) (RingHom.id M) (fun _ _ q => Subtype.ext (congrArg (Subtype.val : IntermediateField.adjoin F s' → M) q)) rfl⟩
theorem aux_lem_26887 (Q : Type) [Field Q] [Algebra Q k] (aux_sym_8277 : AuxNs15 Q k) (fg : AuxNs15 k M) (h : (IsScalarTower.toAlgHom k F M).fieldRange.FG) : AuxNs15 F M ∧ ∃ _ : Algebra Q F, AuxNs15 Q F := by
  let a : Algebra Q F := ((algebraMap k F).comp (algebraMap Q k)).toAlgebra
  have : IsScalarTower Q k F := .of_algebraMap_eq' rfl
  have := IntermediateField.fg_top_iff.1 aux_sym_8277
  have := IntermediateField.fg_top_iff.1 fg
  have : Algebra.EssFiniteType k (IsScalarTower.toAlgHom k F M).range := IntermediateField.essFiniteType_iff.2 h
  have := Algebra.EssFiniteType.of_surjective (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F M)).symm.toAlgHom (AlgEquiv.surjective _)
  exact ⟨IntermediateField.fg_top_iff.2 (.of_comp k F M), a, IntermediateField.fg_top_iff.2 (.comp Q k F)⟩
theorem aux_lem_12737 (h : aux_sym_10287 F O) : aux_sym_10287 k O := ⟨h.1, fun c => IsScalarTower.algebraMap_apply k F M c ▸ h.2 _⟩
variable [Algebra k K] [IsScalarTower k K M] {v z : σ → K}
theorem aux_sym_10976 (h : ∀ a, algebraMap F M a ∈ range (algebraMap K M)) : ∃ _ : Algebra F K, IsScalarTower F K M ∧ IsScalarTower k F K := by
  choose j hj using h
  have i := (algebraMap K M).injective
  let a : Algebra F K := RingHom.toAlgebra ⟨⟨⟨j, i (by simp [hj])⟩, fun _ _ => i (by simp [hj])⟩, i (by simp [hj]), fun _ _ => i (by simp [hj])⟩
  exact ⟨a, .of_algebraMap_eq fun c => (hj c).symm, .of_algebraMap_eq fun c => i (((IsScalarTower.algebraMap_apply k K M c).symm.trans (IsScalarTower.algebraMap_apply k F M c)).trans (hj _).symm)⟩
theorem aux_sym_7754 (b : IsTranscendenceBasis k v) {t : F} (tr : Transcendental K (algebraMap F M t)) (c : K) : ∃ φ ∈ Algebra.adjoin F (range (algebraMap K M ∘ v)), φ ≠ 0 ∧
    ∀ O : ValuationSubring M, Over K O → Over F O → O.valuation φ ≤ O.valuation (algebraMap F M t - algebraMap K M c) := by
  obtain ⟨Q, q0, q⟩ := b.isAlgebraic.isAlgebraic c
  refine ⟨Polynomial.aeval (algebraMap F M t) (Q.map (algebraMap _ K)), ?_, fun h => q0 (Polynomial.map_injective _ Subtype.val_injective ((transcendental_iff.1 tr _ h).trans (Polynomial.map_zero _).symm)), fun O o o' => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, Polynomial.coeff_map]
    exact mul_mem (Algebra.adjoin_le (S := ((Algebra.adjoin F (range (algebraMap K M ∘ v))).restrictScalars k).comap (IsScalarTower.toAlgHom k K M))
      (range_subset_iff.2 fun i => Algebra.subset_adjoin (R := F) (mem_range_self i)) (Q.coeff n).2) (pow_mem (Subalgebra.algebraMap_mem _ t) n)
  · obtain ⟨r, e⟩ := Polynomial.dvd_iff_isRoot.2 ((Polynomial.eval_map_algebraMap Q c).trans q)
    rw [e, map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pm o (o' t) r))
variable [Fintype σ]
theorem alg_hom_option_lem_2 (h : AlgebraicIndependent k v) (tr : Transcendental K t) (l : Algebra.trdeg k M ≤ #(Option σ)) : IsTranscendenceBasis k (Option.elim · t (algebraMap K M ∘ v)) := by
  refine AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite ?_ l
  convert (h.sumElim_comp (algebraicIndependent_unique_type_iff (x := fun _ : Unit => t).2 tr)).comp (fun o : Option σ => o.elim (.inl ()) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
  funext o
  cases o <;> rfl
theorem aux_sym_2060 {g : K} (h : AlgebraicIndependent k v) (aux_sym_6713 : g ≠ 0) (tr : Transcendental K t) (l : Algebra.trdeg k M = #(Option σ)) :
    IsTranscendenceBasis k fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t := by
  have n : algebraMap K M (g * 1) * t ≠ 0 := fun z => aux_decl_118 tr (mul_ne_zero aux_sym_6713 one_ne_zero) (z ▸ isAlgebraic_zero)
  have := aux_lem_2477 (F := k) (s' := range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (alg_hom_option_lem_2 h (aux_decl_118 tr (mul_ne_zero aux_sym_6713 one_ne_zero)) l.le).isAlgebraic (range_subset_iff.2 fun o => by
    have m (o) := IntermediateField.subset_adjoin k (range fun o : Option σ => algebraMap K M (g * o.elim 1 v) * t) (mem_range_self o)
    cases o with
    | none => exact m none
    | some i => exact mem_of_eq_of_mem (eq_div_of_mul_eq n (by simp; ring)) (div_mem (m (some i)) (m none)))
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k _ l.ge
theorem eq_of_option_lem_58 [Algebra F K] [IsScalarTower F K M] (a : IsTranscendenceBasis k z) {x : Option σ → M} (b : IsTranscendenceBasis k x) {d : ℕ} (h : Algebra.trdeg F M = (d + 1 : ℕ)) : Algebra.trdeg F K = d := by
  have e := trdeg_add_eq k K (A := M)
  rw [← a.cardinalMk_eq_trdeg, ← b.cardinalMk_eq_trdeg, mk_option, add_comm, add_comm _ 1, add_right_inj_of_lt_aleph0 (lt_aleph0_of_finite σ)] at e
  rwa [← trdeg_add_eq F K, e, Nat.cast_succ, add_one_inj] at h
theorem aux_decl_368 {w : ℕ} (h : 0 < w) : w ⌈/⌉ w = 1 := by
  have := smul_ceilDiv h (1 : ℕ)
  rwa [smul_eq_mul, mul_one] at this
variable [DecidableEq σ]
theorem aux_sym_7737 {D D' : σ → Derivation k K K} {J : K} (aux_sym_9461 : J ≠ 0) (h : ∀ u, aux_sym_7980 D u = J * aux_sym_7980 D' u) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : aux_sym_6738 D O m (g * J ^ m) γ ↔ aux_sym_6738 D' O m g γ :=
  exists_congr fun u => and_congr_right fun _ => by
    rw [h, map_mul, map_mul, map_pow, mul_pow, mul_comm (O.valuation J ^ m), ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos ((Valuation.pos_iff _).2 aux_sym_9461) m)]
variable {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (aux_sym_403 : AuxStruct153 z D) (gen : IntermediateField.adjoin K {y} = ⊤) (aux_sym_9634 : AuxStruct153 (Option.elim · y (algebraMap K M ∘ z)) E)
  (aux_sym_6527 : ∀ r c, E r (algebraMap K M c) = algebraMap K M (r.elim 0 fun a => D a c)) (tr : Transcendental K y)
  (h_step_27279 : ∀ (w : M) (h : σ → K), aux_sym_7980 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (aux_sym_7980 D h))
variable [CharZero k]
include aux_sym_403 gen aux_sym_9634 tr h_step_27279
theorem aux_sym_4276 (aux_sym_9394 : cardDef_144) (b : IsTranscendenceBasis k v) {t : F} (tt : Transcendental K (algebraMap F M t)) {g : K} (aux_sym_6713 : g ≠ 0) (l : ℕ)
    (h : ∀ (o : Option σ) O, aux_sym_10287 k O → (∃ a, algebraMap K M a ∉ O) → ∀ π, AuxNs2909 O π → aux_sym_6738 E O (l + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * (y ^ 2)⁻¹ ^ (l + 1) * π ^ l) 1) :
    ∃ (W : ℕ) (ψ : M), ψ ≠ 0 ∧ ∀ O, aux_sym_10287 F O → ((∀ o : Option σ, algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) ∈ O) → ψ ∈ O) ∧ ∀ (o : Option σ) π, AuxNs2909 O π →
      aux_sym_6738 E O (W + 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ψ * (y ^ 2)⁻¹ ^ (W + 1) * π ^ W) 1 := by
  have aux_sym_3129 : y ≠ 0 := fun z => tr (z ▸ isAlgebraic_zero)
  obtain ⟨c, hc⟩ := val gen (algebraMap F M t)
  obtain ⟨c', hc'⟩ := val (aux_lem_2822 gen) (algebraMap F M t)
  obtain ⟨φ, m, aux_sym_5027, p⟩ := aux_sym_7754 b tt c
  obtain ⟨φ', m', h_step_47968, p'⟩ := aux_sym_7754 b tt c'
  obtain ⟨N, hN⟩ := hom (algebraMap K M (g * 1) * y ^ (l + 1)) (mul_mem m m')
  have e (i) : algebraMap K M (g * 1) * y ^ (l + 1) * (algebraMap K M ∘ v) i = algebraMap K M (g * v i) * y ^ (l + 1) := by simp; ring
  refine ⟨(l + 1) * N + l, _, mul_ne_zero (pow_ne_zero N (mul_ne_zero ((map_ne_zero _).2 (mul_ne_zero aux_sym_6713 one_ne_zero)) (pow_ne_zero _ aux_sym_3129))) (mul_ne_zero aux_sym_5027 h_step_47968), fun O d =>
    ⟨fun u => hN (fun _ a => a ∈ O) d.2 (u none) (fun i => e i ▸ u (some i)) (fun _ _ _ => add_mem) fun _ _ _ _ => mul_mem, fun o π u => ?_⟩⟩
  by_cases n : ∃ a, algebraMap K M a ∉ O
  · have a := (aux_sym_9394 k M aux_sym_9634.fg _ _ E aux_sym_9634 O (aux_lem_12737 d)).2.2
    have w (o : Option σ) : aux_sym_6738 E O ((l + 1) * 1) (algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * 1)) 1 := by
      rw [mul_one]
      convert (a _ _ _ (h o O (aux_lem_12737 d) n π u)).2.2 π 1 ((mul_one _).trans_le u.2.1.le) using 1
      ring
    have := (a _ _ _ (hN (fun n x => aux_sym_6738 E O ((l + 1) * n) (x * ((y ^ 2)⁻¹ * π) ^ ((l + 1) * n)) 1) (fun c => ⟨0, fun _ => zero_mem _, by simpa using d.2 c⟩) (w none) (fun i => e i ▸ w (some i))
      (fun _ _ _ r s => add_mul (_ : M) _ _ ▸ (a _ _ _ r).1 _ s) fun _ _ _ _ r s => by
        rw [mul_add, pow_add, mul_mul_mul_comm]
        simpa only [mul_one] using (a _ _ _ r).2.1 _ _ _ s)).2.1 _ _ _ (h o O (aux_lem_12737 d) n π u)
    rw [mul_one (1 : O.ValueGroup)] at this
    convert this using 1
    generalize (y ^ 2)⁻¹ = Θ
    ring
  have o' : Over K O := fun a => not_not.1 fun x => n ⟨a, x⟩
  have aux_sym_7167 : aux_sym_7980 D z = 1 := (congrArg _ (Matrix.ext aux_sym_403.dual)).trans Matrix.det_one
  have aux_sym_8322 : E none y = 1 := aux_sym_9634.dual none none
  have aux_sym_1403 {x c} (p : O.valuation x ≤ O.valuation (algebraMap F M t - algebraMap K M c)) : O.valuation x ≤ 1 := p.trans ((O.valuation_le_one_iff _).2 (sub_mem (d.2 t) (o' c)))
  have key (s : M) (s0 : s ≠ 0) (s1 : O.valuation s ≤ 1) (s2 : O.valuation (E none s) = O.valuation (s / y)) (r : O.valuation s < 1 → O.valuation (φ * φ') ≤ O.valuation s ∧ O.valuation π ≤ O.valuation s) :
      aux_sym_6738 E O ((l + 1) * N + l + 1) (algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1)) 1 := by
    have r := s1.lt_or_eq.elim r fun q => by rw [q, map_mul]; exact ⟨mul_le_one' (aux_sym_1403 (p O o' d.2)) (aux_sym_1403 (p' O o' d.2)), u.2.1.le⟩
    have q {x} (h : O.valuation x ≤ O.valuation s) : x / s ∈ O := (O.valuation_le_one_iff _).1 (by rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 s0)])
    refine ⟨(Option.elim · s (algebraMap K M ∘ z)), Option.forall.2 ⟨(O.valuation_le_one_iff _).1 s1, fun i => o' _⟩, ?_⟩
    rw [h_step_27279, aux_sym_7167, map_one, mul_one (E none s), s2, map_mul, map_pow O.valuation (s / y)]
    exact mul_le_mul_left ((O.valuation_le_one_iff _).2 (mul_mem (mul_mem (o' _) (q r.1)) (pow_mem (q r.2) _))) _
  have fin {s : M} (s0 : s ≠ 0) : algebraMap K M (g * o.elim 1 v) * y ^ (l + 1) * ((algebraMap K M (g * 1) * y ^ (l + 1)) ^ N * (φ * φ')) * (y ^ 2)⁻¹ ^ ((l + 1) * N + l + 1) * π ^ ((l + 1) * N + l) =
      algebraMap K M (g * o.elim 1 v * (g * 1) ^ N) * (φ * φ' / s) * (π / s) ^ ((l + 1) * N + l) * (s / y) ^ ((l + 1) * N + l + 1) := by
    rw [map_mul _ (g * _) (_ ^ N), map_pow, inv_pow, div_pow, div_pow]
    field_simp
    ring
  rcases le_total (O.valuation y) 1 with x | x
  · rw [fin aux_sym_3129]
    exact key y aux_sym_3129 x (by rw [aux_sym_8322, div_self aux_sym_3129]) fun r => ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (aux_sym_1403 (p' O o' d.2))).trans ((p O o' d.2).trans (hc O o' r (d.2 t)))), aux_sym_3790 gen o' r u.2.1⟩
  · rw [fin (inv_ne_zero aux_sym_3129)]
    exact key _ (inv_ne_zero aux_sym_3129) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ x) (by rw [Derivation.leibniz_inv, aux_sym_8322, smul_eq_mul, mul_one, Valuation.map_neg, sq, div_eq_mul_inv]) fun r =>
      ⟨(map_mul _ _ _).trans_le ((mul_le_of_le_one_left' (aux_sym_1403 (p O o' d.2))).trans ((p' O o' d.2).trans (hc' O o' r (d.2 t)))), aux_sym_3790 (aux_lem_2822 gen) o' r u.2.1⟩
omit gen in
include aux_sym_6527 in
theorem aux_sym_105 (aux_sym_7649 : auxDef_12162) (rel : auxDef_3761) [Algebra F K] [IsScalarTower F K M] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (b : IsTranscendenceBasis k v) (e : τ ↪ σ) (b' : IsTranscendenceBasis F (v ∘ e))
    (h : ∀ i ∉ range e, v i ∈ range (algebraMap F K)) (l : Algebra.trdeg F M = #(Option τ)) : ∃ (J : K) (D' : τ → Derivation F K K) (E' : Option τ → Derivation F M M), J ≠ 0 ∧ AuxStruct153 (v ∘ e) D' ∧
      AuxStruct153 (Option.elim · (y * algebraMap K M J) (algebraMap K M ∘ v ∘ e)) E' ∧ (∀ O, aux_sym_10287 F O → ∀ m g, aux_sym_6738 D O m (g * J ^ m) 1 ↔ aux_sym_6738 D' O m g 1) ∧
        ∀ O, aux_sym_10287 F O → ∀ m g, aux_sym_6738 E O m (g * (algebraMap K M J ^ 2) ^ m) 1 ↔ aux_sym_6738 E' O m g 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := IntermediateField.fg_top_iff.1 aux_sym_403.fg
  have := IntermediateField.fg_top_iff.1 aux_sym_9634.fg
  obtain ⟨⟨D₂, f₂, -⟩, r⟩ := aux_sym_7649 k K aux_sym_403.fg σ v b
  obtain ⟨aux_sym_9461, aux_sym_5952⟩ := r z D aux_sym_403
  have aux_sym_2646 : Transcendental K (y * algebraMap K M (aux_sym_7980 D v)) := mul_comm y _ ▸ aux_decl_118 tr aux_sym_9461
  obtain ⟨⟨E₂, g₂, -⟩, r'⟩ := aux_sym_7649 k M aux_sym_9634.fg _ _ (alg_hom_option_lem_2 b.1 aux_sym_2646 aux_sym_9634.tb.cardinalMk_eq_trdeg.ge)
  obtain ⟨h_step_51538, hJ'⟩ := r' _ E aux_sym_9634
  obtain ⟨D', f', -⟩ := (aux_sym_7649 F K (IntermediateField.fg_top_iff.2 (.of_comp k F K)) τ _ b').1
  obtain ⟨E', g', -⟩ := (aux_sym_7649 F M (IntermediateField.fg_top_iff.2 (.of_comp k F M)) _ _ (alg_hom_option_lem_2 b'.1 aux_sym_2646 l.le)).1
  rw [h_step_27279, Derivation.leibniz, aux_sym_6527, show E none y = 1 from aux_sym_9634.dual none none, Option.elim_none, map_zero, smul_zero, zero_add, smul_eq_mul, mul_one, ← sq] at h_step_51538 hJ'
  refine ⟨_, D', E', aux_sym_9461, f', g', fun O d m g => (aux_sym_7737 aux_sym_9461 (aux_sym_5952 D₂ f₂) O m g 1).trans ((rel k F K σ τ v D₂ D' e f₂ f' h).2 O d m g 1), fun O d m g => (aux_sym_7737 h_step_51538 (hJ' E₂ g₂) O m g 1).trans
    ((rel k F M _ _ _ E₂ E' e.optionMap g₂ (by convert g' using 1; funext o; cases o <;> rfl) ?_).2 O d m g 1)⟩
  rintro (_ | i) n
  · exact absurd ⟨none, rfl⟩ n
  · obtain ⟨c, q⟩ := h i fun ⟨j, q⟩ => n ⟨some j, congrArg some q⟩
    exact ⟨c, (IsScalarTower.algebraMap_apply F K M c).trans (congrArg _ q)⟩
end AuxNs2186.AuxNs5082.C
