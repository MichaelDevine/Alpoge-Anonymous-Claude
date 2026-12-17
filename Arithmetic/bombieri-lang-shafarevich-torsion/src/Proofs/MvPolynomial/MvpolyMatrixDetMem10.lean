import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation7
import Proofs.MvPolynomial.MvpolyMatrixDetEq25

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.W.AuxNs4053
open MvPolynomial
variable {N n d a b : ℕ} {K : Type} [Field K]
theorem den (O : ValuationSubring K) {ι : Type} [Fintype ι] (f : ι → aux_sym_123 N K) : ∃ u : O, u ≠ 0 ∧ ∀ i, ∃ g : aux_sym_123 N O, map O.subtype g = C (u : K) * f i := by
  have one : ∀ f : aux_sym_123 N K, ∃ u : O, u ≠ 0 ∧ ∃ g : aux_sym_123 N O, map O.subtype g = C (u : K) * f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨x, y, h, rfl⟩ := IsFractionRing.div_surjective O c
      have aux_sym_3129 := nonZeroDivisors.ne_zero h
      exact ⟨y, aux_sym_3129, C x, by
        rw [map_C, ← C_mul]
        exact congrArg C (mul_div_cancel₀ (x : K) fun z => aux_sym_3129 (Subtype.ext z)).symm⟩
    | add p q x y =>
      obtain ⟨u, u0, g, e⟩ := x
      obtain ⟨v, v0, h, e'⟩ := y
      refine ⟨u * v, mul_ne_zero u0 v0, C v * g + C u * h, ?_⟩
      rw [map_add, map_mul, map_mul, map_C, map_C, e, e', MulMemClass.coe_mul, C_mul, O.subtype_apply, O.subtype_apply]
      ring
    | mul_X p i x =>
      obtain ⟨u, u0, g, e⟩ := x
      exact ⟨u, u0, g * X i, by rw [map_mul, map_X, e, mul_assoc]⟩
  choose u u0 g e using fun i => one (f i)
  refine ⟨∏ i, u i, Finset.prod_ne_zero_iff.2 fun i _ => u0 i, fun i => ?_⟩
  obtain ⟨t, q⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
  exact ⟨C t * g i, by rw [map_mul, map_C, e, q, MulMemClass.coe_mul, C_mul, O.subtype_apply, mul_left_comm, mul_assoc]⟩
theorem aux_lem_114 {A : Type} [CommRing A] {J : Ideal (aux_sym_123 N A)} {π : A} (fl : Flat J) (h_step_47251 : π ≠ 0) (p0 : (aux_decl_279 (J ⊔ Ideal.span {C π})).IsPrime) {u : aux_sym_123 N A} (hu : u ∉ aux_decl_279 (J ⊔ Ideal.span {C π}))
    (l : Fin N) (m : ℕ) : ∀ t v, C π ^ m * t - u * v ∈ J → ∃ (e : ℕ) (v' : aux_sym_123 N A), X l ^ e * t - u * v' ∈ J := by
  induction m with
  | zero => exact fun t v h => ⟨0, v, by rwa [pow_zero] at h ⊢⟩
  | succ m ih =>
    intro t v h
    obtain ⟨e, s⟩ := (p0.mem_or_mem (x := u) (y := v) fun _ => ⟨0, Submodule.mem_sup.2 ⟨_, J.neg_mem h, _, Ideal.mem_span_singleton'.2 ⟨C π ^ m * t, rfl⟩, by ring⟩⟩).resolve_left hu l
    obtain ⟨j, jJ, _, hw, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    obtain ⟨e', v', q⟩ := ih (X l ^ e * t) w (fl π _ h_step_47251 (by
      convert J.add_mem (J.mul_mem_left (X l ^ e) h) (J.mul_mem_left u jJ) using 1
      linear_combination (-u) * s))
    exact ⟨e' + e, v', by rwa [pow_add, mul_assoc]⟩
theorem aux_sym_292 (h : n + 1 ≤ N) (κ : Fin (N - (n + 1)) → Fin N) : ∃ μ : Fin (n + 1) → Fin N, μ.Injective ∧ ∀ i, μ i ∉ Set.range κ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ {i // ¬ i ∈ Set.range κ}) := Function.Embedding.nonempty_of_card_le (by
    have := Fintype.card_range_le κ
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin] at this ⊢
    refine Nat.le_sub_of_add_le ((Nat.add_le_add_left (le_trans (le_of_eq ?_) this) _).trans (by omega))
    exact Fintype.card_congr (Equiv.refl _))
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩
theorem aux_sym_216 (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (cr : AuxNs1834) (ci : ringHomEvalDef_4) (cl : AuxNs101) (O : ValuationSubring K) [IsDiscreteValuationRing O] {I : Ideal (aux_sym_123 N K)} (m : AuxNs6188 n d a b I)
    (pr : I.IsPrime ∧ aux_decl_279 I = I ∧ ∀ l, X l ∉ I) {J : Ideal (aux_sym_123 N O)} (aux_sym_5952 : J = I.comap (map O.subtype)) {π : O} (ir : Irreducible π) (h_step_39042 : J.IsPrime) (fl : Flat J) (p0 : (aux_decl_279 (J ⊔ Ideal.span {C π})).IsPrime)
    (ord : ∀ l, X l ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : aux_sym_123 N O) (m : ℕ), f ∉ J → f.IsHomogeneous m →
      ∃ (k e : ℕ) (f₀ : aux_sym_123 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) ∧ X l ^ e * f - C π ^ k * f₀ ∈ J)
    {q : ℕ} (G : Fin q → aux_sym_123 N O) (nN : n + 1 ≤ N) (aux_sym_10448 : ringHomEvalDef_3 (N - (n + 1)) G) (aux_sym_6872 : aux_decl_279 (gen G) = J) : ∃ e γ, AuxNs3658 n a b e J γ := by
  classical
  obtain ⟨aux_sym_6695, h_step_13270, h_step_38167⟩ := pr
  obtain ⟨e₀, γ₀, h0, c0⟩ := m.canonical
  obtain ⟨u, u0, aux_sym_9054⟩ := den O fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₀ p.1 p.2
  choose γ₁ g1 using fun l S => aux_sym_9054 (l, S)
  have c1 : AuxNs3658 n a b e₀ I fun l S => map O.subtype (γ₁ l S) := ⟨fun l S => by
    beta_reduce
    rw [g1]
    exact (h0 l S).C_mul _, fun k _ φ x x0 h => by
    obtain ⟨w, c, p1, p2, aux_sym_838, aux_sym_2364⟩ := c0 k φ x x0 h
    refine ⟨w, φ u * c, p1, p2, mul_ne_zero ((map_ne_zero φ).2 fun z => u0 (Subtype.ext z)) aux_sym_838, fun l S => ?_⟩
    beta_reduce
    rw [g1, eval₂_mul, eval₂_C, aux_sym_2364]
    ring⟩
  have h1 : ∀ l S, (γ₁ l S).IsHomogeneous (e₀ + a * (n + 1) + b) := fun l S => (c1.1 l S).of_map O.subtype_injective
  clear g1 c0 h0 aux_sym_9054 u0 u γ₀
  have aux_sym_6346 : J.map (map O.subtype) = I := aux_sym_5952 ▸ (cl N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨h_step_37178, -, bG, -⟩ := (gb N O _ G).2.2.2 K O.subtype
  have aux_sym_9204 : aux_decl_279 (gen (aux_sym_10091 O.subtype G)) = I := by
    rw [h_step_37178]
    refine le_antisymm (((aux_sym_6682 N K _).2.2.1 I ((Ideal.map_mono ((aux_sym_6682 N O _).1.trans aux_sym_6872.le)).trans aux_sym_6346.le)).trans h_step_13270.le) ?_
    rw [← aux_sym_6346, ← aux_sym_6872]
    exact ((aux_sym_6682 N O _).2.2.2.2.2.2 K O.subtype).1
  have pt := (ci N n a b e₀ K _ _ _ ((bG _).2 aux_sym_10448) nN c1.1).1 (((aux_sym_6682 N K _).2.2.2.2.2.1 n a b e₀ _).1 (aux_sym_9204 ▸ c1))
  have l₀ : Fin N := ⟨0, by omega⟩
  have r1 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel e₀ γ₁ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => by
    obtain ⟨r, h⟩ := (aux_sym_6682 N K (gen (aux_sym_10091 O.subtype G))).2.2.2.2.1 _ (fun k _ φ x o => (pt k φ x o).2 ι κ μ l l' S S') l
    rw [aux_sym_5952, Ideal.mem_comap, aux_sym_7657.aux_lem_289 cr]
    exact (aux_sym_6695.mem_or_mem (aux_sym_6695.mem_of_pow_mem r (((aux_sym_6682 N K _).1.trans aux_sym_9204.le) h))).resolve_left (h_step_38167 l)
  have aux_sym_10007 : ∀ (k : Type) [Field k] (φ : O →+* k) x, aux_sym_7508 J φ x → φ π ≠ 0 → ∃ l S, x l ≠ 0 ∧ eval₂ φ x (γ₁ l S) ≠ 0 := fun k _ φ x o p => by
    have i : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y z => by_contra fun aux_sym_3129 => by
      obtain ⟨r, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible aux_sym_3129 ir
      rw [map_mul, map_pow] at z
      exact mul_ne_zero (v.isUnit.map φ).ne_zero (pow_ne_zero r p) z
    obtain ⟨ψ, rfl⟩ : ∃ ψ : K →+* k, ψ.comp O.subtype = φ := ⟨IsFractionRing.lift i, RingHom.ext fun y => IsFractionRing.lift_algebraMap i y⟩
    have h_step_7243 : aux_sym_7508 I ψ x := aux_sym_6346 ▸ (((aux_sym_6682 N O J).2.2.2.2.2.2 K O.subtype).2.1 k ψ x).1.2 o
    obtain ⟨l', S, ne⟩ := (pt k ψ x (((aux_sym_6682 N K _).2.2.2.1 k ψ x).1.1 (aux_sym_9204 ▸ h_step_7243))).1
    obtain ⟨w, c, -, -, c0, v⟩ := c1.2 k ψ x h_step_7243.1 h_step_7243.2
    obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
    rw [v] at ne
    exact ⟨l, S, xl, (eval₂_map O.subtype x ψ _).symm.trans_ne ((v l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xl)) (right_ne_zero_of_mul ne)))⟩
  have h_step_25173 : J ≤ aux_decl_279 (J ⊔ Ideal.span {C π}) := le_sup_left.trans (aux_sym_6682 N O _).1
  have ex : (Finset.univ.filter fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₁ p.1 p.2 ∉ J).Nonempty := by_contra fun no => by
    obtain ⟨r, h⟩ := (aux_sym_6682 N O J).2.2.2.2.1 (C π) (fun k _ φ x o => (eval₂_C _ _ _).trans (by_contra fun p => by
      obtain ⟨l, S, -, ne⟩ := aux_sym_10007 k φ x o p
      exact no ⟨(l, S), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ne (o.2 _ z)⟩⟩)) l₀
    exact (ord l₀).1 (h_step_25173 (fl π _ ir.ne_zero (mul_comm (X l₀) (C π) ▸ h_step_39042.mem_of_pow_mem r h)))
  choose! k e f₀ f1 f2 aux_sym_2616 using fun (p : Fin N × (Fin a → Fin (n + 1) → Fin N)) h => (ord p.1).2 _ _ h (h1 p.1 p.2)
  obtain ⟨p₀, m₀, aux_sym_6281⟩ := Finset.exists_min_image _ k ex
  replace m₀ := (Finset.mem_filter.1 m₀).2
  obtain ⟨E, hE⟩ : ∃ E, ∀ p, e p ≤ E := ⟨_, fun p => Finset.le_sup (f := e) (Finset.mem_univ p)⟩
  have mk : ∀ l S, ∃ g : aux_sym_123 N O, g.IsHomogeneous (E + e₀ + a * (n + 1) + b) ∧ X l ^ E * γ₁ l S - C π ^ k p₀ * g ∈ J ∧ ((l, S) = p₀ → g ∉ aux_decl_279 (J ⊔ Ideal.span {C π})) := fun l S => by
    by_cases h : γ₁ l S ∈ J
    · exact ⟨0, isHomogeneous_zero _ _ _, by rw [mul_zero, sub_zero]; exact J.mul_mem_left _ h, fun z => (m₀ (z ▸ h)).elim⟩
    obtain ⟨s, aux_sym_4847⟩ := Nat.exists_eq_add_of_le (hE (l, S))
    obtain ⟨t, aux_sym_4369⟩ := Nat.exists_eq_add_of_le (aux_sym_6281 (l, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨C (π ^ t) * (X l ^ s * f₀ (l, S)), ?_, ?_, fun z c => ?_⟩
    · convert ((isHomogeneous_X_pow l s).mul (f1 (l, S) h)).C_mul (π ^ t) using 1
      omega
    · convert J.mul_mem_left (X l ^ s) (aux_sym_2616 (l, S) h) using 1
      rw [aux_sym_4847, aux_sym_4369, map_pow]
      ring
    · rw [z] at aux_sym_4369
      rw [show t = 0 by omega, pow_zero, map_one, one_mul] at c
      exact (p0.mem_or_mem c).elim (fun c => (ord l).1 (p0.mem_of_pow_mem s c)) (f2 (l, S) h)
  choose γ aux_sym_1323 aux_sym_1492 aux_sym_4257 using mk
  have r2 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel (E + e₀) γ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => fl (π ^ k p₀) _ (pow_ne_zero _ ir.ne_zero) (by
    have := r1 ι κ μ l l' S S'
    unfold rel at this ⊢
    generalize ∏ t, (Matrix.of fun i j => aux_decl_801 (G ∘ ι) κ (μ i) (X (S' t j))).det = D' at this ⊢
    generalize ∏ t, (Matrix.of fun i j => aux_decl_801 (G ∘ ι) κ (μ i) (X (S t j))).det = D at this ⊢
    convert J.add_mem (J.sub_mem (J.mul_mem_left (X l ^ E * X l' ^ E) this) (J.mul_mem_left (X l' ^ (E + e₀) * D') (aux_sym_1492 l S))) (J.mul_mem_left (X l ^ (E + e₀) * D) (aux_sym_1492 l' S')) using 1
    rw [map_pow]
    ring)
  have g2 : ∀ (k : Type) [Field k] (φ : O →+* k) x, aux_sym_7508 J φ x → φ π ≠ 0 → ∃ l S, eval₂ φ x (γ l S) ≠ 0 := fun F _ φ x o p => by
    obtain ⟨l, S, xl, ne⟩ := aux_sym_10007 F φ x o p
    refine ⟨l, S, fun z => ?_⟩
    have := o.2 _ (aux_sym_1492 l S)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, z, mul_zero, sub_zero, eval₂_pow, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) ne this
  refine ⟨E + e₀, γ, aux_sym_6872 ▸ ((aux_sym_6682 N O _).2.2.2.2.2.1 n a b _ γ).2 ((ci N n a b _ O _ G γ aux_sym_10448 nN aux_sym_1323).2 fun F _ φ x h_step_15509 => ?_)⟩
  have o : aux_sym_7508 J φ x := aux_sym_6872 ▸ ((aux_sym_6682 N O _).2.2.2.1 F φ x).1.2 h_step_15509
  refine ⟨by_contra fun no => ?_, fun ι κ μ l l' S S' => o.2 _ (r2 ι κ μ l l' S S')⟩
  have z : φ π = 0 := by_contra fun p => no (g2 F φ x o p)
  have h_step_16214 : aux_sym_7508 (aux_decl_279 (J ⊔ Ideal.span {C π})) φ x := ((aux_sym_6682 N O _).2.2.2.1 F φ x).1.2 ⟨o.1, fun f h => by
    obtain ⟨j, jJ, _, hw, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [eval₂_add, o.2 j jJ, eval₂_mul, eval₂_C, z, mul_zero, add_zero]⟩
  obtain ⟨ι, κ, h, -, ne⟩ := aux_sym_10448 F φ x h_step_15509
  rw [eval₂_mul] at ne
  replace ne := right_ne_zero_of_mul ne
  obtain ⟨μ, μ1, μ2⟩ := aux_sym_292 nN κ
  obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
  replace xl : x l ≠ 0 := xl
  have aux_sym_1252 : ∀ l' S', ∃ D, X l ^ (E + e₀) * (aux_sym_14 G ι κ ^ (n + 1)) ^ a * γ l' S' - D * γ l (fun _ => μ) ∈ J := fun l' S' => ⟨_, by
    have := r2 ι κ μ l' l S' fun _ => μ
    have dg : (Matrix.of fun i j => aux_decl_801 (G ∘ ι) κ (μ i) (X (μ j))) = Matrix.diagonal fun _ => aux_sym_14 G ι κ := Matrix.ext fun i j => by
      rw [Matrix.of_apply, (cr N _ O _ κ _).2.2.1 _ (μ2 j), Matrix.diagonal_apply]
      exact if_congr (μ1.eq_iff.trans eq_comm) rfl rfl
    unfold rel at this
    rwa [Finset.prod_const, dg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this⟩
  have u0 : eval₂ φ x (γ l fun _ => μ) = 0 := by_contra fun c => no ⟨_, _, c⟩
  generalize γ l (fun _ => μ) = u at aux_sym_1252 u0
  have hu : u ∉ aux_decl_279 (J ⊔ Ideal.span {C π}) := fun c => by
    obtain ⟨D, r⟩ := aux_sym_1252 p₀.1 p₀.2
    have := add_mem (h_step_25173 r) (Ideal.mul_mem_left _ D c)
    rw [sub_add_cancel] at this
    exact (p0.mem_or_mem this).elim (fun c => (p0.mem_or_mem c).elim (fun c => (ord l).1 (p0.mem_of_pow_mem _ c)) fun c => ne (h_step_16214.2 _ (p0.mem_of_pow_mem _ (p0.mem_of_pow_mem _ c))))
      (aux_sym_4257 _ _ rfl)
  obtain ⟨r, hr⟩ := (aux_sym_6682 N O (J ⊔ Ideal.span {u})).2.2.2.2.1 (C π * (X l * aux_sym_14 G ι κ)) (fun F' _ φ' y o' => by_contra fun c => by
    rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_X] at c
    obtain ⟨l', S', ne'⟩ := g2 F' φ' y ⟨o'.1, fun f h => o'.2 f (Ideal.mem_sup_left h)⟩ (left_ne_zero_of_mul c)
    obtain ⟨D, r⟩ := aux_sym_1252 l' S'
    have := o'.2 _ (Ideal.mem_sup_left r)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, o'.2 u (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u)), mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X] at this
    replace c := right_ne_zero_of_mul c
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul c)) (pow_ne_zero _ (pow_ne_zero _ (right_ne_zero_of_mul c)))) ne' this) l
  obtain ⟨j, jJ, _, hw, s⟩ := Submodule.mem_sup.1 hr
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  obtain ⟨e', v', t⟩ := aux_lem_114 fl ir.ne_zero p0 hu l r ((X l * (X l * aux_sym_14 G ι κ)) ^ r) w (by
    convert jJ using 1
    rw [← mul_pow, mul_left_comm, ← s]
    ring)
  have := o.2 _ t
  rw [eval₂_sub, eval₂_mul, eval₂_mul, u0, zero_mul, sub_zero, eval₂_pow, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X] at this
  exact mul_ne_zero (pow_ne_zero _ xl) (pow_ne_zero _ (mul_ne_zero xl (mul_ne_zero xl ne))) this
end aux_sym_7646.W.AuxNs4053
