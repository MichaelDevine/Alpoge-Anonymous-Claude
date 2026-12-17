import Proofs.Derivation.DerivationPolyMatrixIff2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.AuxNs64.P
open aux_sym_6671.aux_sym_4702 Polynomial Module
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext

variable {T : aux_sym_6157} {m m' : T.aux_sym_6412} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem mem_of_ring_hom_subfield_lem_3 (R : aux_sym_6687 r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (aux_sym_5491 m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := aux_decl_721 (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, eval_eq_lem_129] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem alg_hom_eval_eq_of_ring_hom_lem (g : aux_sym_1905 r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, aux_sym_9604 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : aux_sym_9604 r e t) (a : m'.A V ⊤) : Λ ((aux_decl_234 r' a).eval₂ χ t) = algebraMap _ _ (((aux_decl_234 r' a).map χ).comp (monomial (1 + e) t)) :=
  eq_of_ring_hom_lem_70 (f := Λ.comp ((eval₂RingHom χ t).comp (aux_decl_234 r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (aux_decl_234 r')) (fun a c => by
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [aux_eq_lem_3145 (aux_sym_6204 c), aux_sym_6691] using (k _ _).1 (aux_lem_15369 (aux_sym_6204 aux_sym_8407)))
    (fun i => by simpa [aux_eq_lem_11871, mul_assoc] using (k _ _).1 (aux_lem_29117 (g.1 i) h)) a
theorem aux_lem_29285 (R : aux_sym_6687 r) (R' : aux_sym_6687 r') (g : aux_sym_1905 r r' χ N) {y : κ'} (h : aux_sym_9604 r j (χ y)) : aux_sym_9604 r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := alg_hom_eval_eq_of_ring_hom_lem g k (aux_lem_16009 1)
  simp only [Int.cast_one, eval₂_at_one, eval_eq_lem_129, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := aux_sym_4111 R' y
  exact aux_lem_32882 R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem aux_lem_27236 (R : aux_sym_6687 r) (R' : aux_sym_6687 r') (g : aux_sym_1905 r r' χ N) {e : ℕ} {t : κ} (h : aux_sym_9604 r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, aux_sym_9604 r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := aux_sym_4696 R' ((eval₂RingHom χ t).comp (aux_decl_234 r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((alg_hom_eval_eq_of_ring_hom_lem g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← eval_eq_lem_129, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [aux_eq_lem_973 R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, aux_sym_6438⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, aux_sym_6438, q, q]
  simp [aux_eq_lem_3145 a1, aux_eq_lem_3145 a2, ← aux_sym_6438]
  ring
theorem aux_lem_18544 (G' : AuxStruct77 m' V p) (R : aux_sym_6687 r) (R' : aux_sym_6687 r') (a : ∀ j, aux_sym_9604 r 1 (χ (r' (aux_sym_5491 m' V j)))) (c : ∀ b, aux_sym_9604 r 0 b → b ∈ χ.fieldRange) :
    AuxNs6552 χ.fieldRange ⊤ 1 := iff_of_ring_hom_lem_4.2 (mem_of_ring_hom_subfield_lem_3 R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (aux_lem_15369 (aux_sym_6204 k))) fun i =>
  (aux_lem_10239 R' G').elim fun l z => by
    have := mul_mem (c _ (aux_lem_31822 (aux_lem_15369 (a := aux_sym_5491 m V i) (m.aux_sym_7014 i)) (a l))) (χ.mem_fieldRange_self (r' (aux_sym_5491 m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : AuxStruct77 m V p) (R : aux_sym_6687 r) {η : κ} (d : aux_sym_9604 r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (aux_sym_5491 m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.aux_sym_2745 V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.aux_sym_2745 V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.aux_sym_2745 V ⊤).zero_mem, by rw [(R.1 _).2 (aux_sym_6412.mem_of_alg_hom_complex_lem_3 z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := aux_iff_lem_1376.1 ((aux_sym_4613 c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.aux_sym_3826 (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine AuxNs462.T.mem_of_alg_hom_lem_6 (IsIntegral.inv (R := k₀) (AuxNs462.T.aux_lem_19363 fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, aux_sym_7933, -, aux_sym_1247⟩ := aux_sym_4537 O (fun i => r (aux_sym_5491 m V i)) (aux_lem_10239 R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (aux_lem_29117 d (aux_lem_15369 (a := aux_sym_5491 m V l) (m.aux_sym_7014 l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (aux_decl_234 r) from RingHom.ext e] at this
  simpa [mul_assoc, aux_sym_7933] using (aux_lem_4247 _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (aux_sym_5491 m V l)))) O
    (aux_decl_721 (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) aux_sym_1247)

theorem aux_sym_7568 [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : AuxNs6552 E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have aux_sym_10146 := finrank_pos (R := E) (M := κ)
  have aux_sym_1403 := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have aux_sym_8154 : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, aux_sym_1403, aux_sym_8154⟩
  have aux_sym_10046 := natDegree_le_natDegree (minpoly.min _ u aux_sym_1403 aux_sym_8154)
  rw [← IntermediateField.adjoin.finrank ⟨_, aux_sym_1403, aux_sym_8154⟩, natDegree_X_pow_sub_C] at aux_sym_10046
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ aux_sym_10146))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have aux_sym_4544 := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at aux_sym_4544
  rw [Fintype.card_fin, ← c2] at c1
  have aux_sym_6327 := Nat.le_of_mul_le_mul_left (aux_sym_4544.trans (Nat.mul_le_mul_right _ aux_sym_10046)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans aux_sym_6327).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ aux_sym_10146))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem aux_sym_196 (aux_sym_3555 : auxDef_7453) (pb : derivationLinIndepPrimeDef) (bi : auxDef_2537) : auxDef_692 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp h_step_23813 φ g H
  have := aux_sym_1734 G R
  have := Fact.mk G.1
  have aux_sym_4494 : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, aux_sym_7933⟩ := aux_lem_10239 R G, aux_lem_10239 R' G'
  have u0 := (_root_.map_ne_zero φ).2 aux_sym_7933
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.aux_sym_2745 V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.aux_sym_2745 V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (eq_of_prime_lem_41 G.1 aux_sym_8407).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, aux_sym_6691]⟩
  have dt : aux_sym_9604 r (p - 1) (r (aux_sym_5491 m V i) ^ p / φ (r' (aux_sym_5491 m' V l))) := aux_lem_31822 (by
    simpa [Nat.add_sub_cancel' G.1.pos] using aux_lem_4457 (aux_lem_15369 (r := r) (a := aux_sym_5491 m V i) (m.aux_sym_7014 i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := aux_lem_27236 R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (aux_lem_15369 (a := aux_sym_5491 m' V j) (m'.aux_sym_7014 j))
  choose f hf using mem_of_ring_hom_subfield_lem_3 R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (aux_lem_15369 (aux_sym_6204 c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (aux_sym_5491 m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, aux_sym_9604 r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, aux_sym_9604 r 1 (χ (r' (aux_sym_5491 m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (aux_lem_29117 (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := aux_lem_7318 G R
  obtain ⟨D, d⟩ := aux_sym_3555 T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, aux_sym_9604 r 0 b → ∃ y, aux_sym_9604 r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := aux_sym_7568 g.2.1 (u := φ (r' (aux_sym_5491 m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have aux_sym_4243 : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (aux_sym_5491 m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine mem_of_ring_hom_subfield_lem_3 R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ aux_sym_4243 _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (aux_sym_4243 y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := aux_lem_29285 R R' g (q ▸ zero_mul p ▸ aux_lem_4457 k p)
    exact ⟨y, this, aux_sym_4494 ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, aux_sym_9604 r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.aux_sym_2745 V ⊤}) = r '' {a | a.1 ∈ T.aux_sym_2745 V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, aux_sym_4494 (q.2.trans (h0 _ (aux_lem_15369 (aux_sym_6204 c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.aux_sym_2745 V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, aux_sym_4494 ((h0 _ (aux_lem_15369 (aux_sym_6204 c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : aux_sym_1905 r r' χ 1 := ⟨h1, aux_lem_18544 G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, aux_sym_517, h_step_28617, h_step_41897⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp h_step_23813 χ g1
  obtain ⟨χ', e'⟩ := aux_lem_27236 R R' g1 h_step_28617 aux_sym_517
  have e0 : ∀ y, aux_sym_9604 r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (aux_sym_5491 m' V j)) = θ * χ (r' (aux_sym_5491 m' V j)) := fun j => by
    rw [e' 1 _ (aux_lem_15369 (a := aux_sym_5491 m' V j) (m'.aux_sym_7014 j)), pow_one, mul_comm]
  have aux_sym_5270 : ∀ y, aux_sym_9604 r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have aux_sym_5336 : ∀ j, aux_sym_9604 r 1 (χ' (r' (aux_sym_5491 m' V j))) := fun j => e1 j ▸ aux_lem_29117 h_step_28617 (h1 j)
  have g2 : aux_sym_1905 r r' χ' 1 := ⟨aux_sym_5336, aux_lem_18544 G' R R' aux_sym_5336 fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' aux_sym_5270⟩
  simp only [← e1] at h_step_41897
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, iff_of_ring_hom_lem_4.1 g2.2.1⟩).symm
  have aux_sym_1850 : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, aux_sym_5940, h_step_17050, h_step_25330⟩ := bi T m' m V p κ' κ r' r G' G R' R can h_step_23813 cp ψ.toRingHom ⟨fun i => aux_lem_29285 R R' g2 ((aux_sym_1850 _).symm ▸
    aux_lem_15369 (m.aux_sym_7014 i)), iff_of_ring_hom_lem_4.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace h_step_25330 : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (aux_sym_5491 m V i)) := fun i => by simpa only [map_mul, aux_sym_1850] using (h_step_25330 i).map χ'
  refine ⟨χ', g2, aux_sym_5270, h_step_41897, fun i => (aux_lem_4247 _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 aux_sym_5940) (r _)]
  refine mul_mem (const G R (of_ring_hom_lem_117 R g2 h_step_17050) (fun i => (aux_lem_4247 _).2 fun O o => (aux_lem_4247 _).1 (h_step_25330 i) O fun a => ?_) O fun a c => ?_)
    ((aux_lem_4247 _).1 (h_step_25330 i) O o)
  · have := aux_decl_721 (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((aux_lem_4247 _).1 (h_step_41897 j) O o) (one_mem _)) a
    rwa [eval₂_at_one, eval_eq_lem_129] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end aux_sym_6671.AuxNs64.P
