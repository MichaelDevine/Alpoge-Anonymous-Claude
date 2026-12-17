module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64
public import Proofs.Derivation.DerivationMatrixAlgHomEqZero
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly111

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open NumberField Module Polynomial IntermediateField aux_sym_5167.V Finset

namespace AuxNs2923

section h_step_22859

variable {R F : Type} [Field R] [Field F] (z : AuxStruct13 R F)

private theorem aux_sym_6400 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_lem_530 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem aux_lem_585 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem aux_eq_lem_77 {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using aux_sym_290 z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [aux_lem_530 z hi' h'.1, h'.2]⟩

end h_step_22859

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def algHomDef_221 (z : AuxStruct13 R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : AuxStruct2 F M L) : AuxStruct2 R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [aux_sym_290]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [aux_lem_319]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [aux_eq_lem_77 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [aux_lem_530 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [aux_lem_585 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section AuxNs4363

private theorem sum_eq_of_finset_lem_65 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem eq_of_derivation_lem_660 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem aux_mem_lem_2002 {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : AuxStruct2 R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M))

private theorem aux_eq_zero_lem_2014 (l : M) {u : P.L} (hu : u ∈ P.aux_sym_60 (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.fld_2950]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu aux_sym_6589 => rw [map_add, hu, aux_sym_6589, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem aux_eq_lem_3956 (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.fld_2950, ↓reduceIte]

private theorem matrix_eq_lem_220 (a j : 𝓑.AuxNs73) :
    aux_decl_104 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j := by
  simp only [aux_decl_104, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.fld_2950,
    Sum.inl.injEq, 𝓑.fld_969, map_one]
  simp

private theorem matrix_sum_eq_lem_6 (l : M) (j : 𝓑.AuxNs73) (n : ℕ) :
    (P.pd (.inr l))^[n] (auxDef_189 P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j := by
  rw [auxDef_189, sum_eq_of_finset_lem_65]
  refine sum_congr rfl fun a _ => ?_
  rw [matrix_eq_lem_220, eq_of_derivation_lem_660 _ (aux_eq_zero_lem_2014 P l (AuxNs5988.matrix_mem_lem_2 P a j)), aux_sym_317,
    aux_eq_lem_3956]

end AuxNs4363

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {y : K} {H : ℝ}
  {q : 𝓑.AuxNs73 → aux_decl_252 F K} {M : Type} [DecidableEq M] {x : M → aux_decl_252 F K} {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)}
  {z : AuxStruct13 P.L F}

private theorem aux_sym_10755 (hPl : ∀ j, AuxNs5089 𝓑 y H (q j)) (j : 𝓑.AuxNs73) (b : 𝓑.AuxNs73) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem aux_lem_13348 (hPl : ∀ j, AuxNs5089 𝓑 y H (q j)) (hN : AuxNs2745 𝓑 q) (hz : DerivationAlgHomStruct2 P z (Sum.elim q x))
    (a j : 𝓑.AuxNs73) : (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j) = matrixDef_272 𝓑 q a j := by
  have hm : ∀ j b, aux_sym_317 P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (aux_sym_10755 hPl j b)).1
  let N : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 z.A := Matrix.of fun j b => ⟨aux_sym_317 P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => aux_sym_317 P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨aux_sym_317 P (.inl j) b, hm j b⟩ = _
    rw [← aux_sym_6400 z (hm j b)]
    exact (hz.mem (.inl j) _ (aux_sym_10755 hPl j b)).2
  have h_step_37899 : z.φ N.det = (Matrix.of fun j b => aux_sym_42 (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have h_step_8017 : (N.det : P.L) ∈ z.A := N.det.2
  have aux_sym_6653 : z.val (N.det : P.L) ≠ 0 := by
    rw [aux_sym_6400 z h_step_8017]
    exact h_step_37899 ▸ hN.2.2
  have aux_sym_8036 : (N.det : P.L) ≠ 0 := fun h => aux_sym_6653 (by rw [h, aux_sym_290])
  have h_step_55331 : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ h_step_8017 aux_sym_6653
  have h_step_38575 : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ aux_sym_8036]; exact aux_lem_319 z
    rw [aux_lem_585 z h_step_55331 h_step_8017, aux_sym_6400 z h_step_8017] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have h_step_3704 : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem h_step_55331 h_step_3704, ?_⟩
  rw [aux_lem_585 z h_step_55331 h_step_3704, h_step_38575, aux_sym_6400 z h_step_3704, matrixDef_272, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem aux_mem_lem_26 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : AuxStruct2 R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem alg_hom_sum_eq_of_number_field_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (aux_sym_5794 : AuxNs1781)
    (O : aux_decl_252 F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    aux_sym_42 O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, aux_sym_42 O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (aux_sym_5794 F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end AuxNs2923

open AuxNs2923 in
theorem aux_lem_31461 : AuxNs2923 := by
  intro aux_sym_5794 h_step_4434 F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b aux_sym_6924
  classical
  let S' := algHomDef_221 z hz.const S
  change Φ.aux_decl_420 (Y.aux_sym_308 l n) a b ∈ S'.V _ _ _
  have h_step_25556 : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have aux_sym_2511 : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, aux_sym_6589⟩ := hz.mem (.inr l) _ (h_step_25556 hf r)
    exact ⟨hA, by rw [aux_sym_6589]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, cardProdDef_3 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((aux_sym_5794 F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have aux_sym_3753 : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := aux_sym_2511 hΓ.1 (r := 1) (by omega)
    simpa [𝓑.fld_969] using h
  have hK : ∀ j, Φ.aux_decl_420 (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (aux_sym_5794 F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have h_step_37899 : aux_sym_42 (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : algHomEvalSumDef_5 𝓑 e a b ∈ (q j).1 := by
      rw [algHomEvalSumDef_5, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ h_step_37899)
    obtain ⟨hA, aux_sym_6589⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [aux_sym_6589]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have aux_sym_2720 : ∀ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [matrix_sum_eq_lem_6]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => h_step_25556 (hΓ.2.2.1 a') n
    have h_step_12338 : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = aux_sym_42 (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.AuxNs73), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (h_step_12338 a').1 (aux_lem_13348 hPl hN hz a' j).1
    obtain ⟨hsA, aux_sym_4750⟩ := sum_lem_4 z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [aux_sym_4750]
    have h_step_48648 : (⇑𝓑.D)^[n] (algHomSumDef_2 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (matrixDef_272 𝓑 q a' j) := by
      rw [algHomSumDef_2, sum_eq_of_finset_lem_65]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, eq_of_derivation_lem_660 _ (Derivation.map_algebraMap _ _)]
    have aux_sym_1515 : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a' j) = aux_sym_42 (x l) ((⇑𝓑.D)^[n] (algHomSumDef_2 𝓑 q j)) := by
      rw [h_step_48648, alg_hom_sum_eq_of_number_field_lem_2 aux_sym_5794 (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [aux_lem_585 z (h_step_12338 a').1 (aux_lem_13348 hPl hN hz a' j).1, (h_step_12338 a').2, (aux_lem_13348 hPl hN hz a' j).2]
    rw [aux_sym_1515]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (aux_sym_5167.aux_sym_9420.aux_lem_12140 F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.aux_decl_420 (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) * Φ.aux_decl_420 (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.aux_decl_420 (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) * Φ.aux_decl_420 (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.aux_decl_420 (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.AuxNs73) := by
    rw [hΦ, aux_eq_lem_3956]
    exact aux_mem_lem_26 S' (S'.mul_mem _ _ _ _ _ _ _ _ (aux_sym_2511 (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) aux_sym_3753)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (auxDef_189 P l j) * Φ.aux_decl_420 (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.AuxNs73) := by
    have h := (h_step_4434 P.L M L S').1 𝓑.AuxNs73 univ
      (fun j => (P.pd (.inr l))^[n] (auxDef_189 P l j) * Φ.aux_decl_420 (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.AuxNs73)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => aux_mem_lem_26 S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (aux_sym_2720 j) (hK j)) aux_sym_3753)
        rfl (by norm_num) le_rfl)
    exact aux_mem_lem_26 S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := aux_mem_lem_2002 S' (j := n) (by omega)
  exact aux_mem_lem_26 S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end AuxNs3019.AuxNs6255
