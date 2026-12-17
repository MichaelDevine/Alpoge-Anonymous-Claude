import Proofs.Valuation.ValuationDerivationAlgHom8

noncomputable section

namespace aux_sym_5167.AuxNs899

open aux_sym_5167.AuxNs3564
open Classical


namespace IntermediateFieldValuationNs60

def auxDef_12716 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' auxDef_12716

theorem aux_mono_lem_13 : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [auxDef_12716, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def primeNormDef_8 (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def primeDef_114 (p : ℕ) [Fact p.Prime] : Type := Quotient (primeNormDef_8 p)

def rep {p : ℕ} [Fact p.Prime] (q : primeDef_114 p) : PadicAlgCl p := (Quotient.out q).1

theorem norm_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (q : primeDef_114 p) : ‖rep q‖ = 1 := (Quotient.out q).2

def aux_sym_62 (p : ℕ) [Fact p.Prime] : primeDef_114 p := Quotient.mk _ ⟨1, norm_one⟩

structure AuxNs2322 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  aux_sym_5730 : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def aux_decl_808 {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def mvpolyPrimeDef_2 (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def mvpolyPrimeDef_19 {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def valuationDerivationAlgHomDef_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct121 l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ aux_sym_49 p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, aux_sym_6360 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure aux_decl_571 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)) (h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3))
    (aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (primeDef_114 p)) → Valuation F Γ) : Prop where
  aux_sym_3447 : normDef_18 p l
  flow : aux_decl_37 D
  aux_sym_7269 : 1 < ‖α‖
  aux_sym_9805 : AuxNs2322 D α X Y Z
  fld_2338 : AuxNs2322 D α Z X Y
  aux_sym_8268 : zp = Z / X
  alg_hom_fld_8 : h_step_8748.toAuxStruct28.AuxNs1035 (Z / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_10 : AuxNs3358 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_22 : h_step_15987.toAuxStruct28.AuxNs1035 (Y / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_4 : AuxNs3358 zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_36 : ∀ q, (aux_sym_8701 q).toAuxStruct28.AuxNs1035 (Z / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_34 : ∀ q, AuxNs3358 (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  aux_sym_2176 : valuationDerivationAlgHomDef_2 h_step_8748 true (w none)
  fld_1322 : valuationDerivationAlgHomDef_2 h_step_15987 false (w (some none))
  fld_1530 : ∀ q, valuationDerivationAlgHomDef_2 (aux_sym_8701 q) true (w (some (some q)))

def aux_sym_6643 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (primeDef_114 p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (aux_sym_62 p)))).map proj aux_mono_lem_13

def derivationAlgHomPrimeDef {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)) (h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3))
    (aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (primeDef_114 p)) → F → F
  | none => h_step_8748.δ 0
  | some none => h_step_15987.δ 0
  | some (some q) => (aux_sym_8701 q).δ 0

def aux_sym_4636 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (primeDef_114 p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def aux_sym_4171 {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (primeDef_114 p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def derivationAlgHomPrimeDef_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p), AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, AuxStruct121 l D (aux_sym_4636 v i) (aux_sym_4171 α i)
  | (j, none) => h_step_8748 j
  | (j, some q) => aux_sym_8701 j q

structure AuxStruct302 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p), AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  aux_sym_3447 : normDef_18 p l
  flow : aux_decl_37 D
  aux_sym_7269 : 1 < ‖α‖
  aux_sym_9805 : ∀ j, AuxNs2322 D α (v j) (v (j + 1)) (v (j + 2))
  alg_hom_fld_8 : ∀ j, (h_step_8748 j).toAuxStruct28.AuxNs1035 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_10 : ∀ j, AuxNs3358 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_36 : ∀ j q, (aux_sym_8701 j q).toAuxStruct28.AuxNs1035 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  alg_hom_fld_34 : ∀ j q, AuxNs3358 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def aux_sym_6150 {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (primeDef_114 p)) → (Fin 3 × Option (primeDef_114 p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem ne_zero_of_poly_lem_32 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h_step_830 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have h_step_48140 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul h_step_830 h_step_48140, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem alg_hom_ne_zero_of_intermediate_field_lem {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, ne_zero_of_poly_lem_32 α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem aux_eq_zero_lem_219 {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (aux_sym_8200 : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, aux_sym_8200, sub_self, zero_div]

open Polynomial in
theorem intermediate_field_poly_eq_zero_of_alg_hom_lem {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (aux_sym_8200 : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := aux_eq_zero_lem_219 _ a b c hsum aux_sym_8200
    simpa [hg] using this
  · intro hs r hr
    apply alg_hom_ne_zero_of_intermediate_field_lem α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem intermediate_field_finrank_eq_of_alg_hom_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (aux_sym_8200 : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, aux_sym_5102⟩ := intermediate_field_poly_eq_zero_of_alg_hom_lem α a b c hsum aux_sym_8200
  have ha : a ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hb : b ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (aux_sym_5102 hs)
  have aux_sym_2099 := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination aux_sym_8200)
    rw [hc']; field_simp
  have aux_sym_10160 : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact aux_sym_10160
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← aux_sym_2099, hd]

theorem of_alg_hom_lem_150 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (aux_sym_8200 : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := intermediate_field_poly_eq_zero_of_alg_hom_lem α a b c hsum aux_sym_8200
  have ha0 : a ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ aux_sym_989] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination aux_sym_8200)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem eq_of_derivation_lem_549 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (aux_sym_8200 : a * b * c = 1) (aux_sym_572 : D a = a * (c - b)) (aux_sym_3338 : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hb : b ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have h := congrArg D aux_sym_8200
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, aux_sym_572, aux_sym_3338] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem of_intermediate_field_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (aux_sym_8200 : a * b * c = 1)
    (aux_sym_572 : D a = a * (c - b)) (aux_sym_3338 : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : AuxNs2322 D α a b c :=
  have h_step_31574 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := of_alg_hom_lem_150 α a b c hsum aux_sym_8200 hs
    exact halg h1 h2 h3
  { sum := hsum, prod := aux_sym_8200, dX := aux_sym_572, aux_sym_5730 := aux_sym_3338, gen := hgen, free := h_step_31574,
    deg := intermediate_field_finrank_eq_of_alg_hom_lem_2 α a b c hsum aux_sym_8200 h_step_31574 hgen }

open Polynomial in
theorem alg_hom_ne_zero_of_derivation_prime_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : aux_decl_799 D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have aux_sym_8921 : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at aux_sym_8921
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : aux_decl_799 D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, AuxNs2322 D α (aux_decl_808 x y j) (aux_decl_808 x y (j + 1)) (aux_decl_808 x y (j + 2)) := by
  obtain ⟨hx, hy, h_step_12033⟩ := alg_hom_ne_zero_of_derivation_prime_lem_5 hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have aux_sym_8200 : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, h_step_12033, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have aux_sym_5730 : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have aux_sym_5989 := eq_of_derivation_lem_549 D _ _ _ aux_sym_8200 dX aux_sym_5730
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have aux_sym_7960 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set aux_sym_5432 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have h_step_40408 : y ∈ aux_sym_5432 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have aux_sym_5944 : x ^ 2 / y ∈ aux_sym_5432 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ aux_sym_5432 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem h_step_40408 aux_sym_5944
    have aux_sym_8036 : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ aux_sym_5432 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff aux_sym_8036]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem h_step_40408 2) h_step_40408)
        (sub_mem hx2 (mul_mem (aux_sym_5432.algebraMap_mem α) h_step_40408))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_step_40408
  have aux_sym_5444 : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set aux_sym_10280 := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ aux_sym_10280 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have aux_sym_3668 : -y / x ∈ aux_sym_10280 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ aux_sym_10280 := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem aux_sym_3668 hm1
    have aux_sym_8036 : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ aux_sym_10280 := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff aux_sym_8036, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 aux_sym_3668)
        (sub_mem (pow_mem aux_sym_3668 2) (mul_mem (aux_sym_10280.algebraMap_mem α) aux_sym_3668))
    have h_step_40408 : y ∈ aux_sym_10280 := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem aux_sym_3668) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_step_40408
  have aux_sym_10162 : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have aux_sym_3668 : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem aux_sym_3668)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have aux_sym_8036 : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have h_step_40408 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff aux_sym_8036]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_step_40408
  have t0 : AuxNs2322 D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    of_intermediate_field_derivation_lem D α _ _ _ hsum aux_sym_8200 dX aux_sym_5730 aux_sym_7960 fun _ h _ => hY h
  have t1 : AuxNs2322 D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    of_intermediate_field_derivation_lem D α _ _ _ (by linear_combination hsum) (by linear_combination aux_sym_8200)
      aux_sym_5730 aux_sym_5989 aux_sym_5444 fun h _ _ => hY h
  have t2 : AuxNs2322 D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    of_intermediate_field_derivation_lem D α _ _ _ (by linear_combination hsum) (by linear_combination aux_sym_8200)
      aux_sym_5989 dX aux_sym_10162 fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def subringPrimeNormDef_2 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mvpoly_norm_le_of_prime_lem {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (subringPrimeNormDef_2 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (subringPrimeNormDef_2 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem mvpoly_coeff_eq_lem_65 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem alg_hom_norm_ne_zero_of_derivation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : AuxNs2322 D α X Y Z) (hα : 1 < ‖α‖) :
    AuxNs454 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (mvpolyPrimeDef_2 p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → AuxNs454 (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (mvpolyPrimeDef_19 (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have h_step_31574 := ht.free
  have aux_sym_8921 := ht.deg
  rw [hsY] at hgen h_step_31574 aux_sym_8921
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have aux_sym_4295 : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, h_step_31574, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (subringPrimeNormDef_2 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        mvpolyPrimeDef_2 p := by
      simp [mvpolyPrimeDef_2]
    rw [← h]
    exact mvpoly_norm_le_of_prime_lem _ m
  · show ‖MvPolynomial.constantCoeff (mvpolyPrimeDef_2 p)‖ < 1
    simp [mvpolyPrimeDef_2]
  · rw [mvpoly_coeff_eq_lem_65]
    simp [mvpolyPrimeDef_2]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, aux_sym_4295]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [mvpolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [aux_sym_8921]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [mvpolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have h_step_23635 : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have h_step_55372 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h_step_31574.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (subringPrimeNormDef_2 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, h_step_55372⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = mvpolyPrimeDef_19 (α⁻¹ ^ 3) a := by
        simp [mvpolyPrimeDef_19]
      rw [← h]
      exact mvpoly_norm_le_of_prime_lem _ m
    · have h : MvPolynomial.constantCoeff (mvpolyPrimeDef_19 (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [mvpolyPrimeDef_19]
      show ‖MvPolynomial.constantCoeff (mvpolyPrimeDef_19 (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_step_55372)).trans_lt hca
    · rw [mvpoly_coeff_eq_lem_65]
      simp [mvpolyPrimeDef_19]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ h_step_23635
      simp only [mvpolyPrimeDef_19, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * aux_sym_4295 -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, aux_sym_8921]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ h_step_23635, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero h_step_23635) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [mvpolyPrimeDef_19, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.aux_sym_5730, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have aux_sym_7858 : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have aux_sym_755 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -aux_sym_7858 + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at aux_sym_755
      exact hA aux_sym_755.symm
    have aux_sym_5944 : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination aux_sym_755
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [aux_sym_5944]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at aux_sym_8921
    norm_num at aux_sym_8921

theorem aux_eq_lem_8746 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem aux_lt_lem_553 {γ : Γ} (hl : aux_sym_6360 γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [aux_eq_lem_8746 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (aux_sym_6360 γ, -aux_sym_9748 γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem aux_le_lem_5378 {γ : Γ} (ho : aux_sym_9748 γ = 0) (hl : aux_sym_6360 γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [aux_eq_lem_8746 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem alg_hom_norm_le_of_derivation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => aux_lt_lem_553 ?_,
    fun ht => aux_le_lem_5378 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem alg_hom_eq_of_derivation_prime_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : AuxNs2322 D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.aux_sym_5730] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem alg_hom_norm_eq_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : AuxNs2322 D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3), H.toAuxStruct28.AuxNs1035 (Z / algebraMap (PadicAlgCl p) F α) → H.auxDef_11277) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.toAuxStruct28.AuxNs1035 (Z / algebraMap (PadicAlgCl p) F α) → H.auxDef_11277 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have h_step_33170 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := alg_hom_eq_of_derivation_prime_lem_7 ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((alg_hom_norm_le_of_derivation_lem_3 H.toAuxStruct28 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have h_step_23635 : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := alg_hom_norm_le_of_derivation_lem_3 H.toAuxStruct28 b ρ
    have h_step_24935 : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [h_step_24935, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.aux_sym_3533 b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem norm_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_step_17229 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have aux_sym_2961 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_step_17229 (max_lt hA one_pos)
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero aux_sym_1930)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem alg_hom_norm_eq_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct121 l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have h_step_3491 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ h_step_3491
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) +
        aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ h_step_35766 h_step_20271
    have h_step_2206 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) h_step_35766
    have h_step_44950 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) h_step_35766
    have h_step_41279 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h_step_2206
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : aux_sym_7570 c 0 σ := ⟨Or.inr rfl, h_step_41279, h_step_20271, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact h_step_2206⟩
      have h1 := hr σ hadm (by simpa using h_step_44950)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h_step_19439 : 0 < ‖σ‖ := norm_pos_iff.mpr h_step_41279
      have aux_sym_2075 : c / (c / σ) = σ := by field_simp
      have hadm : aux_sym_7570 c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc h_step_41279, ?_, ?_⟩
        · rw [norm_div, div_lt_one h_step_19439]; exact h_step_2206
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ h_step_19439]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [aux_sym_2075] using h_step_44950)
      rw [H.norm] at h1
      simpa [aux_sym_2075] using h1
  obtain ⟨σ1, h_step_55372, h1b⟩ := norm_lt_of_prime_lem_8 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h_step_30231, h2b⟩ := norm_lt_of_prime_lem_8 (p := p) ‖σ1‖ h1b
  have aux_sym_5336 := key σ1 h_step_55372 h1b
  have aux_sym_5555 := key σ2 (lt_trans h_step_55372 h_step_30231) h2b
  have h_step_55469 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) h_step_55372
  have aux_sym_5417 : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log h_step_55469 h_step_30231
  have ho : (aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at aux_sym_5336
  linarith

theorem aux_eq_lem_1722 (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, auxDef_12716, aux_sym_6360, WithZero.unzero_coe]

theorem aux_eq_zero_lem_573 (γ : Γ) : aux_sym_9748 (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [aux_sym_9748]
  · rw [aux_eq_lem_1722 γ h]
    simp [aux_sym_9748, WithZero.unzero_coe]

theorem alg_hom_eq_zero_of_valuation_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    aux_sym_6643 w (p : F) < 1 ∧ (∀ g, aux_sym_9748 (aux_sym_6643 w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, aux_sym_6643 w g = aux_sym_6643 w (algebraMap (PadicAlgCl p) F c)) ∧
    aux_sym_49 p (aux_sym_6643 w) ((aux_sym_8701 (aux_sym_62 p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), aux_sym_9748 (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have aux_sym_4939 := h.fld_1530 (aux_sym_62 p)
  have hw0 : ∀ g, aux_sym_6643 w g = proj (w (some (some (aux_sym_62 p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → aux_sym_9748 (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      aux_sym_6360 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact alg_hom_norm_eq_zero_of_valuation_lem _ _ _ h.aux_sym_2176.1 t ht
    · exact alg_hom_norm_eq_zero_of_valuation_lem _ _ _ h.fld_1322.1 t ht
    · exact alg_hom_norm_eq_zero_of_valuation_lem _ _ _ (h.fld_1530 q).1 t ht
  have h_step_44515 : ∀ g g', g ≠ 0 → g' ≠ 0 → aux_sym_6360 (w (some (some (aux_sym_62 p))) g) =
      aux_sym_6360 (w (some (some (aux_sym_62 p))) g') →
      aux_sym_6643 w g = aux_sym_6643 w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, aux_eq_lem_1722 _ ((Valuation.ne_zero_iff _).mpr hg),
      aux_eq_lem_1722 _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => aux_eq_zero_lem_573 _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h_step_38071 : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (aux_sym_62 p))) _ hp0).2
    have aux_sym_8036 : w (some (some (aux_sym_62 p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [h_step_38071, hw0, aux_eq_lem_1722 _ aux_sym_8036,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, aux_sym_799, aux_sym_4050⟩ := aux_sym_4939.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have aux_sym_9449 : t = 0 := aux_sym_4050.mpr hg
      simp [hg, aux_sym_9449]
    · have aux_sym_9449 : t ≠ 0 := fun h0 => hg (aux_sym_4050.mp h0)
      apply h_step_44515 _ _ hg ((map_ne_zero _).mpr aux_sym_9449)
      rw [aux_sym_799, (hconst (some (some (aux_sym_62 p))) t aux_sym_9449).2]
  · have hA := aux_sym_4939.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (aux_sym_62 p))) _)
          ≤ proj (w (some (some (aux_sym_62 p))) (p : F) *
            max (w (some (some (aux_sym_62 p))) g) (w (some (some (aux_sym_62 p))) g')) :=
            aux_mono_lem_13 (hA.add g g')
        _ = _ := by rw [map_mul, aux_mono_lem_13.map_max]
    · simp only [hw0]
      calc proj (w (some (some (aux_sym_62 p))) _)
          ≤ proj (w (some (some (aux_sym_62 p))) (p : F) *
            (w (some (some (aux_sym_62 p))) g * w (some (some (aux_sym_62 p))) g')) :=
            aux_mono_lem_13 (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (aux_sym_62 p))) _)
          ≤ proj (w (some (some (aux_sym_62 p))) (p : F) * w (some (some (aux_sym_62 p))) (p : F)) :=
            aux_mono_lem_13 hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, aux_sym_9748]
    · exact (hconst d t ht).1


theorem aux_eq_lem_5153 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem aux_eq_lem_995 (r : ℝ) (k : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [aux_sym_6360]

theorem aux_eq_lem_1085 (r : ℝ) (k : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [aux_sym_9748]

theorem aux_eq_lem_8345 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_6360 (γ * δ) = aux_sym_6360 γ + aux_sym_6360 δ := by
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  obtain ⟨r', k', rfl⟩ := aux_eq_lem_5153 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, aux_eq_lem_995]

theorem aux_eq_lem_5953 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  obtain ⟨r', k', rfl⟩ := aux_eq_lem_5153 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, aux_eq_lem_1085]
  ring

theorem aux_eq_lem_1463 (γ : Γ) : aux_sym_6360 γ⁻¹ = -aux_sym_6360 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [aux_sym_6360]
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, aux_eq_lem_995]

theorem aux_eq_lem_8767 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : aux_sym_6360 (γ ^ n) = n * aux_sym_6360 γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact aux_eq_lem_995 0 0
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_8345 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem aux_iff_lem_1506 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : aux_sym_9748 γ = 0) (h2 : aux_sym_9748 δ = 0) :
    γ < δ ↔ aux_sym_6360 γ < aux_sym_6360 δ := by
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  obtain ⟨r', k', rfl⟩ := aux_eq_lem_5153 δ hδ
  rw [aux_eq_lem_1085] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [aux_eq_lem_995, aux_eq_lem_995, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem aux_eq_lem_312 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : aux_sym_9748 γ = 0) (h2 : aux_sym_9748 δ = 0)
    (h : aux_sym_6360 γ = aux_sym_6360 δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  obtain ⟨r', k', rfl⟩ := aux_eq_lem_5153 δ hδ
  rw [aux_eq_lem_1085] at h1 h2
  rw [aux_eq_lem_995, aux_eq_lem_995] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem aux_eq_lem_1616 (γ : Γ) : aux_sym_6360 (proj γ) = aux_sym_6360 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [aux_sym_6360]
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  simp [proj, auxDef_12716, aux_sym_6360]

theorem aux_eq_zero_lem_662 (γ : Γ) : aux_sym_9748 (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [aux_sym_9748]
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  simp [proj, auxDef_12716, aux_sym_9748]

theorem aux_eq_zero_lem_1792 : aux_sym_6360 (1 : Γ) = 0 := aux_eq_lem_995 0 0

theorem aux_eq_zero_lem_1598 : aux_sym_9748 (1 : Γ) = 0 := by
  exact aux_eq_lem_1085 0 0

theorem aux_lt_lem_1215 (γ : Γ) (hγ : γ ≠ 0) (h : aux_sym_6360 γ < 0 ∨ (aux_sym_6360 γ = 0 ∧ 0 < aux_sym_9748 γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := aux_eq_lem_5153 γ hγ
  rw [aux_eq_lem_995, aux_eq_lem_1085] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aux_eq_lem_14084 (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem ne_zero_of_valuation_derivation_lem_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct121 l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, aux_sym_7570 c 0 (ρ n))
    (aux_sym_9899 : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, aux_sym_6360 (H.v 0 (ρ n) g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := aux_sym_9899 n
    have aux_sym_8036 : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm aux_sym_8036))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), aux_sym_9899 n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, aux_sym_9899 n]

theorem eq_of_valuation_lem_141 {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : aux_sym_6360 (v y) ≠ aux_sym_6360 (v u)) :
    aux_sym_6360 (v (y - u)) = max (aux_sym_6360 (v y)) (aux_sym_6360 (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (aux_iff_lem_1506 _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (aux_iff_lem_1506 _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem alg_hom_norm_eq_of_valuation_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, aux_sym_9748 (v n g) = 0)
    (hk : ∀ n t, aux_sym_6360 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (aux_sym_6640 : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, aux_sym_6360 (v n y) = k * (L / (n + 1)))
    (aux_sym_8036 : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, aux_sym_6360 (v n g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * (L / (n + 1))) :
    ∀ t, aux_sym_6360 (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (aux_sym_8036 t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using aux_sym_8036 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact aux_eq_lem_14084 _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      aux_sym_6360 (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [eq_of_valuation_lem_141 (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have h_step_12154 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff h_step_12154).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine aux_eq_lem_14084 (aux_sym_6360 (w (y - algebraMap (PadicAlgCl p) F t))) (aux_sym_9748 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_step_40366 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases aux_sym_6640 with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt h_step_12154)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases aux_sym_6640 with rfl | rfl
    · refine aux_eq_lem_14084 (aux_sym_6360 (w (y - algebraMap (PadicAlgCl p) F t))) (aux_sym_9748 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine aux_eq_lem_14084 (aux_sym_6360 (w (y - algebraMap (PadicAlgCl p) F t))) (aux_sym_9748 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff h_step_12154.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine aux_eq_lem_14084 (aux_sym_6360 (w (y - algebraMap (PadicAlgCl p) F t))) (aux_sym_9748 (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_step_40366 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases aux_sym_6640 with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem lt_of_valuation_lem_172 {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, aux_sym_9748 (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, aux_sym_6360 (v n g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, aux_sym_6360 (w g) + aux_sym_9748 (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (aux_iff_lem_1506 _ _ h0 one_ne_zero (hr n g) aux_eq_zero_lem_1598).mp (hlt n)
    rwa [aux_eq_zero_lem_1792] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply aux_lt_lem_1215 _ hw
  rcases lt_trichotomy (aux_sym_6360 (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < aux_sym_9748 (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(aux_sym_9748 (w g) : ℝ) * L| / aux_sym_6360 (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have h_step_28705 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(aux_sym_9748 (w g) : ℝ) * L| < aux_sym_6360 (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(aux_sym_9748 (w g) : ℝ) * L| ≤ (aux_sym_9748 (w g) : ℝ) * L := neg_abs_le _
    have h4 : (aux_sym_9748 (w g) : ℝ) * (L / (n + 1)) = (aux_sym_9748 (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (aux_sym_9748 (w g) : ℝ) * L / (n + 1) * (n + 1) = (aux_sym_9748 (w g) : ℝ) * L := by field_simp
    nlinarith

theorem eq_of_valuation_lem_447 {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (h_step_25833 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have h_step_35541 : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have aux_sym_10642 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_25833
  have aux_sym_4595 : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl h_step_35541
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr aux_sym_10642)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v aux_sym_4595]

theorem norm_log_eq_of_derivation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c)
    (ρ : PadicAlgCl p) (h : aux_sym_7570 c 0 ρ) : aux_sym_6360 (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.aux_sym_3533 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem norm_log_lt_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hk : ∀ t, aux_sym_6360 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (h_step_2415 : aux_sym_6360 (v zp) = Real.log ‖ρ‖) (h_step_36804 : ‖ρ‖ < 1)
    (h_step_22640 : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (h_step_25833 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    aux_sym_6360 (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have h_step_4685 : 0 < ‖ρ‖ := norm_pos_iff.mpr h_step_22640
  have h_step_32145 : Real.log ‖ρ‖ < 0 := Real.log_neg h_step_4685 h_step_36804
  have h_step_11606 : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at h_step_2415
    have : aux_sym_6360 (0 : Γ) = 0 := by simp [aux_sym_6360]
    linarith
  have h_step_27208 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_11606
  have h_step_3380 : v zp < 1 := (aux_iff_lem_1506 _ _ h_step_27208 one_ne_zero (hr _)
      aux_eq_zero_lem_1598).mpr
    (by rw [h_step_2415, aux_eq_zero_lem_1792]; exact h_step_32145)
  have h_step_1812 : v (1 + zp) = 1 := v.map_one_add_of_lt h_step_3380
  have h_step_4851 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have aux_sym_5102 := eq_of_valuation_lem_447 v η' _ hη h_step_25833 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have h_step_20045 : aux_sym_6360 (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [aux_sym_5102, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, h_step_1812, one_pow, mul_one,
      div_eq_mul_inv, aux_eq_lem_8345 _ _ hvc (inv_ne_zero h_step_27208), aux_eq_lem_1463, hk,
          h_step_2415]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, h_step_1812, h_step_4851, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have h_step_46391 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_25833
  have hsum := congrArg aux_sym_6360 hs'
  rw [aux_eq_lem_8345 _ _ hvs h_step_46391, aux_eq_zero_lem_1792, h_step_20045] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, h_step_1812, h_step_4851, mul_one, mul_one] at this
  rw [this]; exact h_step_3380

theorem alg_hom_norm_eq_of_valuation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, aux_sym_6360 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, aux_sym_6360 (v n g) = aux_sym_6360 (w g) + aux_sym_9748 (w g) * (L / (n + 1))) :
    ∀ t, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [aux_sym_6360]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact aux_eq_lem_14084 (aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)))
    (aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem norm_log_eq_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, aux_sym_6360 (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (aux_sym_8036 : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (h_step_25833 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    aux_sym_6360 (w η) = Real.log ‖c‖ := by
  have aux_sym_5102 := eq_of_valuation_lem_447 w η _ hη h_step_25833 heq
  have hs0 : s ≠ 0 := by simpa using aux_sym_8036 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have h_step_55745 : 1 + s ≠ 0 := by rw [h1s]; exact aux_sym_8036 _
  have hls : aux_sym_6360 (w s) = 0 := by simpa using hS 0
  have h_step_917 : aux_sym_6360 (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have h_step_34583 : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_step_55745
  rw [aux_sym_5102, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    aux_eq_lem_8345 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ h_step_34583),
    aux_eq_lem_8345 _ _ hvc (inv_ne_zero hws), aux_eq_lem_1463,
    aux_eq_lem_8767 _ h_step_34583, hC, hls, h_step_917]
  ring

theorem norm_eq_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem alg_hom_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem alg_hom_eq_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem aux_eq_zero_lem_1467 : aux_sym_6360 (1 : Γ) = 0 :=
  show aux_sym_6360 ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    aux_eq_lem_995 0 0

theorem aux_eq_zero_lem_859 : aux_sym_9748 (1 : Γ) = 0 := by
  have h := aux_eq_lem_1085 0 0
  rw [neg_zero] at h
  exact h

theorem le_of_valuation_lem_319 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (ω g) = 0) (x : F) (h : aux_sym_6360 (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (aux_iff_lem_1506 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    aux_eq_zero_lem_859 (hr x)).mp hc
  rw [aux_eq_zero_lem_1467] at h'
  linarith

theorem lt_of_valuation_lem_25 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (ω g) = 0) (x : F) (h : aux_sym_6360 (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (aux_iff_lem_1506 (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    aux_eq_zero_lem_859).mpr (by rw [aux_eq_zero_lem_1467]; exact h)

theorem eq_of_valuation_lem_366 {F : Type} [Field F] (aux_sym_7273 aux_sym_5193 : Valuation F Γ)
    (hr1 : ∀ g, aux_sym_9748 (aux_sym_7273 g) = 0) (aux_sym_4352 : ∀ g, aux_sym_9748 (aux_sym_5193 g) = 0) (x : F)
    (h : aux_sym_6360 (aux_sym_7273 x) = aux_sym_6360 (aux_sym_5193 x)) : aux_sym_7273 x = aux_sym_5193 x := by
  by_cases hx : x = 0
  · simp [hx]
  exact aux_eq_lem_312 _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (aux_sym_4352 x) h

theorem poly_aeval_eq_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (aux_sym_7273 aux_sym_5193 : Valuation F Γ)
    (hk : ∀ t, aux_sym_7273 (algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, aux_sym_7273 (s - algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : aux_sym_7273 (Polynomial.aeval s P) = aux_sym_5193 (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem eq_of_intermediate_field_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (aux_sym_7273 aux_sym_5193 : Valuation F Γ)
    (hk : ∀ t, aux_sym_7273 (algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, aux_sym_7273 (s - algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : aux_sym_7273 g = aux_sym_5193 g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, poly_aeval_eq_of_valuation_lem_3 s aux_sym_7273 aux_sym_5193 hk hs r,
    poly_aeval_eq_of_valuation_lem_3 s aux_sym_7273 aux_sym_5193 hk hs q]

def auxDef_13918 {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * auxDef_13918 a n ^ 2 - auxDef_13918 a n ^ 3

theorem mem_of_intermediate_field_lem_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : auxDef_13918 a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem aux_le_lem_428 (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem le_of_valuation_lem_32 {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem prod_le_of_valuation_finset_lem_2 {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (le_of_valuation_lem_32 ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem mvpoly_aeval_le_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (prod_le_of_valuation_finset_lem_2 ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem mvpoly_aeval_mem_of_intermediate_field_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem le_of_valuation_lem_395 {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (aux_sym_5102 : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (auxDef_13918 a n) ≤ ω η ∧ ω (η - auxDef_13918 a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact aux_le_lem_428 _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (aux_le_lem_428 _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -aux_sym_5102
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [auxDef_13918, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := auxDef_13918 a n with he
    have aux_sym_6565 : auxDef_13918 a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [aux_sym_6565]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination aux_sym_5102
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have h_step_19185 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have h_step_12763 : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (aux_le_lem_428 _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (h_step_12763 η le_rfl) h_step_19185) (h_step_12763 e ih1)

theorem le_of_valuation_lem_42 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (ω g) = 0) (x z : F) (hx : aux_sym_6360 (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have h_step_45611 : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr h_step_45611
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (aux_sym_6360 (ω z) / aux_sym_6360 (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, aux_iff_lem_1506 _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    h_step_45611 (hr _) (hr _), ω.map_pow, aux_eq_lem_8767 _ hxz]
  have h_step_45970 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : aux_sym_6360 (ω z) / aux_sym_6360 (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem alg_hom_norm_le_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_step_31574 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (ω g) = 0) (hk : ∀ t, aux_sym_6360 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, aux_sym_6360 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : aux_sym_6360 (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h_step_31574 (isAlgebraic_zero)
  have aux_sym_2965 : aux_sym_6360 (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := aux_eq_lem_312 _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) aux_eq_zero_lem_859 (by rw [aux_sym_2965, aux_eq_zero_lem_1467])
  have aux_sym_6640 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    le_of_valuation_lem_319 ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, aux_sym_6640, ?_, (lt_of_valuation_lem_25 ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact aux_sym_6640 c hc.le

theorem mvpoly_alg_hom_le_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_step_31574 : Transcendental (PadicAlgCl p) s)
    (aux_sym_5102 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (ω g) = 0) (hk : ∀ t, aux_sym_6360 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, aux_sym_6360 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : aux_sym_6360 (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        auxDef_13918 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, aux_sym_6640, hcs, hη⟩ := alg_hom_norm_le_of_valuation_lem_3 hc h_step_31574 ω hr hk hs he
  obtain ⟨h_step_9810, h_step_49259⟩ := le_of_valuation_lem_395 ω _ η aux_sym_5102 hη N
  apply mvpoly_aeval_le_of_valuation_lem_5 ω aux_sym_6640 M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using h_step_9810.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using h_step_49259

theorem eq_of_valuation_alg_hom_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (h_step_31574 : Transcendental (PadicAlgCl p) s)
    (aux_sym_5102 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (h_step_8756 : AuxNs3358 s c η) (aux_sym_7273 aux_sym_5193 : Valuation F Γ)
    (hr1 : ∀ g, aux_sym_9748 (aux_sym_7273 g) = 0) (aux_sym_6640 : ∀ t, aux_sym_6360 (aux_sym_7273 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, aux_sym_6360 (aux_sym_7273 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : aux_sym_6360 (aux_sym_7273 η) < 0)
    (aux_sym_4352 : ∀ g, aux_sym_9748 (aux_sym_5193 g) = 0) (aux_sym_969 : ∀ t, aux_sym_6360 (aux_sym_5193 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (aux_sym_4074 : ∀ t, aux_sym_6360 (aux_sym_5193 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (aux_sym_5187 : aux_sym_6360 (aux_sym_5193 η) < 0) :
    ∀ g, aux_sym_7273 g = aux_sym_5193 g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, aux_sym_7273 (algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (algebraMap (PadicAlgCl p) F t) :=
    fun t => eq_of_valuation_lem_366 aux_sym_7273 aux_sym_5193 hr1 aux_sym_4352 _ (by rw [aux_sym_6640, aux_sym_969])
  have hs : ∀ t, aux_sym_7273 (s - algebraMap (PadicAlgCl p) F t) = aux_sym_5193 (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => eq_of_valuation_lem_366 aux_sym_7273 aux_sym_5193 hr1 aux_sym_4352 _ (by rw [hs1, aux_sym_4074])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := h_step_8756 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => h_step_31574 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => h_step_31574 ⟨Q, hQ, h⟩
  have aux_sym_8036 : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact aux_sym_8036 hAB
  have h_step_24503 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact aux_sym_8036 hAB
  have h_step_31969 : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have h_step_54115 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have h_step_434 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) h_step_54115
  have h_step_49188 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem h_step_434 (pow_mem (add_mem (one_mem _) h_step_54115) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → aux_sym_7273 (MvPolynomial.aeval x M) = aux_sym_5193 (MvPolynomial.aeval x M) := by
    intro M hM h_step_388
    obtain ⟨aux_sym_10678, hN1⟩ := le_of_valuation_lem_42 aux_sym_7273 hr1 η _ he1 h_step_388
    obtain ⟨N2, hN2⟩ := le_of_valuation_lem_42 aux_sym_5193 aux_sym_4352 η _ aux_sym_5187 h_step_388
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      auxDef_13918 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max aux_sym_10678 N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply mvpoly_aeval_mem_of_intermediate_field_lem_2
      intro i
      fin_cases i
      · simpa [hy] using h_step_54115
      · simpa [hy] using h_step_434
      · simpa [hy] using mem_of_intermediate_field_lem_20 _ _ h_step_49188 (max aux_sym_10678 N2)
    have c1 := mvpoly_alg_hom_le_of_valuation_lem hc h_step_31574 aux_sym_5102 aux_sym_7273 hr1 aux_sym_6640 hs1 he1 M hM (max aux_sym_10678 N2)
    have c2 := mvpoly_alg_hom_le_of_valuation_lem hc h_step_31574 aux_sym_5102 aux_sym_5193 aux_sym_4352 aux_sym_969 aux_sym_4074 aux_sym_5187 M hM (max aux_sym_10678 N2)
    have e1 : aux_sym_7273 (MvPolynomial.aeval y M) = aux_sym_7273 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact aux_sym_7273.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : aux_sym_5193 (MvPolynomial.aeval y M) = aux_sym_5193 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact aux_sym_5193.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact eq_of_intermediate_field_valuation_lem s aux_sym_7273 aux_sym_5193 hk hs _ hyS
  rw [h_step_31969, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB h_step_24503, poly_aeval_eq_of_valuation_lem_3 s aux_sym_7273 aux_sym_5193 hk hs P,
    poly_aeval_eq_of_valuation_lem_3 s aux_sym_7273 aux_sym_5193 hk hs Q]

theorem eq_of_valuation_derivation_lem_283 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    ∀ d g, aux_sym_6360 (w d g) = aux_sym_6360 (aux_sym_6643 w g) := by
  intro d g
  have hB := alg_hom_norm_ne_zero_of_derivation_lem_7 h.aux_sym_9805 h.aux_sym_7269
  have h_step_44554 := alg_hom_norm_ne_zero_of_derivation_lem_7 h.fld_2338 h.aux_sym_7269
  have hα0 : α ≠ 0 := by rintro rfl; have := h.aux_sym_7269; rw [norm_zero] at this; linarith
  have h_step_54353 : X ≠ 0 := by intro h0; have := h.aux_sym_9805.prod; rw [h0] at this; simp at this
  have h_step_33655 : Y ≠ 0 := by intro h0; have := h.aux_sym_9805.prod; rw [h0] at this; simp at this
  have h_step_1054 : Z ≠ 0 := by intro h0; have := h.aux_sym_9805.prod; rw [h0] at this; simp at this
  have h_step_33170 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.aux_sym_7269
  have h_step_1284 : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg h_step_1284 he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have h_step_24119 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have aux_sym_5293 : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have h_step_13317 : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [h_step_24119 n]; exact he1)
  have h_step_33904 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← h_step_24119 n]; exact pow_le_of_le_one (norm_nonneg _) (h_step_13317 n).le (Nat.succ_ne_zero n)
  have h_step_33020 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (h_step_24119 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ h_step_1284 he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have h_step_21221 : ∀ n, aux_sym_7570 (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, aux_sym_5293 n, h_step_13317 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (h_step_33904 n)⟩
  have h_step_18053 : ∀ n, aux_sym_7570 (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, aux_sym_5293 n, h_step_13317 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (aux_sym_5293 n)⟩
  have h_step_874 : ∀ n, aux_sym_7570 (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (aux_sym_5293 n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (aux_sym_5293 n))]; exact lt_of_lt_of_le hc3 (h_step_33904 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (aux_sym_5293 n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [h_step_13317 n]
  have aux_sym_1756 := ne_zero_of_valuation_derivation_lem_24 h_step_8748 true (w none) h.aux_sym_2176.1 π _ hL h_step_21221
    (fun n => by simpa using h_step_33020 n)
  have aux_sym_10916 := fun q => ne_zero_of_valuation_derivation_lem_24 (aux_sym_8701 q) true (w (some (some q))) (h.fld_1530 q).1 π _ hL
    h_step_18053 (fun n => by simpa using h_step_33020 n)
  have aux_sym_10767 := ne_zero_of_valuation_derivation_lem_24 h_step_15987 false (w (some none)) h.fld_1322.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL h_step_874 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact h_step_33020 n)
  have h_step_31574 := hB.1.free
  have aux_sym_8036 : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply h_step_31574; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have h_step_25833 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_step_1054 h_step_33170
  have aux_sym_5102 : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [mvpolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, aux_sym_6360 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, aux_sym_6360 (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨alg_hom_norm_eq_of_valuation_lem_7 (fun n => h_step_8748.v 0 (π n)) _ _ hL (fun n t => h_step_8748.norm 0 (π n)
        t) aux_sym_1756,
        alg_hom_norm_eq_of_valuation_lem_6 (fun n => h_step_8748.v 0 (π n)) _ _ hL (fun n g => h_step_8748.real 0 (π n) g)
          (fun n t => h_step_8748.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (norm_log_eq_of_derivation_lem_3 h_step_8748.toAuxStruct28 (π n) (h_step_21221 n)).trans
                         (h_step_33020 n))
          aux_sym_8036 aux_sym_1756, ?_⟩
      obtain ⟨N, hN⟩ := aux_sym_1756 _ h_step_25833
      exact lt_of_valuation_lem_172 (fun n => h_step_8748.v 0 (π n)) _ _ hL (fun n g => h_step_8748.real 0 (π n) g) _
        h_step_25833 N hN (fun n => h.alg_hom_fld_8.small 0 (π n) (h_step_21221 n))
    · have h_step_46061 := h_step_44554.1.root
      simp only [mvpolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h_step_46061
      rw [← h.aux_sym_8268, ← map_pow] at h_step_46061
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_step_33655 h_step_33170
      have hsum := h.aux_sym_9805.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.aux_sym_8268]; exact alg_hom_eq_of_prime_lem_12 X Y Z α h_step_54353 h_step_33655 h_step_33170 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.aux_sym_8268]; exact alg_hom_eq_of_prime_lem_8 X Y Z α h_step_54353 h_step_33170 hsum
      have aux_sym_7472 := fun n : ℕ => norm_log_lt_of_valuation_lem (h_step_15987.v 0 (α⁻¹ ^ 3 / π n)) (h_step_15987.real 0 _)
        (h_step_15987.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (norm_log_eq_of_derivation_lem_3 h_step_15987.toAuxStruct28 _ (h_step_874 n)) (h_step_874 n).2.2.1 (h_step_874 n).2.1 hc0
        (h.alg_hom_fld_22.small 0 _ (h_step_874 n)) hY' h_step_46061 hs hζ
      have hy : ∀ n : ℕ, aux_sym_6360 (h_step_15987.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(aux_sym_7472 n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (aux_sym_5293
            n)),
          h_step_33020]
        ring
      refine ⟨alg_hom_norm_eq_of_valuation_lem_7 (fun n => h_step_15987.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => h_step_15987.norm 0 _ t) aux_sym_10767,
        alg_hom_norm_eq_of_valuation_lem_6 (fun n => h_step_15987.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_step_15987.real 0 _
            g)
          (fun n t => h_step_15987.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy aux_sym_8036 aux_sym_10767, ?_⟩
      obtain ⟨N, hN⟩ := aux_sym_10767 _ h_step_25833
      exact lt_of_valuation_lem_172 (fun n => h_step_15987.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_step_15987.real
          0 _ g) _
        h_step_25833 N hN (fun n => (aux_sym_7472 n).2)
    · have hy : ∀ n : ℕ, aux_sym_6360 ((aux_sym_8701 q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (norm_log_eq_of_derivation_lem_3 (aux_sym_8701 q).toAuxStruct28 (π n) (h_step_18053 n)).trans (h_step_33020 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact aux_sym_8036 _
      have hS := alg_hom_norm_eq_of_valuation_lem_6 (fun n => (aux_sym_8701 q).v 0 (π n)) _ _ hL
        (fun n g => (aux_sym_8701 q).real 0 (π n) g) (fun n t => (aux_sym_8701 q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (aux_sym_10916 q)
      refine ⟨alg_hom_norm_eq_of_valuation_lem_7 (fun n => (aux_sym_8701 q).v 0 (π n)) _ _ hL (fun n t => (aux_sym_8701 q).norm 0 (π
          n) t)
        (aux_sym_10916 q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, norm_eq_of_prime_lem_9 _ _ (norm_eq_of_prime_lem_16 q)]
      · obtain ⟨N, hN⟩ := aux_sym_10916 q _ h_step_25833
        exact lt_of_valuation_lem_172 (fun n => (aux_sym_8701 q).v 0 (π n)) _ _ hL (fun n g => (aux_sym_8701 q).real 0 (π
            n) g) _
          h_step_25833 N hN (fun n => (h.alg_hom_fld_36 q).small 0 (π n) (h_step_18053 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, aux_sym_9748 ((w d).map proj aux_mono_lem_13 g) = 0) ∧
      (∀ t, aux_sym_6360 ((w d).map proj aux_mono_lem_13 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, aux_sym_6360 ((w d).map proj aux_mono_lem_13 (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      aux_sym_6360 ((w d).map proj aux_mono_lem_13 (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact aux_eq_zero_lem_662 _,
      fun t => by rw [Valuation.map_apply, aux_eq_lem_1616]; exact hC t,
      fun t => by rw [Valuation.map_apply, aux_eq_lem_1616]; exact hS t, ?_⟩
    rw [Valuation.map_apply, aux_eq_lem_1616,
      norm_log_eq_of_valuation_lem_3 (w d) _ _ _ hc0 hC hS aux_sym_8036 hE h_step_25833 aux_sym_5102]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := nice d
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := nice (some (some (aux_sym_62 p)))
  have e := congrArg aux_sym_6360 (eq_of_valuation_alg_hom_lem_4 hc h_step_31574 aux_sym_5102 h.alg_hom_fld_10 _ _ a1 a2 a3 aux_sym_6438 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 g)
  rw [Valuation.map_apply, Valuation.map_apply, aux_eq_lem_1616, aux_eq_lem_1616] at e
  rw [show aux_sym_6643 w g = proj (w (some (some (aux_sym_62 p))) g) from rfl, aux_eq_lem_1616]
  exact e

def auxDef_7135 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_13644 (r : ℝ) : aux_sym_6360 (auxDef_7135 r) = r := by
  simp [aux_sym_6360, auxDef_7135]

theorem aux_ne_zero_lem_1150 (r : ℝ) : auxDef_7135 r ≠ 0 := WithZero.coe_ne_zero

theorem aux_eq_lem_3863 {a : Γ} (ha : a ≠ 0) (h : aux_sym_9748 a = 0) :
    a = auxDef_7135 (aux_sym_6360 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [aux_sym_9748, aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold auxDef_7135
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem aux_iff_lem_1802 {r s : ℝ} : auxDef_7135 r ≤ auxDef_7135 s ↔ r ≤ s := by
  unfold auxDef_7135
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem aux_iff_lem_1936 {r s : ℝ} : auxDef_7135 r < auxDef_7135 s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, aux_iff_lem_1802]

theorem aux_eq_lem_1448 : auxDef_7135 0 = 1 := rfl

theorem aux_eq_lem_3677 {a : Γ} (ha : a ≠ 0) : proj a = auxDef_7135 (aux_sym_6360 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, auxDef_12716, aux_sym_6360, auxDef_7135]

theorem aux_eq_lem_16594 (a : Γ) : aux_sym_6360 (proj a) = aux_sym_6360 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [aux_eq_lem_3677 ha, aux_eq_lem_13644]

theorem aux_eq_zero_lem_361 (a : Γ) : aux_sym_9748 (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [aux_sym_9748]
  · rw [aux_eq_lem_3677 ha]; simp [aux_sym_9748, auxDef_7135]

theorem norm_ne_zero_of_prime_lem_7 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero aux_sym_1930)]; exact_mod_cast aux_sym_1930)
  have h_step_54782 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, h_step_54782]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow aux_sym_1930] at h_step_54782
    exact hpn h_step_54782.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem of_prime_norm_lem_3 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    aux_sym_7570 (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem alg_hom_norm_eq_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (aux_sym_1338 : ∀ g, aux_sym_9748 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, aux_sym_6360 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = auxDef_7135 (Real.log ‖t‖) := by
  rw [← hlg t]
  exact aux_eq_lem_3863 ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (aux_sym_1338 _)

theorem alg_hom_le_of_valuation_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (aux_sym_1338 : ∀ g, aux_sym_9748 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, aux_sym_6360 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg hs, alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg ht, aux_iff_lem_1802]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem le_of_valuation_derivation_lem_137 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AuxStruct121 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, aux_sym_7570 (0 : PadicAlgCl p) 0 ρ → aux_sym_6360 (H.v 0 ρ g) ≤ B) : aux_sym_6360 (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (aux_sym_9748 (W g) : ℝ)
  set ε : ℝ := (aux_sym_6360 (W g) - B) / (|k| + 1) with h_step_37050
  have aux_sym_6640 : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) aux_sym_6640
  obtain ⟨ρ, h_step_22640, h_step_36804, hρr⟩ := norm_ne_zero_of_prime_lem_7 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : aux_sym_7570 (0 : PadicAlgCl p) 0 ρ := of_prime_norm_lem_3 h_step_22640 h_step_36804
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_step_22640) h_step_36804
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_step_22640)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < aux_sym_6360 (W g) - B := by
    rw [h_step_37050, mul_div_assoc', div_lt_iff₀ aux_sym_6640]
    nlinarith [abs_nonneg k]
  linarith

theorem le_of_valuation_derivation_lem_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AuxStruct121 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, aux_sym_7570 (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ aux_sym_6360 (H.v 0 ρ g)) :
    B ≤ aux_sym_6360 (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (aux_sym_9748 (W g) : ℝ)
  set ε : ℝ := (B - aux_sym_6360 (W g)) / (|k - N| + 1) with h_step_37050
  have aux_sym_6640 : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) aux_sym_6640
  obtain ⟨ρ, h_step_22640, h_step_36804, hρr⟩ := norm_ne_zero_of_prime_lem_7 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : aux_sym_7570 (0 : PadicAlgCl p) 0 ρ := of_prime_norm_lem_3 h_step_22640 h_step_36804
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_step_22640) h_step_36804
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_step_22640)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - aux_sym_6360 (W g) := by
    rw [h_step_37050, mul_div_assoc', div_lt_iff₀ aux_sym_6640]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem alg_hom_norm_eq_of_valuation_lem_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AuxStruct121 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, aux_sym_9748 (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    aux_sym_6360 (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [aux_sym_6360]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, h_step_22640, h_step_36804, hρr⟩ := norm_ne_zero_of_prime_lem_7 p r hr1
  have he := hr ρ (of_prime_norm_lem_3 h_step_22640 h_step_36804) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem poly_norm_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AuxStruct121 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    aux_sym_6360 (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have aux_sym_8036 : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have aux_sym_6080 : ∀ ρ, aux_sym_7570 (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.aux_sym_3533 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_step_39170 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq h_step_39170] at h1
    exact h1
  apply le_antisymm
  · apply le_of_valuation_derivation_lem_137 hG aux_sym_8036
    intro ρ hρ
    have aux_sym_1338 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_step_39864 : H.v 0 ρ z ≤ 1 := by
      rw [aux_sym_6080 ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact alg_hom_le_of_valuation_prime_lem_6 aux_sym_1338 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' h_step_39864 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact alg_hom_le_of_valuation_prime_lem_6 aux_sym_1338 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 aux_sym_8036) (aux_sym_1338 _),
      alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg hc1, aux_iff_lem_1802] at hle
    exact hle
  · apply le_of_valuation_derivation_lem_34 hG aux_sym_8036 n1
    intro ρ hρ
    have aux_sym_1338 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_step_22640 : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 h_step_22640
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.aux_sym_3533 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have h_step_36023 : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, h_step_36023]
      exact mul_ne_zero hc1 (pow_ne_zero _ h_step_22640)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [h_step_36023] at hle
    rw [aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 aux_sym_8036) (aux_sym_1338 (Polynomial.aeval z P)),
      alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg (mul_ne_zero hc1 (pow_ne_zero _ h_step_22640)),
      aux_iff_lem_1802] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 h_step_22640)), Real.log_pow] at hle
    exact hle

theorem norm_log_le_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AuxStruct121 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, aux_sym_7570 (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    aux_sym_6360 (W η) ≤ Real.log ‖c‖ := by
  apply le_of_valuation_derivation_lem_137 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [alg_hom_norm_eq_of_valuation_lem_5 (H.real 0 ρ) (H.norm 0 ρ) hc,
    aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    aux_iff_lem_1802] at h1
  exact h1

theorem of_valuation_lem_10 {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : aux_sym_49 p u δ) (h : ∀ g, proj (u g) = w' g) : aux_sym_49 p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← aux_mono_lem_13.map_max, ← map_mul]
    exact aux_mono_lem_13 (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact aux_mono_lem_13 (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact aux_mono_lem_13 hu.prime

theorem le_of_valuation_poly_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (aux_sym_1338 : ∀ g, aux_sym_9748 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, aux_sym_6360 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (h_step_5611 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = auxDef_7135 (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ aux_decl_367 z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact alg_hom_le_of_valuation_prime_lem_6 aux_sym_1338 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have aux_sym_7719 : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have h_step_37778 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have h_step_1735 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h_step_44196 : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h_step_44196, MvPolynomial.aeval_zero]
    rfl
  have h_step_55783 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, h_step_1735]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have h_step_27725 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← h_step_37778]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, h_step_55783⟩
    rw [h_step_5611 B' n1 hn1 hmax, ← aux_eq_lem_1448, aux_iff_lem_1802]
    apply Real.log_nonneg
    have := hmax 0 h_step_55783
    rw [h_step_1735, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, aux_sym_7719]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have h_step_43250 : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have aux_sym_7472 : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' h_step_43250 le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact aux_sym_7472)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le h_step_27725)]
    exact h_step_27725
  have h_step_3820 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro h_step_51736
    rw [h_step_51736, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ h_step_3820]
    _ ≤ 1 := hA1


theorem le_of_valuation_derivation_lem_117 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) (hU : valuationAlgHomNormDef) :
    ∀ d, ∃ φ : F, ∀ g, aux_sym_6643 w (derivationAlgHomPrimeDef h_step_8748 h_step_15987 aux_sym_8701 d g - (aux_sym_8701 (aux_sym_62 p)).δ 0 g - φ * D g) ≤
      aux_sym_6643 w (p : F) * aux_sym_6643 w g := by
  intro d
  have hBt := alg_hom_norm_ne_zero_of_derivation_lem_7 h.aux_sym_9805 h.aux_sym_7269
  have h_step_31211 := hBt.2.1 (rep (aux_sym_62 p)) (norm_eq_of_prime_lem_16 _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have h_step_21301 := alg_hom_eq_zero_of_valuation_derivation_lem h
  have hE := eq_of_valuation_derivation_lem_283 h
  have hG := (h.fld_1530 (aux_sym_62 p)).1
  have h_step_30850 : ∀ g, aux_sym_6643 w g = proj (w (some (some (aux_sym_62 p))) g) := fun g => rfl
  have aux_sym_1338 : ∀ g, aux_sym_9748 (aux_sym_6643 w g) = 0 := h_step_21301.2.1
  have h_step_6477 := alg_hom_norm_eq_of_valuation_lem_9 hG (h_step_21301.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, aux_sym_6360 (aux_sym_6643 w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [h_step_30850, aux_eq_lem_16594, h_step_6477]
  have hz := h_step_31211.free
  have h_step_41195 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      aux_sym_6643 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) P) =
        auxDef_7135 (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have aux_sym_8036 : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 aux_sym_8036) (aux_sym_1338 _), h_step_30850, aux_eq_lem_16594,
      poly_norm_eq_of_valuation_lem hG hz P n1 hn1 hmax]
  have h_step_38659 : ∀ P : Polynomial (PadicAlgCl p),
      aux_sym_6643 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) P) =
        P.support.sup fun n => aux_sym_6643 w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [h_step_41195 P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg hc1]
      exact Finset.le_sup (f := fun n => aux_sym_6643 w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← alg_hom_norm_eq_of_valuation_lem_5 aux_sym_1338 hlg hc1]
      exact alg_hom_le_of_valuation_prime_lem_6 aux_sym_1338 hlg (hmax n hn)
  have aux_sym_10234 : aux_sym_6643 w (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) ≤ 1 := by
    have h1 := h_step_41195 Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      aux_eq_lem_1448] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.aux_sym_7269
    rw [norm_zero] at this
    linarith
  have h_step_31159 := h.aux_sym_9805.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at h_step_31159
  have aux_sym_5944 : Z ≠ 0 := by
    rintro rfl
    simp at h_step_31159
  have h_step_33170 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have h_step_25833 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero aux_sym_5944 h_step_33170
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_step_2030 : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.aux_sym_9805.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at h_step_31159
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right h_step_31159
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff h_step_33170, sub_mul, div_mul_cancel₀ _ h_step_33170, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have aux_sym_6589 : ∀ ρ, aux_sym_7570 (0 : PadicAlgCl p) 0 ρ →
      (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have h_step_15650 := (aux_sym_8701 (aux_sym_62 p)).real 0 ρ
    have h_step_18928 := (aux_sym_8701 (aux_sym_62 p)).norm 0 ρ
    have h_step_22640 : ρ ≠ 0 := hρ.2.1
    have h1 := (aux_sym_8701 (aux_sym_62 p)).aux_sym_3533 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_step_39170 : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_step_22640)
    rw [map_div₀, div_eq_one_iff_eq h_step_39170] at h1
    have h_step_8231 : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) < 1 := by
      rw [h1, alg_hom_norm_eq_of_valuation_lem_5 h_step_15650 h_step_18928 h_step_22640, ← aux_eq_lem_1448, aux_iff_lem_1936]
      exact Real.log_neg (norm_pos_iff.2 h_step_22640) hρ.2.2.1
    have ha0 : rep (aux_sym_62 p) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_eq_of_prime_lem_16]; exact one_ne_zero)
    have aux_sym_4153 : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) = 1 := by
      rw [alg_hom_norm_eq_of_valuation_lem_5 h_step_15650 h_step_18928 ha0, norm_eq_of_prime_lem_16, Real.log_one, aux_eq_lem_1448]
    have hs : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((aux_sym_8701 (aux_sym_62 p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p)))
        (y := algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) (by rw [aux_sym_4153]; exact h_step_8231)
      rw [sub_add_cancel, aux_sym_4153] at h3
      exact h3
    have h_step_1516 : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.alg_hom_fld_36 (aux_sym_62 p)).small 0 ρ hρ
    have h_step_4851 : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ h_step_1516
    have h1s : (aux_sym_8701 (aux_sym_62 p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((aux_sym_8701 (aux_sym_62 p)).v 0 ρ)) h_step_2030
    rw [map_mul, map_mul, map_pow, hs, h_step_4851, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have h_step_6121 : aux_sym_6643 w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have aux_sym_4595 := norm_log_le_of_valuation_lem hG h_step_25833 hc0 aux_sym_6589
    rw [aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 h_step_25833) (aux_sym_1338 _), h_step_30850, aux_eq_lem_16594,
      ← aux_eq_lem_1448, aux_iff_lem_1936]
    refine aux_sym_4595.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.aux_sym_7269) (by norm_num)
  have h_step_23906 : ∀ d' g, proj (w d' g) = aux_sym_6643 w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [aux_eq_lem_3677 ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← aux_eq_lem_3863 ((Valuation.ne_zero_iff _).2 hg) (aux_sym_1338 g)]
  have h_step_19055 : aux_sym_49 p (aux_sym_6643 w) (derivationAlgHomPrimeDef h_step_8748 h_step_15987 aux_sym_8701 d) := by
    rcases d with _ | _ | q
    · exact of_valuation_lem_10 h.aux_sym_2176.2.1 (h_step_23906 none)
    · exact of_valuation_lem_10 h.fld_1322.2.1 (h_step_23906 (some none))
    · exact of_valuation_lem_10 (h.fld_1530 q).2.1 (h_step_23906 (some (some q)))
  have h_step_43093 : ∀ t : PadicAlgCl p, (aux_sym_8701 (aux_sym_62 p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      derivationAlgHomPrimeDef h_step_8748 h_step_15987 aux_sym_8701 d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((aux_sym_8701 (aux_sym_62 p)).aux_sym_2745 0 t).trans (h_step_8748.aux_sym_2745 0 t).symm
    · exact ((aux_sym_8701 (aux_sym_62 p)).aux_sym_2745 0 t).trans (h_step_15987.aux_sym_2745 0 t).symm
    · exact ((aux_sym_8701 (aux_sym_62 p)).aux_sym_2745 0 t).trans ((aux_sym_8701 q).aux_sym_2745 0 t).symm
  exact hU p F D _ _ _ (aux_sym_6643 w) ((aux_sym_8701 (aux_sym_62 p)).δ 0) (derivationAlgHomPrimeDef h_step_8748 h_step_15987 aux_sym_8701 d) h_step_31211 (h.alg_hom_fld_34 (aux_sym_62 p)) hDz
    aux_sym_1338 hlg h_step_38659 (le_of_valuation_poly_lem_6 aux_sym_1338 hlg h_step_41195 aux_sym_10234 h_step_6121) h_step_21301.2.2.2.1 h_step_19055 h_step_43093

theorem aux_iff_lem_1588 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (aux_sym_10762 : aux_sym_9748 a = 0)
    (aux_sym_6407 : aux_sym_9748 b = 0) : a ≤ b ↔ aux_sym_6360 a ≤ aux_sym_6360 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [aux_sym_9748, aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at aux_sym_10762 aux_sym_6407 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [aux_sym_10762, aux_sym_6407]⟩

theorem aux_iff_lem_367 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (aux_sym_10762 : aux_sym_9748 a = 0)
    (aux_sym_6407 : aux_sym_9748 b = 0) : a < b ↔ aux_sym_6360 a < aux_sym_6360 b := by
  rw [← not_le, ← not_le, aux_iff_lem_1588 b a hb ha aux_sym_6407 aux_sym_10762]

theorem aux_eq_zero_lem_1039 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  constructor <;> simp [aux_sym_6360, aux_sym_9748, ← WithZero.coe_one, WithZero.unzero_coe]

theorem aux_ne_zero_lem_124 (γ : Γ) (h : γ ≠ 0) :
    aux_sym_6360 (proj γ) = aux_sym_6360 γ ∧ aux_sym_9748 (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, auxDef_12716, aux_sym_6360, aux_sym_9748, WithZero.unzero_coe]

theorem norm_lt_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_step_17229 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have aux_sym_2961 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_step_17229 (max_lt hA one_pos)
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero aux_sym_1930)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem lt_of_valuation_derivation_lem_75 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AuxStruct121 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, aux_sym_7570 0 0 σ ∧ |aux_sym_6360 (H.v 0 σ f) - aux_sym_6360 (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (aux_sym_9748 (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, h_step_35766, h_step_20271⟩ := norm_lt_of_prime_lem_11 (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have h_step_19439 : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) h_step_35766)
  have h_step_41279 : σ ≠ 0 := norm_pos_iff.mp h_step_19439
  have hadm : aux_sym_7570 (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, h_step_41279, h_step_20271, by simpa using h_step_19439⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) h_step_35766)
  simp only [↓reduceIte] at h1
  rw [h1]
  have h_step_46413 : Real.log ‖σ‖ < 0 := Real.log_neg h_step_19439 h_step_20271
  have h_step_28299 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt h_step_19439]
    exact lt_of_le_of_lt (le_max_right _ _) h_step_35766
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg h_step_46413]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : aux_sym_6360 (w f) + m * Real.log ‖σ‖ - aux_sym_6360 (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem le_of_valuation_derivation_lem_230 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AuxStruct121 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, aux_sym_7570 0 0 σ → aux_sym_6360 (H.v 0 σ f) ≤ L) : aux_sym_6360 (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := lt_of_valuation_derivation_lem_75 H w hw f hf (aux_sym_6360 (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem le_of_valuation_derivation_lem_39 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AuxStruct121 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, aux_sym_7570 0 0 σ → L ≤ aux_sym_6360 (H.v 0 σ f)) : L ≤ aux_sym_6360 (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := lt_of_valuation_derivation_lem_75 H w hw f hf (L - aux_sym_6360 (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem aux_iff_lem_1521 (γ : Γ) (h0 : γ ≠ 0) (ho : aux_sym_9748 γ = 0) :
    (γ ≤ 1 ↔ aux_sym_6360 γ ≤ 0) ∧ (γ < 1 ↔ aux_sym_6360 γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ aux_sym_6360 γ) := by
  obtain ⟨l1, aux_sym_9003⟩ := aux_eq_zero_lem_1039
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_iff_lem_1588 γ 1 h0 one_ne_zero ho aux_sym_9003, l1]
  · rw [aux_iff_lem_367 γ 1 h0 one_ne_zero ho aux_sym_9003, l1]
  · rw [aux_iff_lem_1588 1 γ one_ne_zero h0 aux_sym_9003 ho, l1]

theorem lt_of_derivation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AuxStruct121 l D z 0) (σ : PadicAlgCl p)
    (hσ : aux_sym_7570 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.aux_sym_3533 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have h_step_41279 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have aux_sym_10642 : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_41279
  rw [map_div₀, div_eq_one_iff_eq aux_sym_10642] at hg
  rw [hg, (aux_iff_lem_1521 _ aux_sym_10642 (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem prod_le_of_valuation_lem_8 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem prod_le_of_valuation_lem_6 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact prod_le_of_valuation_lem_8 V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem prod_le_of_valuation_lem_7 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine prod_le_of_valuation_lem_8 V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem mvpoly_aeval_le_of_valuation_lem_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem alg_hom_of_derivation_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : AuxNs2322 D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem poly_aeval_ne_zero_of_valuation_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      aux_sym_6643 w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have aux_sym_4153 : ‖rep (aux_sym_62 p)‖ = 1 := norm_eq_of_prime_lem_16 _
  have h_step_31574 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (aux_sym_62 p))) :=
    ((alg_hom_norm_ne_zero_of_derivation_lem_7 h.aux_sym_9805 h.aux_sym_7269).2.1 _ aux_sym_4153).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.aux_sym_7269
    simp at this
    linarith
  have he := alg_hom_of_derivation_prime_lem_6 h.aux_sym_9805 hα0
  have h_step_20045 := fun σ (hσ : aux_sym_7570 0 0 σ) => (h.alg_hom_fld_36 (aux_sym_62 p)).small 0 σ hσ
  have hG : (aux_sym_8701 (aux_sym_62 p)).Germ true (w (some (some (aux_sym_62 p)))) := (h.fld_1530 (aux_sym_62 p)).1
  have h_step_8756 := h.alg_hom_fld_34 (aux_sym_62 p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.aux_sym_9805.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (aux_sym_62 p) with ha
  set aux_sym_7014 := X / Y - algebraMap (PadicAlgCl p) F a with aux_sym_10234
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := aux_sym_8701 (aux_sym_62 p) with hH
  set aux_sym_3055 := w (some (some (aux_sym_62 p))) with hw1
  have hW : ∀ f, aux_sym_6643 w f = proj (aux_sym_3055 f) := fun f => rfl
  have h_step_1244 : ∀ f, f ≠ 0 → (aux_sym_6643 w f ≤ 1 ↔ aux_sym_6360 (aux_sym_3055 f) ≤ 0) ∧ (aux_sym_6643 w f < 1 ↔ aux_sym_6360 (aux_sym_3055 f) < 0) ∧
      (1 ≤ aux_sym_6643 w f ↔ 0 ≤ aux_sym_6360 (aux_sym_3055 f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := aux_ne_zero_lem_124 _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact aux_iff_lem_1521 _ h3 h2
  have h_step_40921 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ aux_sym_6360 (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ aux_sym_6360 (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ aux_sym_6360 (H.v 0 σ f)) :=
    fun σ f hf => aux_iff_lem_1521 _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, aux_sym_7570 0 0 σ → H.v 0 σ f ≤ 1) → aux_sym_6643 w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(h_step_1244 f h0).1]
    exact le_of_valuation_derivation_lem_230 H aux_sym_3055 hG f h0 0 (fun σ hσ => ((h_step_40921 σ f h0).1).mp (hf σ hσ))
  have aux_sym_1561 : ∀ f, f ≠ 0 → (∀ σ, aux_sym_7570 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ aux_sym_6643 w f := by
    intro f h0 hf
    rw [(h_step_1244 f h0).2.2]
    exact le_of_valuation_derivation_lem_39 H aux_sym_3055 hG f h0 0 (fun σ hσ => ((h_step_40921 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → aux_sym_6643 w f < 1 → ∃ σ, aux_sym_7570 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(h_step_1244 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := lt_of_valuation_derivation_lem_75 H aux_sym_3055 hG f h0 (-(aux_sym_6360 (aux_sym_3055 f))) (by linarith)
    refine ⟨σ, hσ, (h_step_40921 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, aux_sym_7570 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(h_step_40921 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have h_step_34160 : ∀ σ, aux_sym_7570 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(h_step_40921 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have h_step_16388 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → aux_sym_6643 w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have h_step_36234 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → aux_sym_6643 w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(h_step_1244 _ ne).2.1]
    have h1 := le_of_valuation_derivation_lem_230 H aux_sym_3055 hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have h_step_27208 : ∀ σ, aux_sym_7570 0 0 σ → H.v 0 σ aux_sym_7014 < 1 := lt_of_derivation_prime_lem_3 H
  have h_step_52757 : aux_sym_6643 w aux_sym_7014 ≤ 1 := hle _ (fun σ hσ => (h_step_27208 σ hσ).le)
  have h_step_44311 : aux_sym_6643 w η ≤ 1 := hle _ (fun σ hσ => (h_step_20045 σ hσ).le)
  have hvs : ∀ σ, aux_sym_7570 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = aux_sym_7014 + algebraMap (PadicAlgCl p) F a := by rw [aux_sym_10234]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [h_step_34160 σ hσ a aux_sym_4153]; exact h_step_27208 σ hσ),
      h_step_34160 σ hσ a aux_sym_4153]
  have hWs : aux_sym_6643 w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (aux_sym_1561 _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨h_step_6593, h_step_35766, h_step_20271⟩ := norm_lt_of_prime_lem_11 (p := p) 0 one_pos
  have h_step_41279 : aux_sym_7570 (0 : PadicAlgCl p) 0 h_step_6593 :=
    ⟨Or.inr rfl, norm_pos_iff.mp h_step_35766, h_step_20271, by simpa using h_step_35766⟩
  have h_step_28164 : aux_sym_6643 w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have h_step_21851 : aux_sym_6643 w η = 1 := le_antisymm h_step_44311 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.aux_sym_7269) (by norm_num)
    have h1 : aux_sym_6643 w (1 - η) < 1 := by
      have h2 : aux_sym_6643 w (1 - η) ^ 2 = aux_sym_6643 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          aux_sym_6643 w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (aux_sym_6643 w) he
        simpa only [map_mul, map_pow, h_step_21851, hWs, one_mul, mul_one] using h5
      have hr : aux_sym_6643 w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ aux_sym_6643 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact h_step_36234 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have aux_sym_8036 : 1 - η ≠ 0 := by
      intro h0
      have h4 := h_step_20045 h_step_6593 h_step_41279
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ aux_sym_8036 h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (h_step_20045 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![aux_sym_7014, algebraMap (PadicAlgCl p) F 0 / aux_sym_7014, η] : Fin 3 → F) = ![aux_sym_7014, 0, η] := by
    simp
  have h_step_39178 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V aux_sym_7014 ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![aux_sym_7014, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V aux_sym_7014) (V η) := by
    intro V hc hz aux_sym_600 M hM
    have h1 := mvpoly_aeval_le_of_valuation_lem_22 V hc ![aux_sym_7014, 0, η] (fun _ => 0) M hM (max (V aux_sym_7014) (V η))
      (prod_le_of_valuation_lem_6 V _ _ (max_le hz aux_sym_600) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have h_step_25537 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, η] M) = 1 := by
    intro M hM h0
    have aux_sym_6589 : ∀ σ, aux_sym_7570 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![aux_sym_7014, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := h_step_39178 (H.v 0 σ) (hvc σ hσ) (h_step_27208 σ hσ).le (h_step_20045 σ hσ).le M hM
      rw [← h_step_34160 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [h_step_34160 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (h_step_27208 σ hσ) (h_step_20045 σ hσ))
    have aux_sym_8036 : MvPolynomial.aeval ![aux_sym_7014, 0, η] M ≠ 0 := by
      intro h_step_51736
      have h2 := aux_sym_6589 h_step_6593 h_step_41279
      rw [h_step_51736, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (aux_sym_6589 σ hσ).le)) (aux_sym_1561 _ aux_sym_8036 (fun σ hσ => (aux_sym_6589 σ hσ).ge))
  have h_step_29637 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := h_step_39178 (aux_sym_6643 w) h_step_16388 h_step_52757 h_step_44311 M hM
    calc aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, η] M)
        = aux_sym_6643 w ((MvPolynomial.aeval ![aux_sym_7014, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le h_step_52757 h_step_44311)) (h_step_16388 _ (hM 0))
  have h_step_2189 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, η] M - MvPolynomial.aeval ![aux_sym_7014, 0, 0] M) ≤ aux_sym_6643 w η :=
    fun M hM => mvpoly_aeval_le_of_valuation_lem_22 (aux_sym_6643 w) h_step_16388 _ _ M hM _ (prod_le_of_valuation_lem_7 (aux_sym_6643 w) aux_sym_7014 η h_step_52757 h_step_44311)
  have aux_sym_8159 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![aux_sym_7014, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have aux_sym_6589 : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![aux_sym_7014, 0, 0] := by
      funext i
      fin_cases i <;> simp [aux_sym_10234]
    rw [h1, aux_sym_6589]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval aux_sym_7014 R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [aux_sym_10234]
  obtain ⟨P, Q, -, hP0, h_step_17208, hu, hu'⟩ := h_step_8756
  unfold aux_decl_367 at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', h_step_35633, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval aux_sym_7014 P ≠ 0 := fun h0 => h_step_31574 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval aux_sym_7014 Q ≠ 0 := fun h0 => h_step_31574 ⟨Q, h_step_17208, h0⟩
  have h_step_9734 := h_step_25537 B hB hB0
  have h_step_50278 := h_step_25537 B' hB' h_step_35633
  have h_step_42521 : MvPolynomial.aeval ![aux_sym_7014, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_9734
    exact zero_ne_one h_step_9734
  have h_step_29740 : aux_sym_6643 w (g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P) = 1 := by
    have h1 : aux_sym_6643 w (g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P) ≤ 1 := by
      rw [hu, map_div₀, h_step_9734, div_one]
      exact h_step_29637 A hA
    have h2 : aux_sym_6643 w (Polynomial.aeval aux_sym_7014 P / (g * Polynomial.aeval aux_sym_7014 Q)) ≤ 1 := by
      rw [hu', map_div₀, h_step_50278, div_one]
      exact h_step_29637 A' hA'
    have h3 : g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P *
        (Polynomial.aeval aux_sym_7014 P / (g * Polynomial.aeval aux_sym_7014 Q)) = 1 := by
      field_simp
    have h4 := congrArg (aux_sym_6643 w) h3
    rw [map_mul, map_one] at h4
    by_contra aux_sym_8036
    have h5 : aux_sym_6643 w (g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P) < 1 := lt_of_le_of_ne h1 aux_sym_8036
    have aux_sym_10106 : aux_sym_6643 w (g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P) *
        aux_sym_6643 w (Polynomial.aeval aux_sym_7014 P / (g * Polynomial.aeval aux_sym_7014 Q)) < 1 :=
      calc _ ≤ aux_sym_6643 w (g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at aux_sym_10106
    exact lt_irrefl _ aux_sym_10106
  have h_step_40153 : aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![aux_sym_7014, 0, η] A =
        g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P * MvPolynomial.aeval ![aux_sym_7014, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, h_step_29740, h_step_9734, one_mul]
  have h_step_32148 := lt_of_le_of_lt (h_step_2189 A hA) h_step_28164
  have h_step_27821 := lt_of_le_of_lt (h_step_2189 B hB) h_step_28164
  have h_step_28664 : aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, 0] A) = 1 := by
    rw [← h_step_40153]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_40153]
    exact h_step_32148
  have h_step_29949 : aux_sym_6643 w (MvPolynomial.aeval ![aux_sym_7014, 0, 0] B) = 1 := by
    rw [← h_step_9734]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_9734]
    exact h_step_27821
  have h_step_17742 : MvPolynomial.aeval ![aux_sym_7014, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_28664
    exact zero_ne_one h_step_28664
  have h_step_13211 : MvPolynomial.aeval ![aux_sym_7014, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_29949
    exact zero_ne_one h_step_29949
  obtain ⟨aux_sym_9478, h_step_7257⟩ : ∃ x, x = MvPolynomial.aeval ![aux_sym_7014, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, h_step_21099⟩ : ∃ x, x = MvPolynomial.aeval ![aux_sym_7014, 0, η] B := ⟨_, rfl⟩
  obtain ⟨aux_sym_2105, h_step_37854⟩ : ∃ x, x = MvPolynomial.aeval ![aux_sym_7014, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨aux_sym_9577, h_step_35633⟩ : ∃ x, x = MvPolynomial.aeval ![aux_sym_7014, 0, 0] B := ⟨_, rfl⟩
  rw [← h_step_7257, ← h_step_21099] at hu
  rw [← h_step_21099] at h_step_9734 h_step_42521
  rw [← h_step_37854] at h_step_28664 h_step_17742
  rw [← h_step_35633] at h_step_29949 h_step_13211
  rw [← h_step_7257, ← h_step_37854] at h_step_32148
  rw [← h_step_21099, ← h_step_35633] at h_step_27821
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aux_sym_8159, ← h_step_37854, map_zero] at h1
    exact mul_ne_zero hPz h_step_17742 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, aux_sym_8159, ← h_step_35633, map_zero] at h1
    exact mul_ne_zero hQz h_step_13211 h1
  · rw [map_mul, map_mul, hcomp, hcomp, aux_sym_8159, aux_sym_8159, ← h_step_37854, ← h_step_35633]
    have key : g * (Polynomial.aeval aux_sym_7014 Q * aux_sym_9577) / (Polynomial.aeval aux_sym_7014 P * aux_sym_2105) - 1 =
        ((aux_sym_9478 - aux_sym_2105) * aux_sym_9577 - aux_sym_2105 * (EB - aux_sym_9577)) / (EB * aux_sym_2105) := by
      have h1 : g * (Polynomial.aeval aux_sym_7014 Q * aux_sym_9577) / (Polynomial.aeval aux_sym_7014 P * aux_sym_2105) =
          g * Polynomial.aeval aux_sym_7014 Q / Polynomial.aeval aux_sym_7014 P * aux_sym_9577 / aux_sym_2105 := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, h_step_9734, h_step_28664, mul_one, div_one]
    calc aux_sym_6643 w ((aux_sym_9478 - aux_sym_2105) * aux_sym_9577 - aux_sym_2105 * (EB - aux_sym_9577))
        ≤ max (aux_sym_6643 w ((aux_sym_9478 - aux_sym_2105) * aux_sym_9577)) (aux_sym_6643 w (aux_sym_2105 * (EB - aux_sym_9577))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, h_step_29949, h_step_28664, mul_one, one_mul]
        exact max_lt h_step_32148 h_step_27821

theorem aux_eq_lem_7341 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem aux_eq_lem_9512 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    aux_sym_6360 (γ * δ) = aux_sym_6360 γ + aux_sym_6360 δ ∧ aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem aux_iff_lem_1901 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ aux_sym_6360 γ < aux_sym_6360 δ ∨ (aux_sym_6360 γ = aux_sym_6360 δ ∧ aux_sym_9748 δ < aux_sym_9748 γ) := by
  rw [aux_eq_lem_7341 γ hγ, aux_eq_lem_7341 δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← aux_eq_lem_7341 γ hγ, ← aux_eq_lem_7341 δ hδ]

theorem aux_eq_zero_lem_215 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  simp only [aux_sym_6360, aux_sym_9748, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem aux_sym_8469 (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ aux_sym_6360 γ < 0 ∨ (aux_sym_6360 γ = 0 ∧ 0 < aux_sym_9748 γ) := by
  rw [aux_iff_lem_1901 γ 1 hγ one_ne_zero, aux_eq_zero_lem_215.1, aux_eq_zero_lem_215.2]

theorem aux_sym_1653 (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < aux_sym_6360 γ ∨ (aux_sym_6360 γ = 0 ∧ aux_sym_9748 γ < 0) := by
  rw [aux_iff_lem_1901 1 γ one_ne_zero hγ, aux_eq_zero_lem_215.1, aux_eq_zero_lem_215.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem norm_lt_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem eq_of_valuation_derivation_lem_302 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct121 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, aux_sym_7570 c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      aux_sym_6360 (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    aux_sym_6360 (w g) = A ∧ aux_sym_9748 (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, aux_sym_7570 c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t aux_sym_799 aux_sym_4050
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) aux_sym_799
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, aux_sym_9449, aux_sym_4050, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr aux_sym_9449)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 aux_sym_9449, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr aux_sym_9449)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left aux_sym_4050 (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, h_step_11541, h12⟩ := norm_lt_of_prime_lem_10 (p := p) _ hM
  obtain ⟨t2, h21, h_step_11716⟩ := norm_lt_of_prime_lem_10 (p := p) _ (max_lt hM h12)
  have h_step_33519 : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have h_step_38535 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨h_step_16186, hA1, hn1⟩ := key t1 h_step_11541 h12
  obtain ⟨aux_sym_5470, hA2, hn2⟩ := key t2 h_step_33519 h_step_11716
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_11541
  have aux_sym_3668 : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_33519
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_11541
  have aux_sym_4352 : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_33519
  have e1 := hA h_step_16186 hA1 (hn1 ▸ hm1)
  have e2 := hA aux_sym_5470 hA2 (hn2 ▸ aux_sym_3668)
  have f1 := hρ h_step_16186 hA1 (hn1 ▸ hr1)
  have f2 := hρ aux_sym_5470 hA2 (hn2 ▸ aux_sym_4352)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) h_step_11541
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos h_step_38535
  have h_step_48952 : ((B : ℝ) - aux_sym_9748 (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp h_step_48952 with h | h
  · have hB : (aux_sym_9748 (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem alg_hom_eq_of_derivation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) (ρ : PadicAlgCl p)
    (hA : aux_sym_7570 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.aux_sym_3533 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem alg_hom_lt_of_derivation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [aux_iff_lem_1901 _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem alg_hom_norm_eq_zero_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct121 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      aux_sym_9748 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := eq_of_valuation_derivation_lem_302 H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem alg_hom_norm_lt_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct121 l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    aux_sym_9748 (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (eq_of_valuation_derivation_lem_302 H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, alg_hom_eq_of_derivation_prime_lem_2 H.toAuxStruct28 ρ hA, H.norm]
    · simp
    · rw [alg_hom_eq_of_derivation_prime_lem_2 H.toAuxStruct28 ρ hA]
      exact alg_hom_lt_of_derivation_prime_lem_3 H.toAuxStruct28 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (eq_of_valuation_derivation_lem_302 H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [alg_hom_eq_of_derivation_prime_lem_2 H.toAuxStruct28 ρ hA]
      exact alg_hom_lt_of_derivation_prime_lem_3 H.toAuxStruct28 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem norm_log_eq_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AuxStruct121 l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : aux_sym_6360 (w z) = Real.log ‖c‖ ∧ aux_sym_9748 (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine eq_of_valuation_derivation_lem_302 H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [alg_hom_eq_of_derivation_prime_lem_2 H.toAuxStruct28 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def primeNormOptionDef {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (primeDef_114 p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem norm_eq_of_prime_lem_28 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : primeDef_114 p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := norm_eq_of_prime_lem_16 q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem eq_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : primeDef_114 p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := primeNormDef_8 p)).mp h

theorem norm_lt_of_prime_lem_7 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : primeDef_114 p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => eq_of_prime_norm_lem r q q' hq hq'

theorem sum_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (primeNormOptionDef r)).Finite ∧ ∑ᶠ d, primeNormOptionDef r d = 0 := by
  have aux_sym_7472 : (Function.support fun q : primeDef_114 p => primeNormOptionDef r (some (some q))).Finite := by
    refine (norm_lt_of_prime_lem_7 r).subset ?_
    intro q hq
    simp only [Function.mem_support, primeNormOptionDef, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (primeDef_114 p) => primeNormOptionDef r (some o)).Finite := by
    refine ((aux_sym_7472.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have aux_sym_3246 : (Function.support (primeNormOptionDef r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨aux_sym_3246, ?_⟩
  rw [finsum_option (f := primeNormOptionDef r) hmid,
    finsum_option (f := fun o => primeNormOptionDef r (some o)) aux_sym_7472]
  have hq : (∑ᶠ q : primeDef_114 p, primeNormOptionDef r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : primeDef_114 p := Quotient.mk (primeNormDef_8 p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := primeNormDef_8 p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [primeNormOptionDef, h0]
      · intro q hq
        simp only [primeNormOptionDef]
        exact ite_eq_right_iff.mpr fun h' => (hq (eq_of_prime_norm_lem r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [primeNormOptionDef]
      exact ite_eq_right_iff.mpr fun h' => (hr (norm_eq_of_prime_lem_28 r q h')).elim
  rw [hq]
  simp only [primeNormOptionDef]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem aux_eq_lem_1139 {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (aux_sym_5944 : Z ≠ 0) (h_step_2415 : zp = Z / X) (aux_sym_7858 : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← aux_sym_7858, h_step_2415, hc]
  field_simp

theorem eq_zero_of_valuation_derivation_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    aux_sym_6360 (w (some none) (X / Y)) = 0 ∧ aux_sym_9748 (w (some none) (X / Y)) = -1 := by
  have hG := h.fld_1322.1
  have hsum := h.fld_2338.sum
  have aux_sym_8200 := h.fld_2338.prod
  have hX : X ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hY : Y ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have aux_sym_5944 : Z ≠ 0 := by rintro rfl; simp at aux_sym_8200
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.aux_sym_7269
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have h_step_2415 : zp ≠ 0 := by rw [h.aux_sym_8268]; exact div_ne_zero aux_sym_5944 hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨h_step_8231, h_step_49849⟩ := norm_log_eq_of_valuation_lem_4 h_step_15987 (w (some none)) hG h_step_2415
  obtain ⟨aux_sym_446, aux_sym_8282⟩ := alg_hom_norm_eq_zero_of_valuation_lem_4 h_step_15987 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with aux_sym_6589
  set A := algebraMap (PadicAlgCl p) F α with h_step_53407
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) h_step_2415
  have hvu : aux_sym_6360 (v u) = 0 ∧ aux_sym_9748 (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ h_step_2415
    have m := aux_eq_lem_9512 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr h_step_2415)
    rw [← map_mul, e, aux_sym_446, aux_sym_8282, h_step_8231, h_step_49849] at m
    constructor <;> linarith [m.1, m.2]
  have h_step_31771 : v zp < 1 := by
    rw [aux_sym_8469 _ ((Valuation.ne_zero_iff v).mpr h_step_2415), h_step_8231]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) h_step_15987.thin
  have h_step_11251 : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact h_step_31771
  have h_step_4229 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at h_step_11251
    exact zero_ne_one h_step_11251
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.aux_sym_8268]
    field_simp
  have aux_sym_7858 : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination aux_sym_8200
  have aux_sym_8526 : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact aux_eq_lem_1139 A X Y Z zp _ hA hX aux_sym_5944 h.aux_sym_8268 aux_sym_7858 (by rw [map_pow, map_inv₀, h_step_53407])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have h_step_25833 : η ≠ 0 := div_ne_zero hY hA
  have h_step_4851 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← aux_sym_8526, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact h_step_4229 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have h_step_55537 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_25833
  have h_step_21557 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_4851
  have aux_sym_1515 : aux_sym_6360 (v η) + (aux_sym_6360 (v (1 - η)) + aux_sym_6360 (v (1 - η))) = 0 ∧
      aux_sym_9748 (v η) + (aux_sym_9748 (v (1 - η)) + aux_sym_9748 (v (1 - η))) = 1 := by
    have hl := congrArg v aux_sym_8526
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, h_step_11251, one_mul, mul_one] at hl
    have m1 := aux_eq_lem_9512 (v (1 - η)) (v (1 - η)) h_step_21557 h_step_21557
    have aux_sym_1112 := aux_eq_lem_9512 (v η) (v (1 - η) * v (1 - η)) h_step_55537 (mul_ne_zero h_step_21557 h_step_21557)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at aux_sym_1112
    exact ⟨aux_sym_1112.1.symm, aux_sym_1112.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, aux_eq_zero_lem_215.2] at aux_sym_1515
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at aux_sym_1515
      rcases (aux_sym_1653 _ h_step_55537).mp hgt with h' | ⟨h', _⟩
      · linarith [aux_sym_1515.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, aux_eq_zero_lem_215.1, aux_eq_zero_lem_215.2] at aux_sym_1515
  have aux_sym_8119 := congrArg v hs
  rw [map_mul, map_mul, h_step_11251, one_mul, hb] at aux_sym_8119
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := aux_eq_lem_9512 _ _ hs0 h_step_55537
  rw [aux_sym_8119, aux_eq_zero_lem_215.1, aux_eq_zero_lem_215.2] at m
  constructor <;> linarith [m.1, m.2, aux_sym_1515.1, aux_sym_1515.2]

theorem alg_hom_eq_of_valuation_derivation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w)
    (r : PadicAlgCl p) (d : Option (Option (primeDef_114 p))) :
    aux_sym_9748 (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = primeNormOptionDef r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.aux_sym_9805.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact alg_hom_norm_lt_of_valuation_lem h_step_8748 (w none) h.aux_sym_2176.1 r hz
  · obtain ⟨hl, ho⟩ := eq_zero_of_valuation_derivation_lem_8 h
    simp only [primeNormOptionDef]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.aux_sym_9805.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (aux_sym_1653 _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases aux_sym_6612 : r = 0
        · rw [aux_sym_6612, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := alg_hom_norm_eq_zero_of_valuation_lem_4 h_step_15987 false _ h.fld_1322.1 r aux_sym_6612
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using aux_sym_6612)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (aux_sym_1653 _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have aux_sym_6612 : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := alg_hom_norm_eq_zero_of_valuation_lem_4 h_step_15987 false _ h.fld_1322.1 r aux_sym_6612
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using aux_sym_6612)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [aux_iff_lem_1901 _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact alg_hom_norm_lt_of_valuation_lem (aux_sym_8701 q) _ (h.fld_1530 q).1 (r - rep q) (e ▸ hz)

theorem alg_hom_sum_ne_zero_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, aux_sym_9748 (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => primeNormOptionDef r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact aux_eq_zero_lem_215.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.aux_sym_9805.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (aux_eq_lem_9512 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, alg_hom_eq_of_valuation_derivation_lem_5 h a d, ih.2 d]

theorem poly_aeval_ne_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, aux_sym_9748 (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => primeNormOptionDef r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := alg_hom_sum_ne_zero_of_valuation_lem_3 h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (aux_eq_lem_9512 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (alg_hom_eq_zero_of_valuation_derivation_lem h).2.2.2.2 d _, hd d, zero_add]

theorem sum_eq_zero_of_prime_multiset_lem {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => primeNormOptionDef r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => primeNormOptionDef r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := sum_eq_zero_of_prime_lem a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem poly_aeval_ne_zero_of_valuation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, h_step_28935⟩ := poly_aeval_ne_zero_of_valuation_lem h P hP
  obtain ⟨h_step_17208, h_step_17269⟩ := poly_aeval_ne_zero_of_valuation_lem h Q hQ
  have key : ∀ d, aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => primeNormOptionDef r d).sum -
        (Q.roots.map fun r => primeNormOptionDef r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ h_step_17208
    have m := aux_eq_lem_9512 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 h_step_17208))
      ((Valuation.ne_zero_iff (w d)).mpr h_step_17208)
    rw [← map_mul, e, h_step_28935 d, h_step_17269 d] at m
    omega
  obtain ⟨f1, s1⟩ := sum_eq_zero_of_prime_multiset_lem (p := p) P.roots
  obtain ⟨f2, s2⟩ := sum_eq_zero_of_prime_multiset_lem (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem poly_alg_hom_ne_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, aux_sym_9748 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, aux_sym_6643 w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := poly_aeval_ne_zero_of_valuation_lem_4 h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have h_step_17208 := (poly_aeval_ne_zero_of_valuation_lem h Q hQ).1
  obtain ⟨t, ht⟩ := h.fld_1322.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases h_step_26073 : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp h_step_26073, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ h_step_17208, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ h_step_17208]
  obtain ⟨h_step_30417, hsum'⟩ := poly_aeval_ne_zero_of_valuation_lem_4 h _ Q h_step_26073 hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (poly_aeval_ne_zero_of_valuation_lem h _ h_step_26073).1 h_step_17208
  rw [← e] at h_step_30417 hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := eq_of_valuation_derivation_lem_283 h
  have hD := alg_hom_eq_zero_of_valuation_derivation_lem h
  by_contra hcon
  have hw0 : aux_sym_6643 w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ aux_sym_6360 (aux_sym_6643 w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((aux_sym_8469 _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have aux_sym_2961 : aux_sym_6360 (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((aux_sym_1653 _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (aux_sym_1653 _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, aux_sym_6360 (w d g) = 0 ∧ 0 ≤ aux_sym_9748 (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [aux_sym_1653 _ hn] at h1
    have hl : aux_sym_6360 (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < aux_sym_9748 (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (aux_sym_8469 _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have aux_sym_6822 : (Function.support fun d => aux_sym_9748 (w d g)).Finite := h_step_30417
  rw [finsum_eq_sum _ aux_sym_6822] at hsum'
  have hmem : some none ∈ aux_sym_6822.toFinset := aux_sym_6822.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => aux_sym_9748 (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem aux_lt_lem_975 {γ : Γ} (h0 : γ ≠ 0) (aux_sym_1338 : aux_sym_9748 γ = 0) (h1 : γ < 1) : aux_sym_6360 γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have h_step_15650 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [aux_sym_9748] using aux_sym_1338
    simp only [aux_sym_6360, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem aux_lt_lem_1159 {γ : Γ} (h0 : γ ≠ 0) (hlg : aux_sym_6360 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [aux_sym_6360, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem poly_aeval_ne_zero_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      aux_sym_6643 w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := poly_aeval_ne_zero_of_valuation_lem_6 h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_step_7004
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [h_step_7004, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := aux_lt_lem_975 ((Valuation.ne_zero_iff _).2 hu)
      ((alg_hom_eq_zero_of_valuation_derivation_lem h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      aux_lt_lem_1159 ((Valuation.ne_zero_iff _).2 hu) (by rw [eq_of_valuation_derivation_lem_283 h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem alg_hom_sum_ne_zero_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_8748 : AuxStruct121 l D (X / Y) (α⁻¹ ^ 3)} {h_step_15987 : AuxStruct121 l D zp (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ q : primeDef_114 p, AuxStruct121 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (primeDef_114 p)) → Valuation F Γ} (h : aux_decl_571 α X Y Z zp h_step_8748 h_step_15987 aux_sym_8701 w) :
    (∀ g, {d | aux_sym_9748 (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, aux_sym_9748 (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, aux_sym_6643 w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [aux_sym_9748]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := poly_aeval_ne_zero_of_valuation_lem_5 h g hg
      simp_rw [hw]
      exact (poly_alg_hom_ne_zero_of_valuation_lem h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [aux_sym_9748]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := poly_aeval_ne_zero_of_valuation_lem_5 h g hg
      simp_rw [hw]
      exact (poly_alg_hom_ne_zero_of_valuation_lem h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := poly_aeval_ne_zero_of_valuation_lem_5 h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_step_7004
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (poly_alg_hom_ne_zero_of_valuation_lem h P Q hP hQ).2.2 hr1
    have h_step_23048 : aux_sym_6643 w r ≤ 1 := by
      show proj (w (some (some (aux_sym_62 p))) r) ≤ 1
      calc proj (w (some (some (aux_sym_62 p))) r) ≤ proj 1 := aux_mono_lem_13 (hr1 _)
        _ = 1 := map_one proj
    have hgr : aux_sym_6643 w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_23048) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem aux_eq_lem_13185 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_6360 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [aux_sym_6360, aux_sym_9748]

theorem aux_eq_zero_lem_2032 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

theorem aux_eq_zero_lem_1688 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (aux_eq_lem_13185 1).2]
  simp

theorem aux_lt_lem_53 {γ : Γ} (hl : aux_sym_6360 γ = 0) (ho : 0 < aux_sym_9748 γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [aux_eq_zero_lem_2032] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(aux_eq_lem_13185 x).1] at hl
  rw [(aux_eq_lem_13185 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem alg_hom_eq_of_valuation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have aux_sym_8036 : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp aux_sym_8036
  rw [← hx] at hl ho ⊢
  rw [(aux_eq_lem_13185 x).1] at hl
  rw [(aux_eq_lem_13185 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem poly_aeval_le_of_valuation_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [alg_hom_eq_of_valuation_prime_lem hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem poly_aeval_eq_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, alg_hom_eq_of_valuation_prime_lem hu hP]
  rw [alg_hom_eq_of_valuation_prime_lem hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (poly_aeval_le_of_valuation_lem_3 hu hs Q)) hs

theorem poly_finset_ne_zero_of_intermediate_field_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht aux_sym_1417 using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, aux_sym_1417 k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem of_valuation_poly_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (aux_sym_1338 : aux_sym_9748 (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => aux_sym_1338 (by rw [h]; exact aux_eq_zero_lem_1688)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have aux_sym_6589 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        poly_aeval_eq_of_valuation_lem hu hs _ hr.1]
      rw [poly_aeval_eq_of_valuation_lem hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_aeval_le_of_valuation_lem_3 hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at aux_sym_6589
    exact zero_ne_one aux_sym_6589
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have aux_sym_6589 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        poly_aeval_eq_of_valuation_lem hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, poly_aeval_eq_of_valuation_lem hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_aeval_le_of_valuation_lem_3 hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at aux_sym_6589
    exact pow_ne_zero _ hg0 aux_sym_6589.symm

theorem ne_zero_of_derivation_alg_hom_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p), AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : AuxStruct302 α v h_step_8748 aux_sym_8701) :
    ∀ g : F, {i | ∃ a, AuxStruct101 (aux_sym_4171 α i) a ∧ aux_sym_9748 ((derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h aux_eq_zero_lem_2032
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => poly_finset_ne_zero_of_intermediate_field_lem_3 (h.aux_sym_9805 j).deg hg
  choose n A h_step_37854 hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → primeDef_114 p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (primeNormDef_8 p) ⟨x, hx⟩ else aux_sym_62 p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (primeDef_114 p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, aux_sym_1338⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change AuxStruct101 0 a at ha
    change aux_sym_9748 ((aux_sym_8701 j q).u a g) ≠ 0 at aux_sym_1338
    obtain ⟨aux_sym_7039, h_step_26621⟩ := (aux_sym_8701 j q).place a ha
    have hs : (aux_sym_8701 j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact aux_lt_lem_53 (aux_sym_7039.1 _) (by rw [h_step_26621]; norm_num)
    have aux_sym_5102 := of_valuation_poly_lem_3 aux_sym_7039 hs (hsum j) aux_sym_1338
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (h_step_37854 j) (hAn j))).mpr aux_sym_5102)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have aux_sym_4153 : ‖a‖ < 1 := ha.1
    have hq := norm_eq_of_prime_lem_16 q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl aux_sym_4153.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h aux_sym_4153) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (primeNormDef_8 p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := primeNormDef_8 p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact aux_sym_4153
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem aux_eq_lem_11916 {γ : Γ} (h0 : γ ≠ 0) (hl : aux_sym_6360 γ = 0) (ho : aux_sym_9748 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem aux_eq_zero_lem_359 : aux_sym_9748 (1 : Γ) = 0 := by
  simp [aux_sym_9748]
  rfl

theorem aux_eq_zero_lem_1789 : aux_sym_9748 (0 : Γ) = 0 := by
  simp [aux_sym_9748]

theorem alg_hom_eq_of_valuation_lem_31 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  aux_eq_lem_11916 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem alg_hom_le_of_valuation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (alg_hom_eq_of_valuation_lem_31 hu hc).le

theorem eq_zero_of_valuation_alg_hom_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [alg_hom_eq_of_valuation_lem_31 hu hc] at h
  exact lt_irrefl _ h

theorem poly_alg_hom_ne_zero_of_valuation_lem_2 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [alg_hom_eq_of_valuation_lem_31 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (alg_hom_le_of_valuation_lem_9 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have h_step_17208 : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ h_step_17208 ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem poly_aeval_le_of_valuation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (alg_hom_le_of_valuation_lem_9 hu _) (pow_le_one' hg _)

theorem le_of_intermediate_field_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem ne_zero_of_valuation_lem_18 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : aux_sym_9748 (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, aux_eq_zero_lem_1789] at hg
    exact hg rfl
  · intro h
    rw [h, aux_eq_zero_lem_359] at hg
    exact hg rfl

theorem alg_hom_lt_of_intermediate_field_valuation_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {aux_sym_6713 : F} (h_step_49471 : aux_sym_6713 ≠ 0) (hg0 : u aux_sym_6713 ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (poly_aeval_le_of_valuation_lem_12 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := poly_alg_hom_ne_zero_of_valuation_lem_2 hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, aux_sym_1417⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have aux_sym_7719 : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at aux_sym_1417; exact he aux_sym_1417
    have ht : t ≠ 0 := by rintro rfl; simp at aux_sym_1417; exact he aux_sym_1417
    rw [aux_sym_1417, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := le_of_intermediate_field_valuation_lem_2 u _ hE aux_sym_6713
  have h2 := le_of_intermediate_field_valuation_lem_2 u _ hE aux_sym_6713⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr h_step_49471))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem alg_hom_lt_of_valuation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h_step_23650 : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg h_step_23650
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (alg_hom_le_of_valuation_lem_9 hu c)

theorem alg_hom_lt_of_valuation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have aux_sym_8602 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, alg_hom_eq_of_valuation_lem_31 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, alg_hom_eq_of_valuation_lem_31 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (alg_hom_le_of_valuation_lem_9 hu c)

theorem aux_sym_8448 {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have aux_sym_989 := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have h_step_34892 : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have h_step_49023 : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases h_step_49023 with hb1 | hc1
    · left
      have aux_sym_446 : ‖c‖ < ‖α‖ := not_le.mp fun h => h_step_34892 ⟨hb1, h⟩
      refine ⟨hb1, aux_sym_446, ?_⟩
      by_contra aux_sym_8036
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm aux_sym_8036)
      have h2 := heq _ hbc (max_lt hlt' (aux_sym_446.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => h_step_34892 ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra aux_sym_8036
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc aux_sym_8036
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem iff_of_valuation_derivation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p),
      AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : AuxStruct302 α v h_step_8748 aux_sym_8701) {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, AuxStruct101 (aux_sym_4171 α i) a ∧ ∀ g, u g ≤ 1 ↔ (derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (primeNormDef_8 p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := primeNormDef_8 p) ⟨b, hb⟩
  have hIn : AuxStruct101 (0 : PadicAlgCl p) (b - rep (Quotient.mk (primeNormDef_8 p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (primeNormDef_8 p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.alg_hom_fld_36 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem iff_of_valuation_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p),
      AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : AuxStruct302 α v h_step_8748 aux_sym_8701) {u : Valuation F Γ} (hu : aux_sym_9762 (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, AuxStruct101 (aux_sym_4171 α i) a ∧ ∀ g, u g ≤ 1 ↔ (derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.alg_hom_fld_8 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem iff_of_derivation_alg_hom_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_step_8748 : ∀ j : Fin 3, AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {aux_sym_8701 : ∀ (j : Fin 3) (q : primeDef_114 p), AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : AuxStruct302 α v h_step_8748 aux_sym_8701) :
    ∀ u, aux_sym_9762 (PadicAlgCl p) u → (∃ g, aux_sym_9748 (u g) ≠ 0) →
      ∃ i a, AuxStruct101 (aux_sym_4171 α i) a ∧ ∀ g, u g ≤ 1 ↔ (derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨aux_sym_6713, hg0⟩ := hnt
  obtain ⟨h_step_49471, h_step_41293⟩ := ne_zero_of_valuation_lem_18 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.aux_sym_7269
    rw [norm_zero] at this
    linarith
  have h_step_51533 : u (algebraMap (PadicAlgCl p) F α) = 1 := alg_hom_eq_of_valuation_lem_31 hu hα0
  by_cases aux_sym_3246 : ∀ i, u (v i) ≤ 1
  · have aux_sym_3753 : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (aux_sym_3246 i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.aux_sym_9805 i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (aux_sym_3246 _)) (aux_sym_3246 _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have h_step_1188 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.aux_sym_9805 j).deg]; norm_num)
      exact alg_hom_lt_of_intermediate_field_valuation_lem hu h_step_49471 h_step_41293 hfin (by rw [map_div₀, aux_sym_3753, aux_sym_3753, div_one])
    choose bs hbs using h_step_1188
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have aux_sym_6589 : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.aux_sym_9805 i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have h_step_32201 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [aux_sym_6589]
        refine alg_hom_lt_of_valuation_lem_14 hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, aux_sym_3753, aux_sym_3753, div_one]
      refine poly_alg_hom_ne_zero_of_valuation_lem_2 hu (aux_sym_3753 i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using h_step_32201
    choose r hr using hres
    have h_step_18371 : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.aux_sym_9805 j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (eq_zero_of_valuation_alg_hom_lem_3 hu hlt)
    have h_step_34531 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := alg_hom_lt_of_valuation_lem_2 hu
        (alg_hom_lt_of_valuation_lem_2 hu (hr j) (hr (j + 1)) (aux_sym_3246 _)) (hr (j + 2)) (aux_sym_3246 _)
      rw [(h.aux_sym_9805 j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (eq_zero_of_valuation_alg_hom_lem_3 hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := h_step_34531 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => alg_hom_lt_of_valuation_lem_14 hu (hr j) (hr (j + 1)) (aux_sym_3753 _)
    have h_step_7770 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => alg_hom_lt_of_valuation_lem_14 hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) h_step_51533
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.aux_sym_7269
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, h_step_34531 m, norm_one]
    rcases aux_sym_8448 h.aux_sym_7269 (h_step_18371 m) (h_step_34531 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine iff_of_valuation_derivation_lem h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (h_step_7770 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine iff_of_valuation_derivation_lem_7 h hu m _ _ ?_ ?_ (hsj _) (h_step_7770 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine iff_of_valuation_derivation_lem_7 h hu (m + 2) _ _ ?_ ?_ (hsj _) (h_step_7770 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at aux_sym_3246
    obtain ⟨m, hm⟩ := aux_sym_3246
    rw [not_le] at hm
    have h_step_34892 : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have aux_sym_4595 := (h.aux_sym_9805 m).sum
      have aux_sym_6094 := congrArg u (h.aux_sym_9805 m).prod
      rw [map_mul, map_mul, map_one] at aux_sym_6094
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [aux_sym_6094] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [aux_sym_6094] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← aux_sym_4595]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le h_step_51533.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, h_step_16832⟩ := h_step_34892
    refine iff_of_valuation_derivation_lem_7 h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.aux_sym_9805 j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le h_step_51533.le h_step_16832.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, h_step_51533, div_one]
      exact h_step_16832

end IntermediateFieldValuationNs60

theorem aux_lem_4550 : auxDef_10422 := by
  intro hC hG hU h_step_53365 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := IntermediateFieldValuationNs60.aux_decl_808 x y with aux_sym_6589
  have hT := IntermediateFieldValuationNs60.of_derivation_prime_lem hd hα
  have hE := fun j => IntermediateFieldValuationNs60.alg_hom_norm_ne_zero_of_derivation_lem_7 (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_step_19903 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have h_step_55588 : aux_decl_37 D := h_step_53365 p F D α x y hd h_step_19903
  have h_step_17113 : ∀ j : Fin 3, ∃ H : AuxStruct121 l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.toAuxStruct28.AuxNs1035 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      AuxNs3358 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose h_step_8748 hAF h_step_14678 using h_step_17113
  have h_step_47409 : ∀ (j : Fin 3) (q : IntermediateFieldValuationNs60.primeDef_114 p),
      ∃ H : AuxStruct121 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (IntermediateFieldValuationNs60.rep (p := p) q)) 0,
      H.toAuxStruct28.AuxNs1035 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      AuxNs3358 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (IntermediateFieldValuationNs60.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (IntermediateFieldValuationNs60.norm_eq_of_prime_lem_16 q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose aux_sym_8701 hDF h_step_42762 using h_step_47409
  have hW : ∀ (i : Fin 3 × Option (IntermediateFieldValuationNs60.primeDef_114 p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → IntermediateFieldValuationNs60.aux_sym_4171 α i ≠ 0) → IntermediateFieldValuationNs60.valuationDerivationAlgHomDef_2 (IntermediateFieldValuationNs60.derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i) b w := by
    intro i b
    by_cases hb : b = false → IntermediateFieldValuationNs60.aux_sym_4171 α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (IntermediateFieldValuationNs60.derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (IntermediateFieldValuationNs60.derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701 i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let aux_sym_7763 : Fin 3 → Option (Option (IntermediateFieldValuationNs60.primeDef_114 p)) → Valuation F Γ :=
    fun j d => W (IntermediateFieldValuationNs60.aux_sym_6150 j d).1 (IntermediateFieldValuationNs60.aux_sym_6150 j d).2
  have h_step_25218 : ∀ j : Fin 3, IntermediateFieldValuationNs60.aux_decl_571 α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (h_step_8748 j) (h_step_8748 (j + 2)) (aux_sym_8701 j) (aux_sym_7763 j) := by
    intro j
    have h_step_18917 : IntermediateFieldValuationNs60.AuxNs2322 D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { aux_sym_3447 := hl, flow := h_step_55588, aux_sym_7269 := hα, aux_sym_9805 := hT j, fld_2338 := h_step_18917
        aux_sym_8268 := by rw [h3]
        alg_hom_fld_8 := hAF j, alg_hom_fld_10 := h_step_14678 j
        alg_hom_fld_22 := by have := hAF (j + 2); rwa [h4] at this
        alg_hom_fld_4 := by have := h_step_14678 (j + 2); rwa [h4] at this
        alg_hom_fld_36 := hDF j, alg_hom_fld_34 := h_step_42762 j
        aux_sym_2176 := hW (j, none) true (by simp)
        fld_1322 := hW (j + 2, none) false (fun _ => hc0)
        fld_1530 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → aux_sym_348 p (PadicAlgCl p) F D := fun j =>
    { aux_sym_6643 := IntermediateFieldValuationNs60.aux_sym_6643 (aux_sym_7763 j)
      δ0 := (aux_sym_8701 j (IntermediateFieldValuationNs60.aux_sym_62 p)).δ 0
      Dir := Option (Option (IntermediateFieldValuationNs60.primeDef_114 p))
      w := aux_sym_7763 j
      δ := IntermediateFieldValuationNs60.derivationAlgHomPrimeDef (h_step_8748 j) (h_step_8748 (j + 2)) (aux_sym_8701 j)
      small := (IntermediateFieldValuationNs60.alg_hom_eq_zero_of_valuation_derivation_lem (h_step_25218 j)).1
      aux_sym_4058 := (IntermediateFieldValuationNs60.alg_hom_eq_zero_of_valuation_derivation_lem (h_step_25218 j)).2.1
      size := IntermediateFieldValuationNs60.eq_of_valuation_derivation_lem_283 (h_step_25218 j)
      const := (IntermediateFieldValuationNs60.alg_hom_eq_zero_of_valuation_derivation_lem (h_step_25218 j)).2.2.2.2
      scale := (IntermediateFieldValuationNs60.alg_hom_eq_zero_of_valuation_derivation_lem (h_step_25218 j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (h_step_25218 j).aux_sym_2176.2.2.2
        · exact (h_step_25218 j).fld_1322.2.2.2
        · exact ((h_step_25218 j).fld_1530 q).2.2.2
      fin := (IntermediateFieldValuationNs60.alg_hom_sum_ne_zero_of_valuation_lem (h_step_25218 j)).1
      sum := (IntermediateFieldValuationNs60.alg_hom_sum_ne_zero_of_valuation_lem (h_step_25218 j)).2.1
      regular := (IntermediateFieldValuationNs60.alg_hom_sum_ne_zero_of_valuation_lem (h_step_25218 j)).2.2
      aux_sym_1668 := (IntermediateFieldValuationNs60.alg_hom_eq_zero_of_valuation_derivation_lem (h_step_25218 j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (h_step_25218 j).aux_sym_2176.2.1
        · exact (h_step_25218 j).fld_1322.2.1
        · exact ((h_step_25218 j).fld_1530 q).2.1
      compat := IntermediateFieldValuationNs60.le_of_valuation_derivation_lem_117 (h_step_25218 j) hU }
  have aux_sym_10797 : IntermediateFieldValuationNs60.AuxStruct302 α v h_step_8748 aux_sym_8701 :=
    { aux_sym_3447 := hl, flow := h_step_55588, aux_sym_7269 := hα, aux_sym_9805 := hT, alg_hom_fld_8 := hAF, alg_hom_fld_10 := h_step_14678, alg_hom_fld_36 := hDF, alg_hom_fld_34 := h_step_42762 }
  let A : AuxStruct20 l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (IntermediateFieldValuationNs60.primeDef_114 p)
      z := IntermediateFieldValuationNs60.aux_sym_4636 v
      c := IntermediateFieldValuationNs60.aux_sym_4171 α
      H := IntermediateFieldValuationNs60.derivationAlgHomPrimeDef_2 h_step_8748 aux_sym_8701
      aux_sym_2072 := fun e => IntermediateFieldValuationNs60.aux_sym_6150 e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [IntermediateFieldValuationNs60.aux_sym_6150, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      aux_sym_1139 := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [IntermediateFieldValuationNs60.aux_sym_6150, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(h_step_25218 j).aux_sym_2176.1, rfl⟩
        · exact ⟨(h_step_25218 j).fld_1322.1, rfl⟩
        · exact ⟨((h_step_25218 j).fld_1530 q).1, rfl⟩
      fld_2262 := by
        rintro ⟨j, _ | q⟩
        · exact (IntermediateFieldValuationNs60.alg_hom_norm_eq_of_derivation_lem (l := l) (hT j) hα).1 _ (hAF j)
        · exact (IntermediateFieldValuationNs60.alg_hom_norm_eq_of_derivation_lem (l := l) (hT j) hα).2 _ (IntermediateFieldValuationNs60.norm_eq_of_prime_lem_16 q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (IntermediateFieldValuationNs60.aux_sym_6150 (p := p) j d).1 = (IntermediateFieldValuationNs60.aux_sym_6150 (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [IntermediateFieldValuationNs60.aux_sym_6150, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      aux_sym_3750 := IntermediateFieldValuationNs60.ne_zero_of_derivation_alg_hom_lem_4 aux_sym_10797
      all := IntermediateFieldValuationNs60.iff_of_derivation_alg_hom_lem aux_sym_10797 }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, h_step_14678 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (IntermediateFieldValuationNs60.norm_eq_of_prime_lem_16 q), hDF j q, h_step_42762 j q⟩

end aux_sym_5167.AuxNs899
