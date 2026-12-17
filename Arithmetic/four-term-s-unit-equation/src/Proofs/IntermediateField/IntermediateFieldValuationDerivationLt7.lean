import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs2407

theorem aux_lt_lem_586 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (aux_sym_1338 : aux_sym_9748 x = aux_sym_9748 y) (h : x < y) : aux_sym_6360 x < aux_sym_6360 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at aux_sym_1338 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem aux_lt_lem_1332 {x y : Γ} (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aux_eq_lem_3879 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 x = aux_sym_9748 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem aux_le_lem_1915 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : aux_sym_6360 x ≤ aux_sym_6360 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem aux_eq_zero_lem_451 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [aux_sym_9748]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [aux_sym_9748]
  rw [aux_lem_10337 h0 h1, hx, hy, add_zero]

theorem aux_eq_zero_lem_1689 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem aux_lem_24610 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem aux_sym_2416 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have := aux_lem_24610 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply aux_eq_lem_3879 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.aux_sym_4058, e, S.const]

theorem aux_eq_zero_lem_1886 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  constructor <;> simp [aux_sym_6360, aux_sym_9748] <;> rfl

theorem aux_lt_lem_219 {γ : Γ} (h : aux_sym_6360 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact aux_lt_lem_1332 one_ne_zero (by rw [aux_eq_zero_lem_1886.1]; exact h) h0

theorem aux_le_lem_6074 {γ : Γ} (hl : aux_sym_6360 γ ≤ 0) (ho : aux_sym_9748 γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (aux_lt_lem_219 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (aux_eq_lem_3879 h0 one_ne_zero (h.trans aux_eq_zero_lem_1886.1.symm)
        (ho.trans aux_eq_zero_lem_1886.2.symm)).le

theorem aux_le_lem_608 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : aux_sym_6360 γ ≤ 0 :=
  (aux_le_lem_1915 h0 h).trans aux_eq_zero_lem_1886.1.le

theorem lt_of_derivation_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} (h : S.aux_sym_6643 g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply aux_lt_lem_219
  rw [S.size]
  exact (aux_lt_lem_586 h0 one_ne_zero ((S.aux_sym_4058 g).trans aux_eq_zero_lem_1886.2.symm) h).trans_eq
    aux_eq_zero_lem_1886.1

theorem le_of_derivation_lem_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.aux_sym_6643 g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply aux_le_lem_6074 _ (S.aux_sym_4058 g)
  rw [← S.size d]
  exact aux_le_lem_608 ((Valuation.ne_zero_iff _).mpr hg) h

theorem alg_hom_le_of_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : K)
    (h : S.aux_sym_6643 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply aux_le_lem_6074 _ (S.const d c)
  rw [S.size d]
  exact aux_le_lem_608 ((Valuation.ne_zero_iff _).mpr hg) h

theorem le_of_derivation_alg_hom_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {g : F} (hg : S.aux_sym_6643 g ≤ 1) (c : K)
    (hc : S.aux_sym_6643 (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.aux_sym_6643 (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.aux_sym_6643 g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (alg_hom_le_of_derivation_lem_15 S d c h1) (lt_of_derivation_lem_2 S d hc).le)

theorem iff_of_valuation_lem_40 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have aux_sym_6589 : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr aux_sym_6589)

theorem mem_of_list_lem_69 {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ auxDef_1897 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem lt_of_derivation_lem_53 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (aux_sym_4461.aux_sym_1281 D δ a ζ).length,
      (aux_sym_4461.aux_sym_1281 D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (aux_sym_4461.aux_sym_1281 D δ a ζ).length := by
    simp [aux_sym_4461.aux_sym_1281]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [aux_sym_4461.aux_sym_1281]

theorem mem_of_derivation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ aux_sym_4461.aux_sym_10853 D δ a ζ := by
  obtain ⟨hk, aux_sym_6527⟩ := lt_of_derivation_lem_53 D δ a ζ k
  obtain ⟨hi, aux_sym_1143⟩ := lt_of_derivation_lem_53 D δ a ζ i
  rw [← aux_sym_6527, ← aux_sym_1143]
  exact mem_of_list_lem_69 _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem ne_zero_of_derivation_lem_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : aux_sym_4461.aux_sym_9970 D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.aux_sym_8187 i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [aux_sym_68, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem le_of_derivation_lem_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (aux_sym_8036 : ∀ k, a k ≠ 0)
    (hS : ¬ AuxNs3684 S a) {i : Fin 4} (hi : S.aux_sym_6643 (a i) = aux_sym_4 S.aux_sym_6643 a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [AuxNs3684, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine le_of_derivation_alg_hom_lem_24 S ?_ c hc d
  rw [iff_of_valuation_lem_40 _ (aux_sym_8036 i), hi]
  exact Finset.le_sup (f := fun i => S.aux_sym_6643 (a i)) (Finset.mem_univ k)

theorem eq_of_derivation_complex_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => aux_sym_4461.aux_sym_10853 D δ a ζ) (aux_sym_8036 : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ AuxNs3684 (C.S x) a)
    {i : Fin 4} (hi : (C.S x).aux_sym_6643 (a i) = aux_sym_4 (C.S x).aux_sym_6643 a) :
    (C.S y).aux_sym_6643 (a i) = aux_sym_4 (C.S y).aux_sym_6643 a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).aux_sym_6643 (a k) ≤ (C.S y).aux_sym_6643 (a i) := by
    intro k
    rw [← iff_of_valuation_lem_40 _ (aux_sym_8036 i)]
    by_cases hki : k = i
    · rw [hki, div_self (aux_sym_8036 i), Valuation.map_one]
    apply le_of_derivation_lem_131 (C.S y) d'
    exact ((hg _ (mem_of_derivation_lem_32 D _ a ζ hki)).2.2).mp
      (le_of_derivation_lem_103 (C.S x) a aux_sym_8036 hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).aux_sym_6643 (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem exists_of_derivation_complex_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ)
    (hC : Core C) (ha : aux_sym_9970 D a) (hB : aux_sym_363 D a ⊆ B) : ∃ x, AuxNs3684 (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).aux_sym_6643 (a k)
  have hP : ∀ x, (C.S x).aux_sym_6643 (a i) = aux_sym_4 (C.S x).aux_sym_6643 a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact eq_of_derivation_complex_lem a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (ne_zero_of_derivation_lem_23 ha hj.symm)
  have hle := le_of_derivation_lem_103 (C.S x) a ha.ne (hno x) (hP x) d j
  rw [iff_of_valuation_lem_40 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem aux_eq_lem_13463 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem aux_eq_zero_lem_1157 {x y : Γ} (hx : aux_sym_9748 x = 0) (hy : aux_sym_9748 y = 0) : aux_sym_9748 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine aux_eq_zero_lem_451 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [aux_sym_9748]
  rw [aux_eq_lem_13463 h1, hy, neg_zero]

theorem aux_eq_zero_lem_1058 {x : Γ} (hx : aux_sym_9748 x = 0) (n : ℕ) : aux_sym_9748 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [aux_sym_9748]
    rfl
  | succ n ih => rw [pow_succ]; exact aux_eq_zero_lem_451 ih hx

theorem eq_zero_of_finset_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, aux_sym_9748 (f i) = 0) : aux_sym_9748 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show aux_sym_9748 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [aux_sym_9748]
  | insert b s hb ih => rw [Finset.sup_insert]; exact aux_eq_zero_lem_1689 (h b) ih

theorem eq_zero_of_valuation_derivation_lem_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, aux_sym_9748 (w g) = 0)
    (a : Fin 4 → F) :
    aux_sym_9748 (aux_sym_2658 D w δ a) = 0 ∧ aux_sym_9748 (auxDef_5415 D w δ a) = 0 ∧ aux_sym_9748 (finsetDef_69 D w δ a) = 0 ∧
      aux_sym_9748 (aux_sym_2030 D w a) = 0 ∧ aux_sym_9748 (aux_sym_2 D w a) = 0 ∧ aux_sym_9748 (aux_sym_6281 D w δ a 2) = 0 ∧
      aux_sym_9748 (aux_sym_9735 D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, aux_sym_9748 (aux_sym_4 w b) = 0 := fun b =>
    eq_zero_of_finset_lem _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, aux_sym_9748 (aux_sym_2 D w b) = 0 := fun b =>
    aux_eq_zero_lem_1157 (eq_zero_of_finset_lem _ _ fun q => hw _) (aux_eq_zero_lem_1058 (hA b) _)
  have hnn : aux_sym_9748 (aux_sym_6 D w a) = 0 :=
    aux_eq_zero_lem_1157 (aux_eq_zero_lem_1689 (hw _) (hw _)) (aux_eq_zero_lem_1058 (hA a) _)
  have hem : aux_sym_9748 (aux_sym w a) = 0 := aux_eq_zero_lem_1157 (aux_eq_zero_lem_1689 (hw _) (hw _)) (hA a)
  have hnb : aux_sym_9748 (aux_sym_5 w a) = 0 := aux_eq_zero_lem_1157 (hw _) (aux_eq_zero_lem_1058 (hA a) _)
  have hmn : ∀ k, aux_sym_9748 (aux_sym_6281 D w δ a k) = 0 := fun k =>
    aux_eq_zero_lem_1157 (hw _) (aux_eq_zero_lem_1058 (hA a) _)
  have hjm : aux_sym_9748 (aux_sym_9735 D w δ a) = 0 := eq_zero_of_finset_lem _ _ hmn
  have hpos : aux_sym_9748 (aux_sym_7 D w a) = 0 := by
    unfold aux_sym_7
    refine aux_eq_zero_lem_1157 (aux_eq_zero_lem_451 (aux_eq_zero_lem_1058 (hep a) _)
      (aux_eq_zero_lem_1058 hnb _)) (aux_eq_zero_lem_451 (aux_eq_zero_lem_1058 hem _) (aux_eq_zero_lem_1689 hnb ?_))
    exact aux_eq_zero_lem_451 (hw _) (aux_eq_zero_lem_1058 hem _)
  have hz2 : aux_sym_9748 (aux_sym_2658 D w δ a) = 0 := by
    unfold aux_sym_2658
    refine aux_eq_zero_lem_1689 (aux_eq_zero_lem_1689 (aux_eq_zero_lem_1058 (aux_eq_zero_lem_451 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact aux_eq_zero_lem_1058 (hw _) _
    · simp [aux_sym_9748]
  have h_step_13830 : ∀ b : Fin 4 → F, aux_sym_9748 (aux_sym_8363 D w δ b) = 0 := fun b => by
    unfold aux_sym_8363
    refine aux_eq_zero_lem_451 (hA b) ?_
    split_ifs <;> exact hw _
  have h_step_33569 : aux_sym_9748 (finsetDef_69 D w δ a) = 0 := eq_zero_of_finset_lem _ _ fun k => h_step_13830 _
  refine ⟨hz2, ?_, h_step_33569, aux_eq_zero_lem_1157 (hw _) (aux_eq_zero_lem_1058 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold auxDef_5415
  split_ifs
  · exact aux_eq_zero_lem_451 hnn (hep a)
  · exact h_step_33569

theorem eq_zero_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, aux_sym_9748 (w g) = 0) :
    aux_sym_9748 (aux_sym_5675 D w δ a ζ) = 0 ∧ aux_sym_9748 (aux_sym_261 D w δ a ζ) = 0 := by
  have P := eq_zero_of_valuation_derivation_lem_21 D w δ hw
  constructor
  · unfold aux_sym_5675
    split_ifs with h1 h2
    · exact (P _).1
    · exact aux_eq_zero_lem_1058 (aux_eq_zero_lem_1689 (aux_eq_zero_lem_451 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (aux_eq_zero_lem_1058 (P _).2.2.2.2.2.1 _)) _
    · exact aux_eq_zero_lem_1058 (aux_eq_zero_lem_1689 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold aux_sym_261
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem aux_le_lem_2560 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (ho : aux_sym_9748 y ≤ aux_sym_9748 x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem le_of_derivation_complex_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (aux_sym_1305 : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, aux_sym_1305 x ≠ 0 ∧ aux_sym_9748 (aux_sym_1305 x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ aux_sym_6360 (fd x d) = aux_sym_6360 (aux_sym_1305 x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → aux_sym_9748 (fd e.1 e.2) < 0 →
      aux_sym_6360 (fd e.1 e.2) < aux_sym_6360 (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ aux_sym_9748 (fd x d)) :
    ∃ x₀, ∀ x, aux_sym_1305 x ≤ aux_sym_1305 x₀ ∧ ∀ d, fd x d ≤ aux_sym_1305 x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => aux_sym_6360 (aux_sym_1305 x))
  have aux_sym_706 : ∀ x, aux_sym_1305 x ≤ aux_sym_1305 x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (aux_lt_lem_1332 (h0 x₀).1 h (h0 x).1).le
    · exact (aux_eq_lem_3879 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨aux_sym_706 x, fun d => ?_⟩⟩
  have hle : aux_sym_6360 (fd x d) ≤ aux_sym_6360 (aux_sym_1305 x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (aux_lt_lem_1332 (h0 x₀).1 h (hd x d).1).le
  · have aux_sym_1338 : 0 ≤ aux_sym_9748 (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', aux_sym_7719⟩ := hE
        by_contra hneg
        have h1 : aux_sym_6360 (fd x d) < aux_sym_6360 (fd e'.1 e'.2) := he ⟨x, d⟩ e' aux_sym_7719 (not_le.mp hneg)
        have h2 : aux_sym_6360 (fd e'.1 e'.2) ≤ aux_sym_6360 (aux_sym_1305 x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' aux_sym_7719 => hE ⟨e', aux_sym_7719⟩
    exact aux_le_lem_2560 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact aux_sym_1338)

theorem iff_of_valuation_lem_34 {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : aux_sym_9748 (w' g) = -aux_sym_9748 (w g))
    (hl : aux_sym_6360 (w' g) = aux_sym_6360 (w g) - len * aux_sym_9748 (w g)) :
    (x' = 0 ↔ x = 0) ∧ aux_sym_9748 x' = -aux_sym_9748 x ∧ aux_sym_6360 x' = aux_sym_6360 x - len * aux_sym_9748 x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem iff_of_derivation_complex_lem (hM : auxDef_2509) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ) (hz : ζ ^ 8 = -1) (ha : aux_sym_9970 D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((aux_sym_5675 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        aux_sym_5675 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      aux_sym_9748 (aux_sym_5675 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -aux_sym_9748 (aux_sym_5675 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      aux_sym_6360 (aux_sym_5675 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        aux_sym_6360 (aux_sym_5675 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * aux_sym_9748 (aux_sym_5675 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((aux_sym_261 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      aux_sym_9748 (aux_sym_261 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -aux_sym_9748 (aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      aux_sym_6360 (aux_sym_261 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        aux_sym_6360 (aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * aux_sym_9748 (aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := aux_lem_24610 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h_step_48525⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, iff_of_valuation_lem_34 h1 h_step_48525 (hg g1 hg1).1 (hg g1 hg1).2.1,
    iff_of_valuation_lem_34 h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem alg_hom_le_of_derivation_complex_lem (hF : auxDef_11888) (hE : auxDef_12683) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : aux_sym_9970 D a) (hm : auxDef_1794 K a) (hB : aux_sym_363 D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ aux_sym_9748 (aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ aux_sym_9748 (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', aux_sym_7719⟩ => hd e' aux_sym_7719
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem mem_of_derivation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ aux_sym_10853 D δ a ζ := by
  have hlen : 0 < (aux_sym_1281 D δ a ζ).length := by simp [aux_sym_1281]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [aux_sym_1281]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem eq_of_derivation_complex_lem_17 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => aux_sym_10853 D δ a ζ) (x : C.V) :
    (C.S x).aux_sym_6643 2 = (C.S C.root).aux_sym_6643 2 := by
  have := aux_lem_24610 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← aux_sym_2416 (C.S c) d', ← aux_sym_2416 (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (mem_of_derivation_lem_6 D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), aux_sym_9748 ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply aux_eq_lem_3879 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem aux_ne_zero_lem_887 {γ : Γ} (h0 : γ ≠ 0) (aux_sym_1338 : aux_sym_9748 γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ aux_sym_9748 X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at aux_sym_1338
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem of_derivation_complex_lem {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (aux_sym_5024 : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => aux_sym_5024 _ d _ d' hb he,
        fun hc => aux_sym_5024 _ d' _ d hc (C.symm _ _ he)⟩
  have aux_sym_5102 : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp aux_sym_5102


theorem aux_sym_1628 : auxDef_11732 := by
  intro h_step_35790 h_step_42980 h_step_50165 h_step_41498 h_step_46538 h_step_30786 K F _ _ _ _ _ D a z B C hz ha h_step_43945 hB h_step_20283
  have hCF : CharZero F := aux_lem_24610 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := le_of_derivation_complex_lem C
    (fun x => aux_sym_5675 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z))
    (fun x d => aux_sym_5675 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(h_step_35790 K F D (C.S x) a z 1 hz ha).1,
      (eq_zero_of_valuation_derivation_lem_15 D (C.S x).aux_sym_6643 (C.S x).δ0 a _ (C.S x).aux_sym_4058).1⟩)
    (fun x d => ⟨((h_step_35790 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((h_step_35790 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := iff_of_derivation_complex_lem h_step_30786 a _ C hz' ha e e' h
      have h_step_25078 : ((aux_sym_9748 (aux_sym_5675 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen h_step_25078
      linarith)
    (fun x d h => (alg_hom_le_of_derivation_complex_lem h_step_41498 h_step_46538 a z C hz ha h_step_43945 hB x d h).1)
  obtain ⟨X, h_step_54353, h_step_24895, hX2⟩ := aux_ne_zero_lem_887 (h_step_35790 K F D (C.S x₀) a z 1 hz ha).1
    (eq_zero_of_valuation_derivation_lem_15 D (C.S x₀).aux_sym_6643 (C.S x₀).δ0 a _ (C.S x₀).aux_sym_4058).1
  have h_step_14542 : ∀ x, AuxNs203 (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨h_step_54353, h_step_24895, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨aux_sym_8863, hxm⟩ := exists_of_derivation_complex_lem a (algebraMap K F z) C h_step_20283 ha hB
  obtain ⟨T, h_step_53689⟩ : ∃ T, T = (C.S C.root).aux_sym_6643 2 * X := ⟨_, rfl⟩
  have h_step_21213 : (C.S C.root).aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have aux_sym_4786 : T ≠ 0 := by rw [h_step_53689]; exact mul_ne_zero h_step_21213 h_step_54353
  have h_step_19412 : aux_sym_9748 T = 0 := by rw [h_step_53689]; exact aux_eq_zero_lem_451 ((C.S C.root).aux_sym_4058 2) h_step_24895
  have h_step_17829 : ∀ x, (C.S x).aux_sym_6643 2 * X = T := fun x => by rw [h_step_53689, eq_of_derivation_complex_lem_17 a _ C x]
  have h_step_23456 : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [aux_sym_2416 (C.S x) d, h_step_17829]
  have h_step_48497 : ∀ x, aux_sym_9748 (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (eq_zero_of_valuation_derivation_lem_15 D (C.S x).aux_sym_6643 (C.S x).δ0 a _ (C.S x).aux_sym_4058).2
  have hN : ∀ x d, aux_sym_6360 (max (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      aux_sym_6360 (max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := h_step_42980 K F D (C.S x) a z X hz ha (h_step_14542 x) d
    rw [h_step_17829 x] at this
    exact this
  have h_step_41221 : ∀ x, max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_4786) (le_max_right _ _))
  have h_step_52119 : ∀ x d, max (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_4786) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := le_of_derivation_complex_lem C
    (fun x => max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨h_step_41221 x, aux_eq_zero_lem_1689 (h_step_48497 x) h_step_19412⟩)
    (fun x d => ⟨h_step_52119 x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, h_step_18726, -, hl⟩ := iff_of_derivation_complex_lem h_step_30786 a _ C hz' ha e e' h
      rcases max_choice (aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have aux_sym_8036 : aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [aux_sym_9748] at hneg
        have hne' : aux_sym_261 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => aux_sym_8036 (h_step_18726.mp h0)
        have h_step_25078 : ((aux_sym_9748 (aux_sym_261 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen h_step_25078
        refine lt_of_lt_of_le ?_ (aux_le_lem_1915 hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, h_step_19412] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (alg_hom_le_of_derivation_complex_lem h_step_41498 h_step_46538 a z C hz ha h_step_43945 hB x d h).2
      · rw [hm, h_step_19412])
  have hTop : ∀ x, aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : aux_sym_261 D (C.S x₁).aux_sym_6643 (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (aux_sym_261 D (C.S x₁).aux_sym_6643 (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have h_step_12170 : ∀ x, T < aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) →
          max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T =
            max (aux_sym_261 D (C.S x₁).aux_sym_6643 (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ AuxNs3684 (C.S x) a ∧ ∀ d, aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T =
            aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine h_step_50165 K F D (C.S x) a z X hz ha (h_step_14542 x) (by rw [h_step_17829 x]; exact hlt) (fun d => ?_)
        calc aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (aux_sym_261 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (aux_sym_261 D (C.S x₁).aux_sym_6643 (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have aux_sym_3246 := of_derivation_complex_lem C
        (fun x => T < aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) ∧
          max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T =
            max (aux_sym_261 D (C.S x₁).aux_sym_6643 (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, aux_sym_3246⟩ := h_step_12170 x hP.1 hP.2
          obtain ⟨len, hlen, -, h_step_18726, aux_sym_1338, hl⟩ :=
            iff_of_derivation_complex_lem h_step_30786 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at h_step_18726 aux_sym_1338 hl
          have hed := aux_sym_3246 d
          have h_step_31509 : aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have h_step_15650 : aux_sym_9748 (aux_sym_261 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [aux_sym_1338, hed, h_step_48497 x, neg_zero]
          have hl' : aux_sym_6360 (aux_sym_261 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              aux_sym_6360 (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, h_step_48497 x]; simp
          have hne' : aux_sym_261 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact h_step_31509 (hed ▸ h_step_18726.mp h0)
          have hlt' : T < aux_sym_261 D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            aux_lt_lem_1332 hne' (by
              rw [hl']; exact aux_lt_lem_586 aux_sym_4786 h_step_31509 (by rw [h_step_19412, h_step_48497 x]) hP.1) aux_sym_4786
          have h_step_48836 : aux_sym_6360 (max (aux_sym_261 D (C.S y).aux_sym_6643 (C.S y).δ0 a (algebraMap K F z)) T) =
              aux_sym_6360 (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have h_step_49791 : max (aux_sym_261 D (C.S y).aux_sym_6643 (C.S y).δ0 a (algebraMap K F z)) T =
              max (aux_sym_261 D (C.S x).aux_sym_6643 (C.S x).δ0 a (algebraMap K F z)) T :=
            aux_eq_lem_3879 (h_step_41221 y) (h_step_41221 x) (by rw [h_step_48836, max_eq_left hP.1.le])
              (by rw [aux_eq_zero_lem_1689 (h_step_48497 y) h_step_19412, aux_eq_zero_lem_1689 (h_step_48497 x) h_step_19412])
          refine ⟨?_, h_step_49791.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at h_step_49791
          exact absurd h_step_49791 (ne_of_lt hP.1))
      exact (h_step_12170 aux_sym_8863 (aux_sym_3246 aux_sym_8863).1 (aux_sym_3246 aux_sym_8863).2).1 hxm
  refine ⟨⟨aux_sym_8863, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨h_step_14542 x₀, hX2.symm, by rw [h_step_17829 x₀]; exact (hTop x₀).1,
      fun d => by rw [h_step_23456 x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨h_step_14542 x, hx, by rw [h_step_17829 x]; exact (hTop x).1, fun d => by rw [h_step_23456 x d]; exact (hTop x).2 d⟩

end AuxNs2407

theorem AuxNs2407 : auxDef_11732 := by
  exact AuxNs2407.aux_sym_1628

end aux_sym_5167.aux_sym_4461
