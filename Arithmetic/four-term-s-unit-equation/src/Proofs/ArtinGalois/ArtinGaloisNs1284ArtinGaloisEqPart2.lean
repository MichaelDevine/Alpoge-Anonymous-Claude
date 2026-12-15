import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField


namespace ArtinGaloisNs2728

theorem artin_galois_eq_lem_8496 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ')
    (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') : γ = γ' := by
  unfold matrixLinearDef_900 at hl
  unfold IsPolynomialRingsIffPred48 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem artin_galois_le_lem_2218 {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem artin_galois_prop_lem_1500 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem artin_galois_ne_zero_lem_304 {X : Γ} (hX : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0) :
    X ^ 2 ≠ 0 ∧ IsPolynomialRingsIffPred48 (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      IsPolynomialRingsIffPred48 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold IsPolynomialRingsIffPred48
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at h_le_hyp_14208
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem artin_galois_prop_lem_254 (hT : IsWittSubspaceEqPred) (hE : IsWittSubspaceIffPred4) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (X : Γ) (hX : X ≠ 0) (h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    IsCoreArithmeticExistsPred278 D (C.S x').polynomial_rings_lt_lem_158 (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := artin_galois_ne_zero_lem_304 hX h_le_hyp_14208
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have h_step_hyp_20044 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_hyp_20044
    exact hsq.1 h_step_hyp_20044.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : IsCoreArithmeticExistsPred278 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have prop_fld_1140 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← prop_fld_1140, h2]
    apply artin_galois_eq_lem_8496 (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, h_step_hyp_20044, hsq.2]
      simp
    · rw [ho, h_step_hyp_20044, hsq.2]
      simp
  obtain ⟨h_step_hyp_11710, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨matrixLinearDef_936, -, h3, -⟩ := (hE K F D (C.S x').polynomial_rings_lt_lem_158 (C.S x').polynomial_rings_lt_lem_158 (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply artin_galois_eq_lem_8496 h_step_hyp_11710 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').prop_fld_810, hsq.2]

theorem artin_galois_iff_lem_758 (hE : IsWittSubspaceIffPred4) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    CombinatoricsGraphNs72 D ((C.S x).w d) ((C.S x).δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ↔
      CombinatoricsGraphNs72 D ((C.S x').w d') ((C.S x').δ d') (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem artin_galois_exists_lem_256 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (htop : Top S a (algebraMap K F z) X) :
    CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X ∨ ∃ i, IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem artin_galois_eq_lem_9214 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply artin_galois_eq_lem_8496
  · exact (Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem
  · exact (Valuation.ne_zero_iff _).mpr coeff_ne_zero_of_val_lem
  · exact S.size d 2
  · rw [S.prop_fld_810, h2, S.const d 2]

theorem artin_galois_prop_lem_1728 (hC : Choice) (hT : IsWittSubspaceEqPred) (hO : IdealPrimeStruct48) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s))) :
    IsCoreArithmeticExistsPred4 D S.polynomial_rings_lt_lem_158 S.δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_9214 S d]; exact h2
  have hex : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    by_contra hno
    have hout : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ h2 S.matrix_linear_eq_lem_1908 hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem artin_galois_eq_lem_9270 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3) (d : S.Dir)
    (h : IsCoreArithmeticExistsPred4 D (S.w d) (S.δ d) (lin_indep_exists_lem (algebraMap K F z) i a) X) :
    IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have core_arithmetic_exists_lem_718 : S.w d 2 < 1 := by
    have e : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
      apply artin_galois_eq_lem_8496 ((S.w d).ne_zero_iff.2 h_ne_zero_hyp_556) (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 h_ne_zero_hyp_556) (S.size d 2)
      rw [S.prop_fld_810]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) core_arithmetic_exists_lem_718 (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem artin_galois_eq_lem_4818 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    matrixLinearDef_900 (γ * η) = matrixLinearDef_900 γ + matrixLinearDef_900 η ∧ IsPolynomialRingsIffPred48 (γ * η) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem artin_galois_eq_lem_3574 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 (γ ^ n) = n * IsPolynomialRingsIffPred48 γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (artin_galois_eq_lem_4818 (pow_ne_zero n hγ) hγ).1,
      (artin_galois_eq_lem_4818 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem artin_galois_eq_lem_9910 {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : IsPolynomialRingsIffPred48 η = -IsPolynomialRingsIffPred48 γ)
    (hl : matrixLinearDef_900 η = matrixLinearDef_900 γ - len * IsPolynomialRingsIffPred48 γ) (hγ : IsPolynomialRingsIffPred48 γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine artin_galois_eq_lem_8496 (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem artin_galois_eq_lem_9572 {h_mem_hyp_2934 h_step_hyp_49720 h_norm_le_hyp_56 h_norm_le_hyp_86 : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : h_mem_hyp_2934 = 0 ↔ h_norm_le_hyp_56 = 0) (h_le_hyp_1830 : IsPolynomialRingsIffPred48 h_norm_le_hyp_56 = -IsPolynomialRingsIffPred48 h_mem_hyp_2934) (val_fld_1682 : matrixLinearDef_900 h_norm_le_hyp_56 = matrixLinearDef_900 h_mem_hyp_2934 - len * IsPolynomialRingsIffPred48 h_mem_hyp_2934)
    (h2 : h_step_hyp_49720 = 0 ↔ h_norm_le_hyp_86 = 0) (h_step_hyp_43854 : IsPolynomialRingsIffPred48 h_norm_le_hyp_86 = -IsPolynomialRingsIffPred48 h_step_hyp_49720) (polynomial_rings_mem_of_mvpoly_poly_lem_170 : matrixLinearDef_900 h_norm_le_hyp_86 = matrixLinearDef_900 h_step_hyp_49720 - len * IsPolynomialRingsIffPred48 h_step_hyp_49720)
    (h : h_mem_hyp_2934 = h_step_hyp_49720 ^ n) : h_norm_le_hyp_56 = h_norm_le_hyp_86 ^ n := by
  by_cases hz : h_step_hyp_49720 = 0
  · have e : h_mem_hyp_2934 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have h_step_hyp_33804 : h_norm_le_hyp_86 ≠ 0 := fun e => hz (h2.2 e)
    have h_coeff_hyp_50 : h_mem_hyp_2934 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have h_le_hyp_6070 : h_norm_le_hyp_56 ≠ 0 := fun e => h_coeff_hyp_50 (h1.2 e)
    obtain ⟨a1, a2⟩ := artin_galois_eq_lem_3574 hz n
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_eq_lem_3574 h_step_hyp_33804 n
    refine artin_galois_eq_lem_8496 h_le_hyp_6070 (pow_ne_zero _ h_step_hyp_33804) ?_ ?_
    · rw [val_fld_1682, mvpoly_poly_eq_lem_1986, polynomial_rings_mem_of_mvpoly_poly_lem_170, h, a1, a2]; push_cast; ring
    · rw [h_le_hyp_1830, polynomial_rings_eq_lem_4406, h_step_hyp_43854, h, a2]; ring

theorem artin_galois_mem_lem_44 {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ IsPolynomialRingsLePred30 N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem artin_galois_mem_lem_1362 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ IsPolynomialRingsLePred30 20 L) :
    g ∈ IsPolynomialRingsLePred30 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem artin_galois_mem_lem_236 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    coreArithmeticDef_576 D δ (lin_indep_exists_lem ζ i a) ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  unfold complex_analytic_eq_lem_98
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [coreArithmeticDef_182]

theorem artin_galois_lt_lem_386 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    refine artin_galois_eq_lem_8496 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem)
      (S.size d 2) ?_
    rw [S.prop_fld_810 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem artin_galois_prop_lem_1674 (hC : Choice) (hE : IsWittSubspaceIffPred4) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : Full D ((C.S x).w d) ((C.S x).δ d) (lin_indep_exists_lem (algebraMap K F z) i a) X) :
    Full D ((C.S x').w d') ((C.S x').δ d') (lin_indep_exists_lem (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, matrix_linear_mem_of_ideal_lem_42⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have abs_exists_lem_488 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0 := htop.1.2.1
  have h_lt_hyp_234 := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at abs_exists_lem_488 h_lt_hyp_234 ⊢
  have hR : ∀ g ∈ sum_eq_lem_2612 D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ IsPolynomialRingsIffPred48 ((C.S x').w d' g) = -IsPolynomialRingsIffPred48 ((C.S x).w d g) ∧
        matrixLinearDef_900 ((C.S x').w d' g) = matrixLinearDef_900 ((C.S x).w d g) - len * IsPolynomialRingsIffPred48 ((C.S x).w d g) := by
    intro g hg
    have hm := matrix_linear_mem_of_ideal_lem_42 g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have h_step_hyp_51080 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (matrix_linear_mem_of_ideal_lem_42 g hg).2.2)
  have h_card_hyp_78 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (artin_galois_lt_lem_386 (C.S x) d) ((C.S x).ap d) hz' ha
  have h_le_hyp_13494 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (artin_galois_lt_lem_386 (C.S x') d') h_lt_hyp_234 hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : CombinatoricsGraphNs72 D ((C.S x').w d') ((C.S x).δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) :=
    ((h_step_hyp_51080.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (h_card_hyp_78 (i, s)).2 hr
  obtain ⟨h_step_hyp_8388, h_le_hyp_3954, -⟩ := (h_le_hyp_13494 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, h_mem_hyp_984⟩ := h_step_hyp_51080.1 _ (Or.inl rfl)
  have hX2 : IsPolynomialRingsIffPred48 (X ^ 2) = 0 := by rw [(artin_galois_eq_lem_3574 hX 2).2, h_le_hyp_14208]; simp
  have h_step_hyp_20044 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have h_eq_hyp_8980 : (C.S x').w d' g = (C.S x).w d g :=
    artin_galois_eq_lem_9910 (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [h_step_hyp_20044]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change IsCoreArithmeticLtPred20 D _ _ (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← h_step_hyp_8388, h_mem_hyp_984, h_eq_hyp_8980, h_step_hyp_20044]
  · change IsCoreArithmeticLePred184 D _ _ (complex_analytic_eq_lem_4 a (algebraMap K F z) (i, s)) ≤ _
    rw [← h_le_hyp_3954]
    exact abs_exists_lem_488
  · rcases hnb with hnb | hnb
    · left
      have hq := (h_step_hyp_51080.2 (i, false)).2.2
      have hs : complex_analytic_eq_lem_4 a (algebraMap K F z) (i, false) = lin_indep_exists_lem (algebraMap K F z) i a := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, h_step_hyp_50370⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, h_finrank_eq_hyp_16⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (artin_galois_mem_lem_1362 hg1)
      have h2 := hR g2 (artin_galois_mem_lem_1362 hg2)
      rw [h_step_hyp_50370, h_finrank_eq_hyp_16]
      exact artin_galois_eq_lem_9572 (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : coreArithmeticDef_576 D ((C.S x).δ d) (lin_indep_exists_lem (algebraMap K F z) i a) ∈
          sum_eq_lem_2612 D ((C.S x).δ d) a (algebraMap K F z) :=
        artin_galois_mem_lem_44 (by norm_num) (artin_galois_mem_lem_236 D _ a _ i)
      rw [artin_galois_eq_lem_9910 (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact h_le_hyp_14208)]
      exact hnb

theorem artin_galois_eq_lem_9566 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold matrixLinearDef_900
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem artin_galois_eq_lem_2522 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    IsPolynomialRingsIffPred48 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem artin_galois_ne_zero_lem_352 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, artin_galois_eq_lem_9566, artin_galois_eq_lem_2522]
  exact ⟨rfl, neg_zero⟩

theorem artin_galois_eq_lem_6358 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, artin_galois_eq_lem_9566, artin_galois_eq_lem_9566, artin_galois_eq_lem_9566,
    artin_galois_eq_lem_2522, artin_galois_eq_lem_2522, artin_galois_eq_lem_2522]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem artin_galois_eq_lem_8052 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, artin_galois_eq_lem_9566, artin_galois_eq_lem_9566, artin_galois_eq_lem_9566,
    artin_galois_eq_lem_2522, artin_galois_eq_lem_2522, artin_galois_eq_lem_2522]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem artin_galois_eq_lem_6070 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x ∧ IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact artin_galois_ne_zero_lem_352
  | succ n ih =>
    rw [pow_succ, (artin_galois_eq_lem_6358 (pow_ne_zero _ hx) hx).1,
      (artin_galois_eq_lem_6358 (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem artin_galois_ne_zero_lem_464 {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [artin_galois_eq_lem_9566, artin_galois_eq_lem_9566]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem artin_galois_eq_lem_8936 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have h_dvd_hyp_98 : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h_dvd_hyp_98
    exact zero_ne_one h_dvd_hyp_98
  have hp := artin_galois_eq_lem_6070 h0 8
  rw [h_dvd_hyp_98, artin_galois_ne_zero_lem_352.1, artin_galois_ne_zero_lem_352.2] at hp
  apply artin_galois_eq_lem_8496 h0 one_ne_zero
  · rw [artin_galois_ne_zero_lem_352.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [artin_galois_ne_zero_lem_352.2]
    have := hp.2
    push_cast at this
    omega

theorem artin_galois_iff_lem_566 {x y x' y' : Γ} (hx : matrixLinearDef_900 x = matrixLinearDef_900 x' ∧ (x = 0 ↔ x' = 0))
    (hy : matrixLinearDef_900 y = matrixLinearDef_900 y' ∧ (y = 0 ↔ y' = 0)) :
    matrixLinearDef_900 (max x y) = matrixLinearDef_900 (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h_deriv_hyp_28) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := artin_galois_ne_zero_lem_464 h0 h
    have := artin_galois_ne_zero_lem_464 h_eq_hyp_8490 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := artin_galois_ne_zero_lem_464 h1 h
    have := artin_galois_ne_zero_lem_464 h_deriv_hyp_28 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem artin_galois_iff_lem_818 {x y x' y' : Γ} (hx : matrixLinearDef_900 x = matrixLinearDef_900 x' ∧ (x = 0 ↔ x' = 0))
    (hy : matrixLinearDef_900 y = matrixLinearDef_900 y' ∧ (y = 0 ↔ y' = 0)) :
    matrixLinearDef_900 (min x y) = matrixLinearDef_900 (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := artin_galois_ne_zero_lem_464 h0 h
    have := artin_galois_ne_zero_lem_464 h_eq_hyp_8490 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := artin_galois_ne_zero_lem_464 h1 h
    have := artin_galois_ne_zero_lem_464 h_deriv_hyp_28 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem artin_galois_iff_lem_854 {x y x' y' : Γ} (hx : matrixLinearDef_900 x = matrixLinearDef_900 x' ∧ (x = 0 ↔ x' = 0))
    (hy : matrixLinearDef_900 y = matrixLinearDef_900 y' ∧ (y = 0 ↔ y' = 0)) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_deriv_hyp_28 h_eq_hyp_8490)⟩
  rw [(artin_galois_eq_lem_6358 h0 h1).1, (artin_galois_eq_lem_6358 h_deriv_hyp_28 h_eq_hyp_8490).1, hx.1, hy.1]

theorem artin_galois_iff_lem_604 {x y x' y' : Γ} (hx : matrixLinearDef_900 x = matrixLinearDef_900 x' ∧ (x = 0 ↔ x' = 0))
    (hy : matrixLinearDef_900 y = matrixLinearDef_900 y' ∧ (y = 0 ↔ y' = 0)) :
    matrixLinearDef_900 (x / y) = matrixLinearDef_900 (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_deriv_hyp_28 h_eq_hyp_8490)⟩
  rw [(artin_galois_eq_lem_8052 h0 h1).1, (artin_galois_eq_lem_8052 h_deriv_hyp_28 h_eq_hyp_8490).1, hx.1, hy.1]

theorem artin_galois_iff_lem_756 {x x' : Γ} (hx : matrixLinearDef_900 x = matrixLinearDef_900 x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    matrixLinearDef_900 (x ^ n) = matrixLinearDef_900 (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact artin_galois_iff_lem_854 ih hx

theorem artin_galois_iff_lem_410 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, matrixLinearDef_900 (f i) = matrixLinearDef_900 (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    matrixLinearDef_900 (s.sup f) = matrixLinearDef_900 (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact artin_galois_iff_lem_566 (h i) ih

theorem artin_galois_iff_lem_560 {F : Type} [Field F] (v v' : Valuation F Γ)
    (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g)) (b : Fin 4 → F) :
    matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 v b) = matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 v' b) ∧ (matrix_linear_eq_of_mvpoly_poly_lem_4 v b = 0 ↔ matrix_linear_eq_of_mvpoly_poly_lem_4 v' b = 0) := by
  have hg : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨core_arithmetic_eq_lem_15176 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 norm_le_lem
  exact artin_galois_iff_lem_604 (artin_galois_iff_lem_818 (artin_galois_iff_lem_566 (hg _) (hg _))
    (artin_galois_iff_lem_566 (hg _) (hg _))) (artin_galois_iff_lem_410 _ _ _ fun i => hg (b i))

theorem artin_galois_iff_lem_310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g)) (b : Fin 4 → F) :
    matrixLinearDef_900 (tensor_liouville_eq_lem D v b) = matrixLinearDef_900 (tensor_liouville_eq_lem D v' b) ∧ (tensor_liouville_eq_lem D v b = 0 ↔ tensor_liouville_eq_lem D v' b = 0) := by
  have hg : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨core_arithmetic_eq_lem_15176 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold tensor_liouville_eq_lem norm_le_lem
  exact artin_galois_iff_lem_604 (artin_galois_iff_lem_410 _ _ _ fun q => hg _)
    (artin_galois_iff_lem_756 (artin_galois_iff_lem_410 _ _ _ fun i => hg (b i)) 2)

theorem artin_galois_ne_zero_lem_862 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : norm_le_lem v b ≠ 0 := by
  unfold norm_le_lem
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem artin_galois_ne_zero_lem_40 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : matrix_linear_eq_of_mvpoly_poly_lem_4 v b ≠ 0 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine div_ne_zero ?_ (artin_galois_ne_zero_lem_862 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem artin_galois_ne_zero_lem_558 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : Arithmetic2.ArtinGaloisNs1284.CoreArithmeticOneNs D a) : tensor_liouville_eq_lem D v a ≠ 0 := by
  unfold tensor_liouville_eq_lem
  refine div_ne_zero ?_ (pow_ne_zero _ (artin_galois_ne_zero_lem_862 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.core_arithmetic_exists_lem_1016 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem artin_galois_eq_lem_4778 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : tensor_liouville_eq_lem D v b = tensor_liouville_eq_lem D v a := by
  have matrix_linear_eq_lem_8968 : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D b i j) = v (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) := by
    intro i j
    have h : mvpoly_poly_coeff_ne_zero_lem D b i j = algebraMap K F (c i) * algebraMap K F (c j) * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : norm_le_lem v b = norm_le_lem v a := by
    unfold norm_le_lem
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) ≤ _
    rw [matrix_linear_eq_lem_8968]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≤ _
    have h1 : v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) = v (mvpoly_poly_coeff_ne_zero_lem D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [matrix_linear_eq_lem_8968, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem artin_galois_exists_lem_852 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, lin_indep_exists_lem (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [lin_indep_exists_lem]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]

theorem artin_galois_eq_lem_7380 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : tensor_liouville_eq_lem D v (lin_indep_exists_lem (algebraMap K F z) i a) = tensor_liouville_eq_lem D v a := by
  have core_arithmetic_eq_lem_15176 : v (algebraMap K F z) = 1 :=
    artin_galois_eq_lem_8936 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := artin_galois_exists_lem_852 a z i
  refine artin_galois_eq_lem_4778 D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact core_arithmetic_eq_lem_15176

theorem artin_galois_ne_zero_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, lin_indep_exists_lem (algebraMap K F z) i a j ≠ 0 := by
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := artin_galois_exists_lem_852 a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr h_step_hyp_21172

theorem artin_galois_mem_lem_1380 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ IsPolynomialRingsLePred30 20 L) :
    g ∈ IsPolynomialRingsLePred30 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem artin_galois_eq_lem_7606 {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, matrixLinearDef_900 (v' g) = matrixLinearDef_900 (v g) - len * IsPolynomialRingsIffPred48 (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    matrixLinearDef_900 (f v') = matrixLinearDef_900 (f v) - len * IsPolynomialRingsIffPred48 (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem artin_galois_eq_lem_9286 (hE : IsWittSubspaceIffPred4) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => sum_eq_lem_2612 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x').polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (C.S x').polynomial_rings_lt_lem_158 a) =
        matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 a) -
          len * IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D ((C.S x).w d) a) ∧
      matrixLinearDef_900 (sumDef_20 D (C.S x').polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a)) =
        matrixLinearDef_900 (sumDef_20 D (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a)) -
          len * IsPolynomialRingsIffPred48 (sumDef_20 D ((C.S x).w d) (lin_indep_exists_lem (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, h_step_hyp_6826⟩ := C.edge _ _ he
  have hT : ∀ g ∈ Arithmetic2.ArtinGaloisNs1284.sum_eq_lem_2612 D ((C.S x).δ d) a (algebraMap K F z),
      IsPolynomialRingsIffPred48 ((C.S x').w d' g) = -IsPolynomialRingsIffPred48 ((C.S x).w d g) ∧
        matrixLinearDef_900 ((C.S x').w d' g) = matrixLinearDef_900 ((C.S x).w d g) - len * IsPolynomialRingsIffPred48 ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := h_step_hyp_6826
  obtain ⟨val_fld_2826, val_fld_1674⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ Arithmetic2.ArtinGaloisNs1284.sum_eq_lem_2612 D ((C.S x).δ d) a (algebraMap K F z),
      matrixLinearDef_900 ((C.S x').w d' g) = matrixLinearDef_900 ((C.S x).w d g) - len * IsPolynomialRingsIffPred48 ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := artin_galois_eq_lem_7606 _ _ _ len hT' (fun v => tensor_liouville_eq_lem D v a)
    (val_fld_2826 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := val_fld_1674 (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have mvpoly_poly_supp_mem_lem_114 := artin_galois_eq_lem_7606 _ _ _ len hT' (fun v => matrix_linear_eq_of_mvpoly_poly_lem_4 v (lin_indep_exists_lem (algebraMap K F z) i a))
    ⟨g, artin_galois_mem_lem_1380 _ hg, h1, h2⟩
  have hb := artin_galois_ne_zero_lem_262 a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, matrix_linear_eq_of_mvpoly_poly_lem_4 v (lin_indep_exists_lem (algebraMap K F z) i a) ≠ 0 :=
    fun v => artin_galois_ne_zero_lem_40 v _ hb
  have he0 : ∀ v : Valuation F Γ, tensor_liouville_eq_lem D v a ≠ 0 := fun v => artin_galois_ne_zero_lem_558 D v a ha
  have log_height_finrank_log_le_lem_8 : ∀ (y : C.V) (e : (C.S y).Dir),
      matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S y).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a)) =
               matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S y).w e) (lin_indep_exists_lem (algebraMap K F z) i a)) ∧
        matrixLinearDef_900 (tensor_liouville_eq_lem D (C.S y).polynomial_rings_lt_lem_158 a) = matrixLinearDef_900 (tensor_liouville_eq_lem D ((C.S y).w e) a) := fun y e =>
    ⟨(artin_galois_iff_lem_560 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (artin_galois_iff_lem_310 D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := log_height_finrank_log_le_lem_8 x d
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := log_height_finrank_log_le_lem_8 x' d'
  unfold sumDef_20
  rw [artin_galois_eq_lem_7380 D _ a z hz i, artin_galois_eq_lem_7380 D _ a z hz i,
    artin_galois_eq_lem_7380 D _ a z hz i]
  rw [(artin_galois_eq_lem_6358 (hs0 _) (he0 _)).1, (artin_galois_eq_lem_6358 (hs0 _) (he0 _)).1,
    (artin_galois_eq_lem_6358 (hs0 _) (he0 _)).2, (artin_galois_eq_lem_8052 (he0 _) (hs0 _)).1,
    (artin_galois_eq_lem_8052 (he0 _) (hs0 _)).1, (artin_galois_eq_lem_8052 (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem artin_galois_eq_zero_lem_896 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  unfold IsPolynomialRingsIffPred48
  simp

theorem artin_galois_eq_zero_lem_1004 (x : Γ) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  by_cases hx : x = 0
  · subst hx
    simp [artin_galois_eq_zero_lem_896]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold IsPolynomialRingsIffPred48
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem artin_galois_eq_zero_lem_772 (x y : Γ) : IsPolynomialRingsIffPred48 (x * y) = 0 ∨ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [artin_galois_eq_zero_lem_896]
  by_cases hy : y = 0
  · left
    subst hy
    simp [artin_galois_eq_zero_lem_896]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem abs_eq_zero_lem_186 (x y : Γ) : IsPolynomialRingsIffPred48 (x / y) = 0 ∨ IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  rw [div_eq_mul_inv]
  rcases artin_galois_eq_zero_lem_772 x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, artin_galois_eq_zero_lem_1004]
    ring

theorem abs_lt_lem_290 (x y : Γ) : IsPolynomialRingsIffPred48 (max x y) = IsPolynomialRingsIffPred48 x ∨ IsPolynomialRingsIffPred48 (max x y) = IsPolynomialRingsIffPred48 y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem abs_eq_zero_lem_234 (x y : Γ) : IsPolynomialRingsIffPred48 (min x y) = IsPolynomialRingsIffPred48 x ∨ IsPolynomialRingsIffPred48 (min x y) = IsPolynomialRingsIffPred48 y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem artin_galois_eq_zero_lem_892 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) : IsPolynomialRingsIffPred48 (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem artin_galois_eq_lem_6242 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [h_dvd_hyp_98] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [h_dvd_hyp_98] at this
    exact absurd this (lt_irrefl 1)

theorem artin_galois_exists_lem_746 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, lin_indep_exists_lem ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [lin_indep_exists_lem], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem artin_galois_eq_lem_8518 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    norm_le_lem w b = norm_le_lem w a ∧ tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have matrix_linear_eq_lem_8968 : ∀ p q, w (mvpoly_poly_coeff_ne_zero_lem D b p q) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ p) (σ q)) := by
    intro p q
    have : mvpoly_poly_coeff_ne_zero_lem D b p q = c p * c q * mvpoly_poly_coeff_ne_zero_lem D a (σ p) (σ q) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : norm_le_lem w b = norm_le_lem w a := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (matrix_linear_eq_lem_8968 q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [matrix_linear_eq_lem_8968] using this

theorem artin_galois_eq_lem_9792 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : matrix_linear_eq_of_mvpoly_poly_lem_4 w b = min (IsCoreArithmeticEqPred w b) (IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b)) := by
  have hn : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b :=
    (artin_galois_eq_lem_8518 D w b (core_arithmetic_prop_lem_170 b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [core_arithmetic_prop_lem_170, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / norm_le_lem w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 IsCoreArithmeticEqPred
  rw [hn]
  simpa [core_arithmetic_prop_lem_170] using hmono.map_min

theorem artin_galois_le_lem_640 (hF : IsWittSubspaceLePred176) (hN : IsWittSubspaceNeZeroPred48) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (hm : IsArtinGaloisNePred2 K a)
    (hb : ArtinGaloisStruct12 D a ⊆ B) (d : S.Dir)
    (hd : S.WittSubspaceNs64 B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.PolynomialRingsNs84 (sum_eq_lem_2612 D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (S.w d) a) ∧
      0 ≤ IsPolynomialRingsIffPred48 (sumDef_20 D (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a)) := by
  have h_step_hyp_20354 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := artin_galois_eq_lem_6242 _ _ h_step_hyp_20354
  have h_step_hyp_21540 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, sumDef_588, hc⟩ := artin_galois_exists_lem_746 (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, h_step_hyp_21540⟩
  have h_step_hyp_4030 := artin_galois_eq_lem_8518 D (S.w d) a _ σ c sumDef_588 hc'
  have key : IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a)) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D (S.w d) a) := by
    rcases hd with h_supp_mem_hyp_54 | ⟨n, hn, IsTensorLiouvillePropPred10⟩
    · have h := (hF K F D S a z 1 hz ha d B hb h_supp_mem_hyp_54).2.2
      have haj : ∀ j, IsPolynomialRingsIffPred48 (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have h_step_hyp_20038 : ∀ j, IsPolynomialRingsIffPred48 (S.w d (lin_indep_exists_lem (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [sumDef_588 j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) a) = 0 := artin_galois_eq_zero_lem_892 _ haj
      have h_lt_hyp_1712 : IsPolynomialRingsIffPred48 (norm_le_lem (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases artin_galois_eq_zero_lem_772 (norm_le_lem (S.w d) a) (norm_le_lem (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold matrix_linear_eq_of_mvpoly_poly_lem_4
        rw [h_step_hyp_4030.1]
        have hm : IsPolynomialRingsIffPred48 (min (max (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 0))
            (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 1))) (max (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 2))
            (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 3)))) = 0 := by
          rcases abs_eq_zero_lem_234 (max (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 0))
            (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 1))) (max (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 2))
            (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases abs_lt_lem_290 (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 0))
              (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact h_step_hyp_20038 _
          · rcases abs_lt_lem_290 (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 2))
              (S.w d (lin_indep_exists_lem (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact h_step_hyp_20038 _
        rcases abs_eq_zero_lem_186 _ (norm_le_lem (S.w d) a) with h1 | h1 <;> omega
      · unfold tensor_liouville_eq_lem
        have hs : IsPolynomialRingsIffPred48 (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) = 0 :=
          artin_galois_eq_zero_lem_892 _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases abs_eq_zero_lem_186
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
          (norm_le_lem (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn IsTensorLiouvillePropPred10
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [complex_analytic_eq_lem_4, fourCycleEndpoints] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [artin_galois_eq_lem_9792 D]
      rcases abs_eq_zero_lem_234 (IsCoreArithmeticEqPred (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a))
        (IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (lin_indep_exists_lem (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold sumDef_20
  rw [h_step_hyp_4030.2]
  constructor
  · rcases artin_galois_eq_zero_lem_772 (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a)) (tensor_liouville_eq_lem D (S.w d) a)
      with h | h <;> omega
  · rcases abs_eq_zero_lem_186 (tensor_liouville_eq_lem D (S.w d) a) (matrix_linear_eq_of_mvpoly_poly_lem_4 (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a))
      with h | h <;> omega

theorem artin_galois_eq_lem_7974 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      IsPolynomialRingsIffPred48 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold matrixLinearDef_900 IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem artin_galois_eq_lem_7206 {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem artin_galois_iff_lem_820 {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem artin_galois_iff_lem_856 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  obtain ⟨m, rfl⟩ := artin_galois_eq_lem_7206 h
  obtain ⟨m', rfl⟩ := artin_galois_eq_lem_7206 h'
  rw [(artin_galois_eq_lem_7974 m).1, (artin_galois_eq_lem_7974 m').1, (artin_galois_eq_lem_7974 m).2,
    (artin_galois_eq_lem_7974 m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem artin_galois_le_lem_3146 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  rcases (artin_galois_iff_lem_856 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem artin_galois_eq_lem_9562 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨m, rfl⟩ := artin_galois_eq_lem_7206 h
  obtain ⟨m', rfl⟩ := artin_galois_eq_lem_7206 h'
  rw [← WithZero.coe_mul, (artin_galois_eq_lem_7974 _).1, (artin_galois_eq_lem_7974 _).2,
    (artin_galois_eq_lem_7974 m).1, (artin_galois_eq_lem_7974 m).2, (artin_galois_eq_lem_7974 m').1,
    (artin_galois_eq_lem_7974 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem artin_galois_eq_lem_9476 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ / γ') = matrixLinearDef_900 γ - matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 (γ / γ') = IsPolynomialRingsIffPred48 γ - IsPolynomialRingsIffPred48 γ' := by
  obtain ⟨m, rfl⟩ := artin_galois_eq_lem_7206 h
  obtain ⟨m', rfl⟩ := artin_galois_eq_lem_7206 h'
  rw [← WithZero.coe_div, (artin_galois_eq_lem_7974 _).1, (artin_galois_eq_lem_7974 _).2,
    (artin_galois_eq_lem_7974 m).1, (artin_galois_eq_lem_7974 m).2, (artin_galois_eq_lem_7974 m').1,
    (artin_galois_eq_lem_7974 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem artin_galois_eq_lem_3266 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (max x y) = max (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (artin_galois_le_lem_3146 hx hy h)]
  · rw [max_eq_left h, max_eq_left (artin_galois_le_lem_3146 hy hx h)]

theorem artin_galois_eq_lem_3186 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (min x y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (artin_galois_le_lem_3146 hx hy h)]
  · rw [min_eq_right h, min_eq_right (artin_galois_le_lem_3146 hy hx h)]

theorem artin_galois_ne_zero_lem_808 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ matrixLinearDef_900 (max x y) = matrixLinearDef_900 (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, core_arithmetic_eq_lem_23628⟩ := hy
  refine ⟨artin_galois_iff_lem_820 h1 (le_max_left _ _), artin_galois_iff_lem_820 h2 (le_max_left _ _), ?_⟩
  rw [artin_galois_eq_lem_3266 h1 h4, artin_galois_eq_lem_3266 h2 h5, h3, core_arithmetic_eq_lem_23628]

theorem artin_galois_ne_zero_lem_194 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ matrixLinearDef_900 (min x y) = matrixLinearDef_900 (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, core_arithmetic_eq_lem_23628⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [artin_galois_eq_lem_3186 h1 h4, artin_galois_eq_lem_3186 h2 h5, h3, core_arithmetic_eq_lem_23628]

theorem artin_galois_ne_zero_lem_706 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ matrixLinearDef_900 (x / y) = matrixLinearDef_900 (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, core_arithmetic_eq_lem_23628⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(artin_galois_eq_lem_9476 h1 h4).1, (artin_galois_eq_lem_9476 h2 h5).1, h3, core_arithmetic_eq_lem_23628]

theorem artin_galois_ne_zero_lem_722 {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ matrixLinearDef_900 x = matrixLinearDef_900 x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ matrixLinearDef_900 (x ^ 2) = matrixLinearDef_900 (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (artin_galois_eq_lem_9562 h1 h1).1, (artin_galois_eq_lem_9562 h2 h2).1, h3]

theorem artin_galois_ne_zero_lem_700 {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, matrixLinearDef_900 (u g) = matrixLinearDef_900 (v g)) (q0 : ι) (h0 : q0 ∈ s) (polynomial_rings_eq_lem_1442 : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      matrixLinearDef_900 (s.sup fun q => u (f q)) = matrixLinearDef_900 (s.sup fun q => v (f q)) := by
  have coeff_ne_zero_of_val_lem : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_eq_lem_774, e1⟩ := Finset.exists_mem_eq_sup s coeff_ne_zero_of_val_lem fun q => u (f q)
  obtain ⟨core_arithmetic_exists_lem_182, norm_le_lem_540, e2⟩ := Finset.exists_mem_eq_sup s coeff_ne_zero_of_val_lem fun q => v (f q)
  have a1 : v (f witt_subspace_eq_lem_336) ≤ v (f core_arithmetic_exists_lem_182) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) polynomial_rings_eq_lem_774
  have a2 : u (f core_arithmetic_exists_lem_182) ≤ u (f witt_subspace_eq_lem_336) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) norm_le_lem_540
  have a3 : u (f q0) ≤ u (f witt_subspace_eq_lem_336) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have polynomial_rings_le_lem_1128 : v (f q0) ≤ v (f core_arithmetic_exists_lem_182) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f witt_subspace_eq_lem_336) ≠ 0 := artin_galois_iff_lem_820 ((u.ne_zero_iff).2 polynomial_rings_eq_lem_1442) a3
  have polynomial_rings_not_lem_24 : v (f core_arithmetic_exists_lem_182) ≠ 0 := artin_galois_iff_lem_820 ((v.ne_zero_iff).2 polynomial_rings_eq_lem_1442) polynomial_rings_le_lem_1128
  have h_le_hyp_5534 : v (f witt_subspace_eq_lem_336) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have h_step_hyp_49700 : u (f core_arithmetic_exists_lem_182) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 polynomial_rings_not_lem_24)
  rw [e1, e2]
  refine ⟨n1, polynomial_rings_not_lem_24, le_antisymm ?_ ?_⟩
  · rw [hs]; exact artin_galois_le_lem_3146 h_le_hyp_5534 polynomial_rings_not_lem_24 a1
  · rw [← hs]; exact artin_galois_le_lem_3146 h_step_hyp_49700 n1 a2

theorem artin_galois_eq_zero_lem_964 {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (core_arithmetic_eq_lem_15176 : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0) (coeff_ne_zero_of_val_lem : s.Nonempty) :
    IsPolynomialRingsIffPred48 (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨witt_subspace_eq_lem_336, -, e1⟩ := Finset.exists_mem_eq_sup s coeff_ne_zero_of_val_lem fun q => v (f q)
  rw [e1]
  exact core_arithmetic_eq_lem_15176 _

theorem artin_galois_eq_zero_lem_796 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) :
    IsPolynomialRingsIffPred48 (max x y) = 0 ∧ IsPolynomialRingsIffPred48 (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem artin_galois_ne_zero_lem_242 {x y : Γ} (hx : x ≠ 0 ∧ IsPolynomialRingsIffPred48 x = 0) (hy : y ≠ 0 ∧ IsPolynomialRingsIffPred48 y = 0) :
    x / y ≠ 0 ∧ IsPolynomialRingsIffPred48 (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(artin_galois_eq_lem_9476 hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem artin_galois_ne_zero_lem_202 {x : Γ} (hx : x ≠ 0 ∧ IsPolynomialRingsIffPred48 x = 0) : x ^ 2 ≠ 0 ∧ IsPolynomialRingsIffPred48 (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (artin_galois_eq_lem_9562 hx.1 hx.1).2, hx.2, add_zero]

theorem artin_galois_ne_zero_lem_726 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, matrixLinearDef_900 (u g) = matrixLinearDef_900 (v g)) (hb : ∀ k, b k ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0) :
    sumDef_20 D u b ≠ 0 ∧ sumDef_20 D v b ≠ 0 ∧ matrixLinearDef_900 (sumDef_20 D u b) = matrixLinearDef_900 (sumDef_20 D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ matrixLinearDef_900 (u (b k)) = matrixLinearDef_900 (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      matrixLinearDef_900 (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        matrixLinearDef_900 (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    artin_galois_ne_zero_lem_700 Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≠ 0 ∧
      matrixLinearDef_900 (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) =
        matrixLinearDef_900 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) :=
    artin_galois_ne_zero_lem_700 Finset.univ u v (fun q : Fin 4 × Fin 4 => mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := artin_galois_ne_zero_lem_194 (artin_galois_ne_zero_lem_808 (base 0) (base 1))
    (artin_galois_ne_zero_lem_808 (base 2) (base 3))
  exact artin_galois_ne_zero_lem_706 (artin_galois_ne_zero_lem_706 hS (artin_galois_ne_zero_lem_722 hA))
    (artin_galois_ne_zero_lem_706 hM hA)

theorem artin_galois_eq_zero_lem_888 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : mvpoly_poly_coeff_ne_zero_lem D b 0 1 ≠ 0) : IsPolynomialRingsIffPred48 (sumDef_20 D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(artin_galois_ne_zero_lem_700 Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      artin_galois_eq_zero_lem_964 Finset.univ v b core_arithmetic_eq_lem_15176 Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) = 0 :=
    ⟨(artin_galois_ne_zero_lem_700 Finset.univ v v (fun q : Fin 4 × Fin 4 => mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      artin_galois_eq_zero_lem_964 Finset.univ v (fun q : Fin 4 × Fin 4 => mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) core_arithmetic_eq_lem_15176
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ matrixLinearDef_900 (v (b k)) = matrixLinearDef_900 (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(artin_galois_ne_zero_lem_194 (artin_galois_ne_zero_lem_808 (base 0) (base 1))
        (artin_galois_ne_zero_lem_808 (base 2) (base 3))).1,
      (artin_galois_eq_zero_lem_796 (artin_galois_eq_zero_lem_796 (core_arithmetic_eq_lem_15176 (b 0)) (core_arithmetic_eq_lem_15176 (b 1))).1
        (artin_galois_eq_zero_lem_796 (core_arithmetic_eq_lem_15176 (b 2)) (core_arithmetic_eq_lem_15176 (b 3))).1).2⟩
  exact (artin_galois_ne_zero_lem_242 (artin_galois_ne_zero_lem_242 hS (artin_galois_ne_zero_lem_202 hA))
    (artin_galois_ne_zero_lem_242 hM hA)).2

theorem artin_galois_prop_lem_332 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : CoreArithmeticOneNs D a) :
    CoreArithmeticOneNs D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, h_cont_hyp_126⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
  · exact ⟨polynomial_rings_le_lem_1078, matrix_linear_le_lem_2040, core_arithmetic_le_lem_1400⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : mvpoly_poly_coeff_ne_zero_lem D ![a 0, a 2, a 1, a 3] r s =
        mvpoly_poly_coeff_ne_zero_lem D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact h_cont_hyp_126 _ _ (hσ.ne hrs)

theorem artin_galois_prop_lem_972 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : CoreArithmeticOneNs D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_hyp_21540 : D ζ = 0) : CoreArithmeticOneNs D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, h_cont_hyp_126⟩ := ha
  have prop_fld_972 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [coeff_ne_zero_of_val_lem 0, mul_ne_zero prop_fld_972 (coeff_ne_zero_of_val_lem 3), coeff_ne_zero_of_val_lem 2, mul_ne_zero prop_fld_972 (coeff_ne_zero_of_val_lem 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply core_arithmetic_le_lem_1400
    linear_combination h + a 3 ^ 8 * hζ
  · exact polynomial_rings_le_lem_1078
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply matrix_linear_le_lem_2040
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, prop_fld_972, one_ne_zero, prop_fld_972]
    have e : mvpoly_poly_coeff_ne_zero_lem D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          mvpoly_poly_coeff_ne_zero_lem D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, h_step_hyp_21540] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (h_cont_hyp_126 _ _ (hσ.ne hrs))

theorem artin_galois_prop_lem_2380 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a)
    (i : Fin 3) : CoreArithmeticOneNs D (lin_indep_exists_lem (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact artin_galois_prop_lem_332 D a ha
  · exact artin_galois_prop_lem_972 D a ha _ hζ (D.map_algebraMap z)

theorem artin_galois_ne_zero_lem_36 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : CoreArithmeticOneNs D a) (i : Fin 3) :
    CoreArithmeticOneNs D (lin_indep_exists_lem (algebraMap K F z) i a) ∧ sumDef_20 D S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) ≠ 0 ∧
      IsPolynomialRingsIffPred48 (sumDef_20 D S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (sumDef_20 D (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a)) →
        sumDef_20 D (S.w d) (lin_indep_exists_lem (algebraMap K F z) i a) ≤ sumDef_20 D S.polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) := by
  have h_exists_hyp_20 := artin_galois_prop_lem_2380 D a z hz ha i
  have hb := h_exists_hyp_20.ne
  have hp := h_exists_hyp_20.core_arithmetic_exists_lem_1016 0 1 (by decide)
  have h0 := artin_galois_ne_zero_lem_726 D S.polynomial_rings_lt_lem_158 S.polynomial_rings_lt_lem_158 _ (fun _ => rfl) hb hp
  have matrix_linear_eq_lem_1488 := artin_galois_eq_zero_lem_888 D S.polynomial_rings_lt_lem_158 _ S.prop_fld_810 hb hp
  refine ⟨h_exists_hyp_20, h0.1, matrix_linear_eq_lem_1488, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := artin_galois_ne_zero_lem_726 D (S.w d) S.polynomial_rings_lt_lem_158 _ (S.size d) hb hp
  exact (artin_galois_iff_lem_856 hn1 hn2).2 (Or.inr ⟨hl, by rw [matrix_linear_eq_lem_1488]; exact hd⟩)

end ArtinGaloisNs2728

theorem ArtinGaloisNs2728 : IsWittSubspaceEqPred1130 := by
  intro hC hT hF hN h_step_hyp_51080 hE hO h_mem_hyp_2596 h_le_hyp_1094 hSp K F _ _ _ _ _ D a z B C hz ha hm hb h_norm_lt_hyp_26
  obtain ⟨⟨wittSubspaceDef_836, h_step_hyp_9872⟩, X, ⟨x0, h_step_hyp_592⟩, core_arithmetic_eq_lem_7230⟩ := hE K F D a z B C hz ha hm hb h_norm_lt_hyp_26
  have hX : X ≠ 0 := h_step_hyp_592.1.1
  have h_le_hyp_14208 : IsPolynomialRingsIffPred48 X = 0 := h_step_hyp_592.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => core_arithmetic_eq_lem_7230 x' (ArtinGaloisNs2728.artin_galois_prop_lem_254 hT h_step_hyp_51080 K F D a z B C hz ha X hX h_le_hyp_14208 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases ArtinGaloisNs2728.artin_galois_exists_lem_256 hC K F D (C.S x0) a z X hz ha h_step_hyp_592 with hout | ⟨i, h_step_hyp_11620⟩
  · left
    have h_poly_mem_hyp_8 : ∀ x, CoreArithmeticNs96 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine ArtinGaloisNs2728.artin_galois_prop_lem_1500 C _ ?_ x0 ⟨hout, h_step_hyp_592⟩
      rintro x d x' d' he ⟨h_step_hyp_14278, htx⟩
      have matrix_linear_eq_lem_1488 := hO K F D (C.S x) a z X hz ha htx h_step_hyp_14278 d
      have ht' := step x d x' d' he matrix_linear_eq_lem_1488.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact matrix_linear_eq_lem_1488.1 ⟨(q.1, s), (ArtinGaloisNs2728.artin_galois_iff_lem_758 h_step_hyp_51080 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (h_poly_mem_hyp_8 x).2 (h_poly_mem_hyp_8 x).1 d
  · by_cases h_step_hyp_31388 : Full D (C.S x0).polynomial_rings_lt_lem_158 (C.S x0).δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X
    · right
      have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ x, Flat (C.S x) (lin_indep_exists_lem (algebraMap K F z) i a) X := by
        refine ArtinGaloisNs2728.artin_galois_prop_lem_1500 C _ ?_ x0 (h_mem_hyp_2596 K F D (C.S x0) a z X hz ha h_step_hyp_592 i h_step_hyp_31388)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (ArtinGaloisNs2728.artin_galois_eq_lem_9270 hC K F D (C.S x) a z X hz ha i d hfd.1)
        have h_deriv_mem_hyp := ArtinGaloisNs2728.artin_galois_prop_lem_1674 hC h_step_hyp_51080 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := h_deriv_mem_hyp.1
        have hz' := ArtinGaloisNs2728.artin_galois_prop_lem_1728 hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have h_eq_hyp_1600 : Full D (C.S x').polynomial_rings_lt_lem_158 (C.S x').δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X := by
          by_contra hn
          exact (h_le_hyp_1094 K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' h_deriv_mem_hyp
        exact h_mem_hyp_2596 K F D (C.S x') a z X hz ha ht' i h_eq_hyp_1600
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => matrixLinearDef_900 (sumDef_20 D (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a))
      generalize hL : sumDef_20 D (C.S x1).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, sumDef_20 D (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) = L → IsArtinGaloisExistsPred454 (C.S x) (lin_indep_exists_lem (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨h_step_hyp_47792, -, -, hle⟩ := ArtinGaloisNs2728.artin_galois_ne_zero_lem_36 K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (lin_indep_exists_lem (algebraMap K F z) i a) z X hz h_step_hyp_47792 (matrix_linear_exists_of_mvpoly_poly_lem_80 x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := ArtinGaloisNs2728.artin_galois_eq_lem_9286 h_step_hyp_51080 K F D a z B C hz ha x x' d d' he
            exact ArtinGaloisNs2728.artin_galois_le_lem_2218 hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (ArtinGaloisNs2728.artin_galois_le_lem_640 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (ArtinGaloisNs2728.artin_galois_le_lem_640 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, sumDef_20 D (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) = L := by
        refine ArtinGaloisNs2728.artin_galois_prop_lem_1500 C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, coeff_ne_zero_of_val_lem, matrix_linear_eq_lem_1488, -⟩ := ArtinGaloisNs2728.artin_galois_ne_zero_lem_36 K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', h_step_hyp_17744, -⟩ := ArtinGaloisNs2728.artin_galois_ne_zero_lem_36 K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := ArtinGaloisNs2728.artin_galois_eq_lem_9286 h_step_hyp_51080 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : IsPolynomialRingsIffPred48 (sumDef_20 D ((C.S x).w d) (lin_indep_exists_lem (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact matrix_linear_eq_lem_1488
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact ArtinGaloisNs2728.artin_galois_eq_lem_8496 hne' coeff_ne_zero_of_val_lem h1 (by rw [h_step_hyp_17744, matrix_linear_eq_lem_1488])
      exact ⟨i, L, fun x => ⟨matrix_linear_exists_of_mvpoly_poly_lem_80 x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = matrixLinearDef_900 (matrix_linear_eq_of_mvpoly_poly_lem_4 (C.S x).polynomial_rings_lt_lem_158 (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          IsCoreArithmeticExistsPred4 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X ∧
          ¬ Full D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 (lin_indep_exists_lem (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [IsConvexMeasureExistsPred82] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (ArtinGaloisNs2728.artin_galois_iff_lem_758 h_step_hyp_51080 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [IsConvexMeasureExistsPred82]
        refine ⟨ht', ArtinGaloisNs2728.artin_galois_prop_lem_1728 hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := h_mem_hyp_2596 K F D (C.S x') a z X hz ha ht' i hf
        have h_step_hyp_16948 := ArtinGaloisNs2728.artin_galois_prop_lem_1674 hC h_step_hyp_51080 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (h_le_hyp_1094 K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d h_step_hyp_16948
      have := C.finite
      obtain ⟨x1, h_step_hyp_43972, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (IsConvexMeasureExistsPred82 x0).2 ⟨h_step_hyp_592, h_step_hyp_11620, h_step_hyp_31388⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine ArtinGaloisNs2728.artin_galois_prop_lem_1500 C _ ?_ x1 ⟨h_step_hyp_43972, rfl⟩
        rintro x d x' d' he ⟨hx, h_diff_hyp_60⟩
        have hx' := (IsConvexMeasureExistsPred82 x).1 hx
        have h_step_hyp_34084 := h_le_hyp_1094 K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, IsCoreArithmeticExistsPred278 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_of_mvpoly_poly_lem_4 ((C.S x).w d) (lin_indep_exists_lem (algebraMap K F z) i a) * tensor_liouville_eq_lem D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, matrix_linear_eq_zero_lem_1192⟩ | hk | hk
          · have h_sum_zmod_eq_hyp := hnext x d x'' d'' hx matrix_linear_eq_zero_lem_1192 hd
            obtain ⟨len, hlen, hI⟩ := ArtinGaloisNs2728.artin_galois_eq_lem_9286 h_step_hyp_51080 K F D a z B C hz ha x x'' d d'' matrix_linear_eq_zero_lem_1192
            have h2 := hx1 x'' h_sum_zmod_eq_hyp
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at h_diff_hyp_60
            exact ArtinGaloisNs2728.artin_galois_le_lem_2218 hlen (hI i).1 h2 h_diff_hyp_60
          · exact (ArtinGaloisNs2728.artin_galois_le_lem_640 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (ArtinGaloisNs2728.artin_galois_le_lem_640 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, h_step_hyp_32262⟩ := h_step_hyp_34084.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := ArtinGaloisNs2728.artin_galois_eq_lem_9286 h_step_hyp_51080 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [h_step_hyp_32262] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact h_diff_hyp_60
      have hxm := (IsConvexMeasureExistsPred82 wittSubspaceDef_836).1 (hM wittSubspaceDef_836).1
      exact (h_le_hyp_1094 K F D (C.S wittSubspaceDef_836) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 h_step_hyp_9872

end Arithmetic2.ArtinGaloisNs1284
