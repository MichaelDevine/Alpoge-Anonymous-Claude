module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationNeZero
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5821
open aux_sym_4157 MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs23
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : AuxStruct13 K ℚ)

theorem aux_sym_6400 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [AuxStruct13.val, hx]

theorem aux_lem_530 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (add_mem hx hy), ← map_add]
  rfl

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (mul_mem hx hy), ← map_mul]
  rfl

theorem aux_lem_432 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hy, aux_sym_6400 z (sub_mem hx hy), ← map_sub]
  rfl

theorem aux_eq_lem_60 (k : ℤ) : z.val (k : K) = k := by
  rw [aux_sym_6400 z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem aux_sym_290 : z.val (0 : K) = 0 := by simpa using aux_eq_lem_60 z 0

theorem aux_lem_319 : z.val (1 : K) = 1 := by simpa using aux_eq_lem_60 z 1

theorem aux_sym_63 (hl : AuxNs245 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (aux_sym_290 z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← aux_lem_585 z hx hi, mul_inv_cancel₀ hx0, aux_lem_319]

theorem aux_lem_517 (hl : AuxNs245 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, aux_sym_6589⟩ := aux_sym_63 z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← aux_sym_6589]
  exact ⟨mul_mem hx hi, aux_lem_585 z hx hi⟩

theorem aux_eq_lem_201 (hl : AuxNs245 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have aux_sym_5406 : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using aux_lem_319 z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, aux_lem_585 z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using aux_sym_5406 n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(aux_sym_5406 n).2]; exact pow_ne_zero n h
    obtain ⟨hi, aux_sym_6589⟩ := aux_sym_63 z hl (aux_sym_5406 n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (aux_sym_5406 n).2]
    exact ⟨hi, aux_sym_6589⟩

end Values

section AuxNs6858
variable {G : ℕ → ℕ}

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => aux_sym_10705 (h.size.1 j) hg,
    fun l => aux_sym_10705 (h.size.2.1 l) hg, fun i => aux_sym_10705 (h.size.2.2 i) hg⟩

def auxDef_4941 (X : AuxStruct121) (h : AlgebraicIndependent ℚ X.y) : AuxNs1828 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem aux_lem_27287 (sz : AuxNs32.AuxNs263 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) {x : X.K} (hx : aux_sym_9536 g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_9536 (G g) X.y (m : X.K) :=
  (sz.1 (auxDef_4941 X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem aux_lem_17213 (sz : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) {a b : X.K}
    (ha : aux_sym_9536 g X.y a) (hb : aux_sym_9536 g X.y b) : aux_sym_9536 (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (auxDef_4941 X hX.indep) g b b hb hb).2.2.2.1
  have ha' := aux_sym_10705 ha (hG.aux_sym_117 g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (auxDef_4941 X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem aux_lem_15888 (sz : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) {a : X.K}
    (ha : aux_sym_9536 g X.y a) : aux_sym_9536 (G (G g)) X.y (1 + a) := by
  have h1 := aux_lem_27287 sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := aux_sym_10705 ha (hG.aux_sym_117 g).le
  have h := (sz.1 (auxDef_4941 X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem aux_lem_3306 (sz : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) (a : Fin X.s) {x : X.K}
    (hx : aux_sym_9536 g X.y x) : aux_sym_9536 (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have h_step_47354 := (hG.aux_sym_117 g).le
  refine (sz.2.2.2.2.2.2.2.1 (auxDef_4941 X hX.indep) (G g) (X.D a) x ⟨hcard.trans h_step_47354, hcard.trans h_step_47354, fun i => ?_⟩
    (aux_sym_10705 hx h_step_47354))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [AuxStruct121.y] using X.vertical a _ hc
    show aux_sym_9536 (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact aux_lem_27287 sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [AuxStruct121.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show aux_sym_9536 (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact aux_lem_27287 sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem aux_lem_29049 (sz : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) (a : Fin X.s) {x : X.K}
    (hx : aux_sym_9536 g X.y x) : aux_sym_9536 (G^[4] g) X.y (X.D a x / x) :=
  aux_lem_17213 sz hG (aux_sym_7553 hX ((hG.aux_sym_117 g).le.trans (hG.aux_sym_117 (G g)).le)) (aux_lem_3306 sz hG hX a hx)
    (aux_sym_10705 hx ((hG.aux_sym_117 g).le.trans (hG.aux_sym_117 (G g)).le))

theorem aux_lem_17869 {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    aux_sym_388 g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem aux_lem_8942 (sz : AuxNs32.AuxNs263 G) {X : AuxStruct121} {g : ℕ} (hX : X.AuxNs32 g) {f y : X.K} (hf : aux_sym_9536 g X.y f)
    (hy : aux_sym_9536 g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : aux_sym_9536 (G g) X.y (f / y ^ k) := by
  have hq : AuxNs6360 g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine aux_lem_17869 _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine aux_lem_17869 _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (auxDef_4941 X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end AuxNs6858

section AuxNs5479

def aux_sym_195 {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem aux_eq_lem_430 {s s' : ℕ} (e : Fin s ↪ Fin s') : (aux_sym_195 e)ᵀ * aux_sym_195 e = 1 := by
  ext a c
  simp [aux_sym_195, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem aux_eq_lem_13551 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {X X' : AuxStruct121} (ε : X.AuxNs447 X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = aux_sym_195 ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := sum_eq_lem_390 ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [AuxStruct121.row, mulVec, dotProduct, aux_sym_195, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, aux_sym_290]

theorem aux_lem_17797 {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (aux_sym_7719 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (aux_sym_195 ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := det_ne_zero_lem_39 (e' * aux_sym_195 ι) ((aux_sym_195 ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 aux_sym_7719), aux_eq_lem_430])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end AuxNs5479

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem aux_le_lem_442 (hA : aux_decl_571 G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.aux_sym_3857 hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem aux_lem_33159 (hA : aux_decl_571 G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.aux_sym_3857 (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.aux_le_lem_4309 g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.aux_sym_117 g).trans_le (hH.aux_sym_3857 (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.aux_le_lem_9459 i g)
  have a1 := hH.aux_sym_351 h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.aux_sym_351 a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.aux_sym_351 a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.aux_sym_266 (hH.aux_sym_266 a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem aux_le_lem_100 (hG : aux_sym_8606 G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.aux_le_lem_9459 i b)
  have a1 := hG.aux_sym_266 (i := 0) hR hR
  have a2 := hG.aux_sym_266 a1 (one 1 le_rfl)
  have a3 := hG.aux_sym_351 (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.aux_sym_266 (one 3 (by norm_num)) a3

end Bounds

end aux_sym_5167.V.AuxNs1934.aux_sym_340.AuxNs5821

namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340
open aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs23 AuxNs5821

theorem aux_lem_28829 : auxDef_9373 := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : aux_sym_8606 G := hA.1.1
  have hH : aux_sym_8606 H := hA.2.2.1
  have aux_sym_5952 : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have h_step_9071 : X.aux_decl_607 G (G g) J := mono G G' X g (G g) 1 J hG (hG.aux_sym_117 g).le le_rfl
        (fun b _ => aux_le_lem_442 hA (by norm_num) b) hD
  have h_step_15949 : X.aux_decl_607 G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.aux_sym_582 4 g) le_rfl (fun b _ => aux_le_lem_442 hA (by norm_num) b) hD
  have h_step_50127 := (values X (G g) J).1 h_step_9071
  have aux_sym_1515 := (values X g J).2 ⟨hD.1, hD.2.1, h_step_50127.2.2.1, h_step_50127.2.2.2⟩
  have h_step_34477 : ∀ x, aux_sym_9536 (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 h_step_15949).2.2.2
  have aux_sym_2965 : ∀ f ∈ Φ, aux_sym_9536 g X.y f := hΦ.2
  have h_step_53824 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => h_step_34477 f (aux_sym_10705 (aux_sym_2965 f hf) (hG.aux_sym_582 4 g))
  have h_step_9213 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => h_step_34477 _ (aux_lem_29049 sz hG hD.1 a (aux_sym_2965 f hf))
  have aux_sym_8036 : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (aux_sym_1515 f (aux_sym_2965 f f.2)).1 (h0 f f.2)
  have h_step_43670 : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (aux_sym_1515 f (aux_sym_2965 f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) aux_sym_5952)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := aux_lem_7525 (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨h_step_12595, h_step_46478, h_step_52168⟩ := hB aux_sym_8036
  have aux_sym_4104 : 2 * (g + 1) * aux_sym_127 B ≤ J := by
    have hm0 : 0 ≤ aux_sym_127 B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * aux_sym_127 B ≤ 2 * (g * G g * J) := h_step_46478.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * aux_sym_127 B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h_step_31068 := aux_lem_33159 hA g
  have h_step_17395 : X.aux_decl_607 H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.aux_sym_582 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [aux_lem_21960 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 aux_sym_5952]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, h_step_9991, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) h_step_17395
  have h_step_31589 : g ≤ g₂ := (hH.aux_sym_582 7 g).trans h_step_9991
  have hX' : X'.AuxNs32 g₂ := hD'.1
  have h_step_5397 : aux_sym_9536 g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, aux_sym_290] at hyv; exact hu0 hyv.symm
  have h_step_11992 : ∀ f ∈ Φ, aux_sym_9536 g₂ X'.y (ε.j f) := fun f hf => aux_sym_10705 (ε.size g f (aux_sym_2965 f hf)) h_step_31589
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have h_step_34634 : AuxNs1384 (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have h_step_45713 := aux_le_lem_100 hG (hΦ.1.trans h_step_31589) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.aux_sym_3857 (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact aux_sym_10705 (aux_lem_15888 sz hG hX' h_step_5397) (hG.aux_sym_3857 (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact aux_sym_10705 (aux_lem_8942 sz hX' (h_step_11992 f f.2) h_step_5397 hy0 k (by omega))
          (hG.aux_sym_3857 (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.aux_le_lem_4309 g₂).trans (hG.aux_sym_3857 (by norm_num) le_rfl))
    have a1 := hG.aux_sym_351 h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.aux_sym_266 a1 (le_trans (by norm_num) (hG.aux_le_lem_9459 8 g₂))
  have h_step_24322 : X'.aux_decl_607 G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.aux_sym_582 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.aux_sym_3857 (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', h_step_21305, hsub⟩ := level X' (G^[6] g₂) S (aux_sym_7553 hX' (hG.aux_sym_582 6 g₂)) h_step_34634
  obtain ⟨e', aux_sym_7719, h_step_54498⟩ := free X' (E ∪ B) Φ' _ J trivial h_step_24322 h_step_21305
  have hA' : ∀ x, aux_sym_9536 (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 h_step_24322).2.2.2
  have hle : ∀ x, aux_sym_9536 (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (aux_sym_10705 hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (aux_sym_10705 h_step_5397 (hG.aux_sym_582 6 g₂))
  have h_step_14430 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (h_step_53824 f hf)
  have h_step_32508 : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have h_step_52700 : X'.z.val (1 + y) = 1 + u := by rw [aux_lem_530 _ (one_mem _) hyA, aux_lem_319, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, aux_sym_290] at h_step_52700
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne h_step_52700
  have hq := aux_lem_517 _ X'.isLocal h_step_32508 hyA (by rw [hyv]; exact hu0)
  rw [h_step_52700, hyv] at hq
  have h_step_46586 : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (aux_lem_29049 sz hG (aux_sym_7553 hX' ((hG.aux_sym_117 g₂).le.trans (hG.aux_sym_117 (G g₂)).le)) b (aux_lem_15888 sz hG hX' h_step_5397))
  have h_step_18147 : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (aux_sym_10705 (aux_lem_29049 sz hG hX' b (h_step_11992 f hf)) (hG.aux_sym_3857 (by norm_num) le_rfl))
  have aux_sym_2075 : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨h_step_47421, h_step_40064⟩ := aux_eq_lem_201 _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(aux_lem_517 _ X'.isLocal (h_step_14430 f hf).1 h_step_47421 (by rw [h_step_40064, hyv]; exact zpow_ne_zero _ hu0)).2, h_step_40064, hyv, (h_step_14430 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have h_step_30572 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (h_step_46586 b)
    simp only [AuxStruct121.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [eq_of_derivation_lem_179 _ h_step_30572 hy0, eq_of_derivation_lem_730 _ hy0 hy1, aux_lem_432 _ (h_step_18147 f hf b)
      (mul_mem (intCast_mem _ k) hm), aux_lem_585 _ (intCast_mem _ k) hm, aux_eq_lem_60, aux_lem_585 _ hq.1 (h_step_46586 b), hq.2]
    ring
  obtain ⟨e, σ, he, h_step_12352⟩ := aux_lem_17797 ε.e e' aux_sym_7719
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [aux_eq_lem_13551 ext ε f (h_step_9213 f hf)]
    exact h_step_12352 _ a
  have h_step_47315 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : aux_sym_127 (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ aux_sym_127 E + J / (g + 1) := by
    have h_step_21099 : aux_sym_127 (E ∪ B) ≤ aux_sym_127 E + aux_sym_127 B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have h_step_51736 : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [aux_sym_127]
      linarith
    have h_step_22740 : g ≤ G^[6] g₂ := h_step_31589.trans (hG.aux_sym_582 6 g₂)
    have h_step_17106 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast h_step_22740
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by push_cast; linarith)
    have hb : aux_sym_127 B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, of_exp_finset_lem_2 (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) h_step_52168⟩
  · rw [hm f f.2 a]
    have h := h_step_54498 none (ε.j f) (h_step_47315 f f.2) (fun q h => by cases h) (σ a)
    simp only [aux_sym_5179, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := h_step_54498 (some q) (ε.j f) (h_step_47315 f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [aux_sym_5179, bound, Option.elim] at h
    exact_mod_cast h
  · have h_step_38230 : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, h_step_38230⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := h_step_54498 (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [aux_sym_5179, Option.elim]
      rw [aux_sym_2075 f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [aux_sym_5179, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := h_step_54498 (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [aux_sym_5179, Option.elim]
      rw [h_step_52700, hq, Rat.cast_one]) (σ a)
    simp only [aux_sym_5179, bound, Option.elim] at h
    exact_mod_cast h

end aux_sym_5167.V.AuxNs1934.aux_sym_340
