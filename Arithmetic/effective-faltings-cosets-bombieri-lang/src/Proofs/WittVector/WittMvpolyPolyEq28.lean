module
public import Proofs.Galois.GaloisNumberFieldMvpoly6
public import Foundations.WittVector.WittMvpolyPoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem eq_of_mvpoly_ring_hom_lem_2 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (aux_sym_3563 c x F) = aux_sym_3563 c (fun v => φ (x v)) F := by
  simp only [aux_sym_3563, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem eq_of_mvpoly_poly_lem_47 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (aux_sym_7206 c x Θ a) = aux_sym_7206 c (fun v => φ (x v)) (φ Θ) a := by
  simp only [aux_sym_7206]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => eq_of_mvpoly_ring_hom_lem_2 φ c x F

variable {s : ℕ} {ν : Type}

theorem eq_of_mvpoly_lem_256 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_3563 c x (rename (Sum.map id Sum.inl) F) = aux_sym_3563 c (fun i => x (.inl i)) F := by
  simp only [aux_sym_3563, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem mvpoly_alg_hom_of_poly_lem_4 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aux_sym_7206 c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = aux_sym_7206 c (fun i => x (.inl i)) Θ a := by
  simp only [aux_sym_7206, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => eq_of_mvpoly_lem_256 c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem coeff_eq_of_witt_mvpoly_lem_6 (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (aux_sym_3563 c x F).coeff 0 = aux_sym_3563 c (fun v => (x v).coeff 0) F :=
  eq_of_mvpoly_ring_hom_lem_2 WittVector.constantCoeff c x F

theorem coeff_eq_of_witt_mvpoly_lem_5 (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (aux_sym_7206 c x Θ a).coeff 0 = aux_sym_7206 c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  eq_of_mvpoly_poly_lem_47 WittVector.constantCoeff c x Θ a

theorem witt_coeff_eq_lem_42 {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_eq_lem_21 {n : ℕ} {a b : WittVector p S} (h : AuxNs4661 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem coeff_eq_lem_163 {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem witt_coeff_eq_lem_39 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem witt_of_coeff_lem_3 {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact aux_sym_6310.witt_eq_of_coeff_lem_2 h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem eq_of_coeff_lem_6 {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : aux_sym_3628 p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : AuxStruct4 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end aux_decl_826

section aux_sym_5556
variable {Φ : Type} {s m : ℕ}

def optionDef_131 : Φ ⊕ optionDef_101 s m → aux_sym_384 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def optionDef_18 : aux_sym_384 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem aux_eq_lem_16624 (a : Φ) : (optionDef_131 (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem eq_of_option_lem_95 (v : Option (Fin s) × Fin (m + 1)) :
    (optionDef_131 (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem aux_eq_lem_10257 (i : Fin s) :
    (optionDef_131 (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def mvpolyCoeffFinsuppDef_7 (D : ℕ) (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K) :
    AuxStruct4 K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single optionDef_18 (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b) +
    Finsupp.mapDomain optionDef_131 b) (R.coeff b)

theorem finsupp_prod_lem_3 {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : optionDef_101 s m → A)
    (b : Φ ⊕ optionDef_101 s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem aeval_eq_of_mvpoly_option_lem_9 {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K)
    (hR : aux_sym_6310.AuxNs5760 (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) D R)
    (g : aux_sym_384 (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : optionDef_101 s m → A)
    (hg : ∀ i, g (optionDef_131 i) = Sum.elim (fun a => g optionDef_18 * v a) L i) :
    aeval g (mvpolyCoeffFinsuppDef_7 D R) = g optionDef_18 ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [mvpolyCoeffFinsuppDef_7, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g optionDef_18 ^ D = g optionDef_18 ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b) *
      g optionDef_18 ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [finsupp_prod_lem_3, hD]
  ring

theorem eq_of_prime_lem_148 (p : ℕ) [Fact p.Prime] {ι : Type} (v : aux_sym_384 fun _ : ι => m + 1) :
    aux_sym_3308 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem le_of_prime_option_lem (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (aux_sym_4153 : a ≤ 1)
    (h_step_26627 : ∀ y, ω (.inl y) = a) (h_step_30796 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ optionDef_101 s m) :
    ω (optionDef_131 i).1.1 * aux_sym_3308 p (optionDef_131 i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) i : ℝ) + (Sum.elim 0 (aux_sym_1565 p) i : ℕ)) / (p : ℝ) ^ m := by
  have aux_sym_6094 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [eq_of_prime_lem_148]
  rcases i with a' | v | i
  · rw [aux_eq_lem_16624]
    simp [h_step_26627, div_eq_mul_inv]
  · rw [eq_of_option_lem_95]
    simp only [Sum.elim_inr, Sum.elim_inl, aux_sym_1565, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (h_step_30796 _).2) aux_sym_6094.le
  · rw [aux_eq_lem_10257]
    simp only [Sum.elim_inr, h_step_26627, aux_sym_1565, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right aux_sym_4153 aux_sym_6094.le

theorem mem_of_mvpoly_prime_lem_6 (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ optionDef_101 s m) K)
    (hD : aux_sym_6310.AuxNs5760 (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) D R) (hκ : aux_sym_6310.AuxNs5760 (Sum.elim 0 (aux_sym_1565 p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (aux_sym_4153 : a ≤ 1) (h_step_26627 : ∀ y, ω (.inl y) = a)
    (h_step_30796 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    mvpolyCoeffFinsuppDef_7 D R ∈ submoduleDef_45 p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have aux_sym_6094 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine aux_sym_6919.2 fun e he => ?_
  rw [mvpolyCoeffFinsuppDef_7, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have aux_sym_7719 := mem_support_iff.2 aux_sym_8036
  rw [Finset.mem_singleton.1 (support_monomial_subset aux_sym_7719), aux_lem_25787]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) b
  set aux_sym_2901 := Finsupp.weight (Sum.elim 0 (aux_sym_1565 p) : Φ ⊕ optionDef_101 s m → ℕ) b
  have h_step_14244 : aux_sym_377 p ω (Finsupp.single (optionDef_18 (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [aux_sym_377, Finsupp.weight_single, eq_of_prime_lem_148]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [h_step_26627, nsmul_eq_mul, pow_zero]
    ring
  have aux_sym_5060 : aux_sym_377 p ω (Finsupp.mapDomain optionDef_131 b) ≤ (a * W₁ + aux_sym_2901) / (p : ℝ) ^ m := by
    simp only [aux_sym_377, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * aux_sym_3308 p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + aux_sym_2901) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ optionDef_101 s m → ℕ) i : ℝ) + (Sum.elim 0 (aux_sym_1565 p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, aux_sym_2901, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_of_prime_option_lem p ω a aux_sym_4153 h_step_26627 h_step_30796 i) (Nat.cast_nonneg _)
  rw [h_step_14244]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (aux_sym_2901 : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + aux_sym_377 p ω (Finsupp.mapDomain optionDef_131 b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + aux_sym_2901) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + aux_sym_2901) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) aux_sym_6094.le

end aux_sym_5556

section algebra
variable {R : Type} [CommRing R]

theorem aux_eq_zero_lem_1662 {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : aux_sym_7206 c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem aux_eq_lem_14474 {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem aux_eq_lem_10499 {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem aux_eq_lem_10510 {D dl U t y Z z aux_sym_5294 aux_sym_7260 h_step_53051 h_step_54184 : R} {a b aux_sym_2 en ε : ℕ} (hab : b + en = a + aux_sym_2 + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * h_step_53051)
    (hz : D * Z = z) (aux_sym_10106 : dl * U ^ aux_sym_2 * z = D * U ^ en * h_step_54184) (h_step_28050 : dl * aux_sym_5294 = h_step_53051) (hGf : dl * aux_sym_7260 = h_step_54184)
    (hinv : aux_sym_7260 * aux_sym_5294 = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * aux_sym_5294 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * h_step_28050)
  have e2 : U ^ aux_sym_2 * Z = U ^ en * aux_sym_7260 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ aux_sym_2 * hz + aux_sym_10106 - D * U ^ en * hGf)
  refine (hU.pow (a + aux_sym_2)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ aux_sym_2 * Z) * e1 + U ^ b * aux_sym_5294 * e2 + U ^ b * U ^ en * hinv

theorem aux_eq_lem_3939 {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem aux_eq_lem_15501 {D dl U Z z Ξ h_step_21199 : R} {aux_sym_2 en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (aux_sym_10106 : dl * U ^ aux_sym_2 * z = D * U ^ en * Ξ) (hχ : dl * h_step_21199 = Ξ) : h_step_21199 * U ^ en = U ^ aux_sym_2 * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ aux_sym_2) * hz - aux_sym_10106 + D * U ^ en * hχ)

theorem aux_eq_lem_2271 {U h_step_24266 β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (h_step_7688 : U ^ (N * q) * h_step_24266 = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : h_step_24266 = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [h_step_7688, pow_mul G, ← hβ]
  ring

end algebra

end aux_sym_5167.aux_sym_10678.AuxNs5246
