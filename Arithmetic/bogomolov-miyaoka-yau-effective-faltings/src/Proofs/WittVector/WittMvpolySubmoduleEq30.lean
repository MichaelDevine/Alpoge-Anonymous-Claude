import Proofs.WittVector.WittMvpolySubmodule66

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21.AuxNs1782
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]

theorem coeff_eq_lem_89 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem coeff_of_witt_lem_6 (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem coeff_eq_of_witt_lem_35 (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem coeff_eq_of_witt_lem_21 (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : AuxNs4823) (hp : p ≠ 2)
include hs hp

theorem coeff_eq_of_witt_lem_5 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (aux_decl_454 p) :=
  ((hs p hp).2 S x y).1

theorem coeff_lem_2 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem coeff_aeval_eq_of_witt_lem (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (aux_decl_454 p) := by
  rw [sub_eq_add_neg, coeff_eq_of_witt_lem_5 hs hp, ((hs p hp).2 S y y).2.2, coeff_eq_of_witt_lem_35, ← sub_eq_add_neg]

theorem coeff_eq_lem_3 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, coeff_lem_2 hs hp, ih, coeff_of_witt_lem_6, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem aux_sym_7139 [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * aux_sym_7010 L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (aux_decl_454 p) := by
  have aux_sym_5406 : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [coeff_aeval_eq_of_witt_lem hs hp, coeff_lem_2 hs hp, coeff_lem_2 hs hp, coeff_eq_lem_3 hs hp, coeff_eq_lem_3 hs hp]
  simp only [coeff_eq_of_witt_lem_21, coeff_eq_lem_89, coeff_of_witt_lem_6]
  rw [sub_pow_char, mul_pow, mul_pow, aux_sym_5406, aux_sym_5406]
  simp only [aux_sym_7010]
  ring

section AuxNs1114
variable {ι : Type}
omit hs hp

instance h_step_1933 : CharP (AuxNs1114 p 2 ι) p := inferInstance

theorem mvpoly_coeff_eq_lem_54 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : aux_sym_384 fun _ : ι => 2) := by
  simp [symbol, aux_sym_3790]; rfl

theorem mvpoly_coeff_eq_lem_13 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : aux_sym_384 fun _ : ι => 2) := by
  simp [symbol, aux_sym_3790]; rfl

theorem of_mvpoly_lem_132 (f : MvPolynomial ι ℤ) : aux_sym_9980 p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (AuxNs1114 p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (AuxNs1114 p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : AuxNs1114 p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := AuxNs1114 p 2 ι)) z
    rw [hw, h1]
    simp [aux_sym_9980, aux_sym_2528]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [aux_sym_9980, map_add, map_add, ← aux_sym_9980, ← aux_sym_9980, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [aux_sym_9980, map_mul, map_mul, ← aux_sym_9980, hf, hs, coeff_eq_lem_89, mul_pow, mvpoly_coeff_eq_lem_54]
    congr 1
    rw [map_X, aux_sym_2528, aeval_X]
    simp [aux_sym_3790]
    rfl

theorem finsupp_eq_lem_38 (ω : ι → ℝ) (v : aux_sym_384 fun _ : ι => 2) (k : ℕ) :
    aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem aux_mem_lem_1147 {ω : ι → ℝ} {γ : ℝ} (v : aux_sym_384 fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * aux_sym_3308 p v) ≤ γ) :
    (X v ^ k : AuxNs1114 p 2 ι) ∈ submoduleDef_45 p _ (aux_sym_7932 p) ω γ := by
  rw [aux_sym_6919]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_38]; exact h

theorem aux_mem_lem_653 {ω : ι → ℝ} {γ : ℝ} (v : aux_sym_384 fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * aux_sym_3308 p v)) :
    (X v ^ k : AuxNs1114 p 2 ι) ∈ submoduleDef_52 p _ (aux_sym_7932 p) ω γ := by
  rw [aux_iff_lem_1923]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_38]; exact h

theorem aux_lem_4912 (v : aux_sym_384 fun _ : ι => 2) (h : v.1.2 = 0) : aux_sym_3308 p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, h]; field_simp; ring

theorem aux_lem_20484 (v : aux_sym_384 fun _ : ι => 2) (h : v.1.2 = 1) : aux_sym_3308 p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, h]; field_simp

end AuxNs1114

section Rel
variable {ι κ : Type}
omit hs hp

theorem coeff_mem_of_mvpoly_lem_10 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : AuxNs1114 p 2 ι}
    (hQ : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ submoduleDef_112 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : aux_sym_384 fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * aux_sym_3308 p v) = 1 := by
    rw [aux_lem_4912 v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨aux_mem_lem_653 v p hd.ge, aux_mem_lem_1147 v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem coeff_mem_of_mvpoly_lem_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : AuxNs1114 p 2 ι}
    (hQ : Q ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ submoduleDef_112 p 2 k ρ := by
  let v : aux_sym_384 fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * aux_sym_3308 p v) = 1 := by rw [aux_lem_20484 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨aux_mem_lem_653 v 1 hd.ge, aux_mem_lem_1147 v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end aux_sym_5167.Flat.AuxNs21.AuxNs1782
