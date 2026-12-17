module
public import Proofs.WittVector.WittMvpolyPoly4
public import Proofs.WittVector.WittMvpolySubmodule125
public import Proofs.WittVector.WittMvpolyIdeal16
public import Proofs.WittVector.WittDerivationMvpolyEq9
public import Proofs.WittVector.WittMvpolyFinrankLt2
public import Foundations.WittVector.WittMvpolyPoly8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272.AuxNs5203
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section weights

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : aux_sym_384 dep) : ℤ := (p : ℤ) ^ v.1.2

theorem finsupp_eq_lem_177 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem finsupp_le_lem_15 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    0 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [aux_sym_8158, nsmul_eq_mul]; positivity

theorem finsupp_le_lem_4 {ι : Type} {dep : ι → ℕ} {a : aux_sym_87 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (aux_sym_8158 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have aux_sym_6589 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • aux_sym_8158 p w := fun w _ => by
    simp only [aux_sym_8158, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [aux_sym_8158, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_6589
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem aux_eq_lem_10467 {ι : Type} {n : ℕ} (hn : 0 < n) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (aux_sym_8158 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [aux_lem_25787, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [aux_sym_377, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, aux_sym_3308, aux_sym_8158, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem finsupp_le_lem_20 {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {c : ℕ}
    (h : aux_sym_377 p 1 a ≤ c) : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := aux_eq_lem_10467 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (aux_sym_8158 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem le_of_finsupp_lem {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1)) : aux_sym_377 p 1 a ≤ c := by
  have h1 := aux_eq_lem_10467 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (aux_sym_8158 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem aux_mem_lem_1207 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : AuxNs536 K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ submoduleDef_45 p _ K 1 c :=
  aux_sym_6919.2 fun a ha => le_of_finsupp_lem hn ((aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hf a ha).trans hx)

end weights

section auxDef_10656
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def auxDef_10656 : aux_sym_6310.aux_sym_6440 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem aux_mono_lem_61 : Monotone (auxDef_10656 K wz ws).F := by
  intro x y hxy f hf b
  exact aux_sym_6310.aux_mono_lem_153 wz (sub_le_sub_right hxy _) (hf b)

theorem aux_mem_lem_2498 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (auxDef_10656 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem aux_mem_lem_874 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (auxDef_10656 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K wz).one
  · exact zero_mem _

end auxDef_10656

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ring_hom_eq_lem_88 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : aux_sym_3628 p ι B)
    (R : AuxStruct4 K dep) : ev K dep (aux_sym_3628.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := aux_eq_lem_16167 (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem aux_eq_lem_2413 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : aux_sym_87 dep) :
    ev K dep (aux_sym_3790 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := aux_eq_lem_5603 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem ring_hom_coeff_lem {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : aux_sym_3628 p ι B)
    (R : AuxStruct4 K dep) (I : aux_sym_87 dep) :
    (ev K dep (aux_sym_3628.map (C : B →+* AuxStruct4 B dep) x + aux_sym_3790 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [aux_decl_174 (aux_sym_3628.map C x) (aux_sym_3790 p dep B) R (s := insert I (aux_sym_1175 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ aux_sym_5952
    rw [ring_hom_eq_lem_88, aux_eq_lem_2413, coeff_C_mul, coeff_monomial, if_neg aux_sym_5952, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem aux_lem_25494 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : aux_sym_384 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (aux_sym_3790 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aux_sym_3790 p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aux_sym_3790 p dep R l).coeff j = 0 := by simp [aux_sym_3790, hj]
    rw [hc]
    exact zero_mem _

theorem aux_mem_lem_2644 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : aux_sym_6310.aux_sym_6440 S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : aux_sym_3628 p ι S} {γ : ℤ} (hz : ∀ l, aux_sym_6310.aux_sym_3264 Φ γ (n - 1) (z l))
    (a : aux_sym_87 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (aux_sym_8158 p) a) := by
  unfold ev
  refine Φ.aeval_of_mvpoly_alg_hom_lem hm hK (fun v => γ * aux_sym_8158 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsupp_eq_lem_177]

end taylor

end aux_sym_5167.V.AuxNs272.AuxNs5203
