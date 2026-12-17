import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs1121

theorem aux_eq_lem_2500 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [aux_sym_9748]

theorem aux_sym_8994 : aux_sym_9748 (0 : Γ) = 0 := by simp [aux_sym_9748]

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_2500]; simp

theorem aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, aux_eq_lem_2500, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_lem_4225 (a : Γ) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [aux_sym_8994]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, aux_eq_lem_2500, aux_eq_lem_2500]
  simp

theorem aux_lem_30898 {a b : Γ} (ha : 0 ≤ aux_sym_9748 a) (hb : 0 ≤ aux_sym_9748 b) : 0 ≤ aux_sym_9748 (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [aux_sym_8994]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [aux_sym_8994]
  rw [aux_lem_10337 h1 h2]; omega

theorem aux_le_lem_8468 {a b : Γ} (ha : aux_sym_9748 a ≤ 0) (hb : aux_sym_9748 b ≤ 0) : aux_sym_9748 (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [aux_sym_8994]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [aux_sym_8994]
  rw [aux_lem_10337 h1 h2]; omega

theorem aux_lem_21375 {a : Γ} (ha : 0 ≤ aux_sym_9748 a) (n : ℕ) : 0 ≤ aux_sym_9748 (a ^ n) := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ]; exact aux_lem_30898 ih ha

theorem aux_le_lem_8678 {a : Γ} (ha : aux_sym_9748 a ≤ 0) (n : ℕ) : aux_sym_9748 (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ]; exact aux_le_lem_8468 ih ha

theorem aux_le_lem_9611 {a b : Γ} (ha : 0 ≤ aux_sym_9748 a) (hb : aux_sym_9748 b ≤ 0) : 0 ≤ aux_sym_9748 (a / b) := by
  rw [div_eq_mul_inv]; exact aux_lem_30898 ha (by rw [aux_eq_lem_4225]; omega)

theorem aux_le_lem_9661 {a b : Γ} (ha : aux_sym_9748 a ≤ 0) (hb : 0 ≤ aux_sym_9748 b) : aux_sym_9748 (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact aux_le_lem_8468 ha (by rw [aux_eq_lem_4225]; omega)

theorem aux_lem_11678 {a b : Γ} (ha : 0 ≤ aux_sym_9748 a) (hb : 0 ≤ aux_sym_9748 b) : 0 ≤ aux_sym_9748 (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_le_lem_4415 {a b : Γ} (ha : aux_sym_9748 a ≤ 0) (hb : aux_sym_9748 b ≤ 0) : aux_sym_9748 (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_le_lem_5215 {a b : Γ} (ha : 0 ≤ aux_sym_9748 a) (hb : 0 ≤ aux_sym_9748 b) : 0 ≤ aux_sym_9748 (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_le_lem_1972 {a b : Γ} (ha : aux_sym_9748 a ≤ 0) (hb : aux_sym_9748 b ≤ 0) : aux_sym_9748 (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem aux_eq_zero_lem_90 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem le_of_finset_lem_41 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ aux_sym_9748 (f i)) :
    0 ≤ aux_sym_9748 (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ aux_sym_9748 a) (by rw [aux_eq_zero_lem_90]; simp [aux_sym_8994])
    (fun _ ha _ hb => aux_lem_11678 ha hb) (fun i _ => h i)

theorem le_of_finset_lem_110 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, aux_sym_9748 (f i) ≤ 0) :
    aux_sym_9748 (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => aux_sym_9748 a ≤ 0) (by rw [aux_eq_zero_lem_90]; simp [aux_sym_8994])
    (fun _ ha _ hb => aux_le_lem_4415 ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem aux_lem_11927 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem aux_lem_11867 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem aux_lem_8715 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact aux_lem_11927 hx (aux_lem_11867 hy)

theorem aux_lem_21694 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem aux_lem_13005 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem aux_lem_26126 : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def aux_sym_10993 (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem aux_lem_31505 {v : Fin 4 → F} (h : aux_sym_10993 R v) (σ : Equiv.Perm (Fin 4)) : aux_sym_10993 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem aux_lem_28219 {v : Fin 4 → F} (h : aux_sym_10993 R v) (i : Fin 3) : aux_sym_10993 R (aux_sym_7863 i v) :=
  aux_lem_31505 h _

theorem aux_lem_16320 {v : Fin 4 → F} (h : aux_sym_10993 R v) : aux_sym_10993 R (aux_sym_648 v) := by
  have key : ∀ i, ∃ j, aux_sym_648 v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem aux_mem_lem_2372 (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : aux_sym_5167.aux_sym_6426.aux_sym_165 D g ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_165; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem aux_lem_21984 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : aux_sym_5167.aux_sym_6426.aux_sym_4775 D δ g h ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_4775 aux_sym_5167.AuxNs3564.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (aux_lem_11927 hg hh).2) aux_lem_26126.2

theorem aux_mem_lem_39 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : aux_sym_5167.aux_sym_6426.aux_sym_198 D δ q g h ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_198
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (aux_lem_13005 hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (aux_lem_13005 hh 2).2
  have a := aux_lem_21984 hD hδ hg hh
  have b := aux_mem_lem_2372 hD hg
  have c := aux_mem_lem_2372 hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem aux_eq_zero_lem_2118 (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) {x : F} (hx : U R x) : aux_sym_9748 (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, aux_eq_lem_4225] at h2; omega

end

end AuxNs1121

namespace AuxNs1121

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem aux_mem_lem_2582 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem aux_eq_zero_lem_1975 (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) (aux_sym_6589 : aux_sym_10993 R v) : aux_sym_9748 (aux_sym_4 w v) = 0 := by
  unfold aux_sym_5167.AuxNs3564.aux_sym_4
  have h1 := le_of_finset_lem_41 Finset.univ (fun i => w (v i)) fun i => (aux_eq_zero_lem_2118 hw (aux_sym_6589 i i).1).ge
  have h2 := le_of_finset_lem_110 Finset.univ (fun i => w (v i)) fun i => (aux_eq_zero_lem_2118 hw (aux_sym_6589 i i).1).le
  omega

theorem aux_eq_zero_lem_500 (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) (aux_sym_6589 : aux_sym_10993 R v) : aux_sym_9748 (aux_sym_43 w v) = 0 := by
  unfold aux_sym_5167.AuxNs3564.aux_sym_43
  have a : ∀ i, aux_sym_9748 (w (v i)) = 0 := fun i => aux_eq_zero_lem_2118 hw (aux_sym_6589 i i).1
  have n := aux_eq_zero_lem_1975 hw aux_sym_6589
  have h1 := aux_le_lem_9611 (aux_le_lem_5215 (aux_lem_11678 (a 0).ge (a 1).ge) (aux_lem_11678 (a 2).ge (a 3).ge)) n.le
  have h2 := aux_le_lem_9661 (aux_le_lem_1972 (aux_le_lem_4415 (a 0).le (a 1).le) (aux_le_lem_4415 (a 2).le (a 3).le)) n.ge
  omega

theorem aux_le_lem_10579 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) (aux_sym_6589 : aux_sym_10993 R v) (i j : Fin 4) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.pp D w v i j) := by
  unfold aux_sym_5167.aux_sym_6426.pp
  exact aux_le_lem_9611 (hw _ (mul_mem (mul_mem (aux_sym_6589 i i).1.1 (aux_sym_6589 j j).1.1)
    (pow_mem (aux_mem_lem_2372 hD (aux_lem_8715 (aux_sym_6589 i i).1 (aux_sym_6589 j j).1)) 7))) (aux_le_lem_8678 (aux_eq_zero_lem_1975 hw aux_sym_6589).le 2)

theorem aux_le_lem_1980 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) (aux_sym_6589 : aux_sym_10993 R v) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_2 D w v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  exact le_of_finset_lem_41 _ _ fun c => aux_le_lem_10579 hD hw aux_sym_6589 c.1 c.2

theorem aux_lem_17823 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) (aux_sym_6589 : aux_sym_10993 R v) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6 D w v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6
  exact aux_lem_11678 (aux_le_lem_10579 hD hw aux_sym_6589 0 1) (aux_le_lem_10579 hD hw aux_sym_6589 2 3)

theorem aux_le_lem_4126 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g))
    (aux_sym_6589 : aux_sym_10993 R v) : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_7353 D w δ v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_7353
  exact aux_le_lem_9611 (hw _ (mul_mem (prod_mem fun i _ => (aux_sym_6589 i i).1.1)
    (pow_mem (aux_lem_21984 hD hδ (aux_lem_8715 (aux_sym_6589 1 1).1 (aux_sym_6589 3 3).1) (aux_lem_8715 (aux_sym_6589 2 2).1 (aux_sym_6589 3 3).1)) 7)))
    (aux_le_lem_8678 (aux_eq_zero_lem_1975 hw aux_sym_6589).le 4)

theorem aux_mem_lem_2334 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (aux_sym_6589 : aux_sym_10993 R v) :
    aux_sym_5167.aux_sym_6426.aux_sym_8883 D δ v ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_8883
  exact aux_mem_lem_2582 (mul_mem (aux_sym_6589 0 1).2.1
    (aux_lem_21984 hD hδ (aux_lem_8715 (aux_sym_6589 1 1).1 (aux_sym_6589 3 3).1) (aux_lem_8715 (aux_sym_6589 0 1).2 (aux_sym_6589 3 3).1)))
    (aux_lem_11927 (aux_sym_6589 1 1).1 (aux_sym_6589 3 3).1)

theorem aux_le_lem_956 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g))
    (aux_sym_6589 : aux_sym_10993 R v) : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_6248
  split_ifs
  · exact aux_lem_30898 (hw _ (mul_mem (prod_mem fun i _ => (aux_sym_6589 i i).1.1)
      (pow_mem (aux_mem_lem_2334 hD hδ aux_sym_6589) 7))) (aux_lem_21375 (aux_eq_zero_lem_1975 hw aux_sym_6589).ge 3)
  · exact aux_le_lem_4126 hD hδ hw aux_sym_6589
  · exact aux_le_lem_4126 hD hδ hw (aux_lem_16320 aux_sym_6589)

theorem aux_le_lem_9129 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g))
    (aux_sym_6589 : aux_sym_10993 R v) : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278
  have e := aux_le_lem_1980 hD hw aux_sym_6589
  have n := aux_lem_17823 hD hw aux_sym_6589
  have s := aux_eq_zero_lem_500 hw aux_sym_6589
  have j := aux_le_lem_956 hD hδ hw aux_sym_6589
  have a : aux_sym_9748 (w (v 0 + v 1)) = 0 := aux_eq_zero_lem_2118 hw (aux_sym_6589 0 1).2
  have m := aux_eq_zero_lem_1975 hw aux_sym_6589
  exact aux_lem_11678 (aux_lem_11678 (aux_lem_21375 (aux_lem_30898 e n) 7)
    (aux_lem_21375 (aux_le_lem_9611 (aux_lem_30898 (aux_lem_21375 (aux_le_lem_9611 a.ge m.le) 7) (aux_lem_21375 e 2)) (aux_le_lem_8678 s.le 5)) 7))
    (aux_lem_11678 (aux_lem_30898 (aux_lem_21375 (aux_lem_30898 s.ge e) 6) (aux_lem_21375 j 8)) (aux_lem_21375 j 14))

theorem aux_le_lem_7116 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g))
    (aux_sym_6589 : aux_sym_10993 R v) : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ v) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5734
  split_ifs
  · exact aux_le_lem_9129 hD hδ hw (aux_lem_28219 aux_sym_6589 _)
  · exact aux_lem_21375 (aux_lem_11678 (aux_le_lem_1980 hD hw aux_sym_6589) (le_of_finset_lem_41 _ _ fun _ => aux_le_lem_4126 hD hδ hw (aux_lem_31505 aux_sym_6589 _))) 14

theorem aux_mem_lem_1971 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (aux_sym_6589 : aux_sym_10993 R v) : aux_sym_5167.aux_sym_6426.aux_sym_260 D δ q v ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_260
  exact aux_mem_lem_39 hD hδ hq (aux_lem_8715 (aux_lem_21694 (aux_sym_6589 1 1).1) (aux_sym_6589 3 3).1)
    (aux_lem_8715 (aux_lem_21694 (aux_sym_6589 2 2).1) (aux_sym_6589 3 3).1)

theorem aux_mem_lem_1259 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (aux_sym_6589 : aux_sym_10993 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    aux_sym_5167.aux_sym_6426.aux_sym_1012 D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := aux_lem_8715 (aux_sym_6589 0 1).2 (aux_sym_6589 3 3).1
  have hU : U R (-v 1 / v 3) := aux_lem_8715 (aux_lem_21694 (aux_sym_6589 1 1).1) (aux_sym_6589 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact aux_lem_13005 (aux_lem_21694 (aux_lem_8715 (aux_sym_6589 2 2).1 (aux_sym_6589 3 3).1)) 2
  dsimp only [aux_sym_5167.aux_sym_6426.aux_sym_1012]
  exact aux_mem_lem_2582 (add_mem (mul_mem (pow_mem hb.1 2) (aux_mem_lem_39 hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (aux_mem_lem_2372 hD hU)) (sub_mem (aux_mem_lem_2372 hD hb) (aux_mem_lem_2372 hD hU)))) h1

theorem aux_mem_lem_253 (hD : ∀ g ∈ R, D g ∈ R) (aux_sym_6589 : aux_sym_10993 R v) : aux_sym_5167.aux_sym_6426.aux_sym_9676 D v ∈ R := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_9676
  exact add_mem (aux_mem_lem_2372 hD (aux_lem_8715 (aux_sym_6589 0 0).1 (aux_sym_6589 1 1).1)) (aux_mem_lem_2372 hD (aux_lem_8715 (aux_sym_6589 2 2).1 (aux_sym_6589 3 3).1))

theorem aux_mem_lem_1148 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (aux_sym_6589 : aux_sym_10993 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : aux_sym_5167.aux_sym_6426.auxDef_4460 D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact aux_mem_lem_2582 (aux_mem_lem_1259 hD hδ hq aux_sym_6589 hs h3) (aux_sym_6589 0 0).1
  · exact aux_mem_lem_2582 (aux_mem_lem_1971 hD hδ hq aux_sym_6589) (aux_sym_6589 0 0).1
  · exact add_mem (aux_mem_lem_2582 (mul_mem (aux_sym_6589 0 0).1.1 (aux_mem_lem_1971 hD hδ hq (aux_lem_31505 aux_sym_6589 _)))
      (aux_lem_13005 (aux_sym_6589 2 2).1 2))
      (aux_mem_lem_2582 (mul_mem (aux_mem_lem_2372 hD (aux_lem_8715 (aux_sym_6589 1 1).1 (aux_sym_6589 3 3).1)) (aux_mem_lem_253 hD aux_sym_6589)) (aux_sym_6589 2 2).1)

theorem le_of_sum_lem_4 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ aux_sym_9748 (w g)) {u : Fin 4 → F} (hu : aux_sym_10993 R u) (hs : ∑ i, u i = 0)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_8261 D w δ q u k) := by
  unfold aux_sym_5167.aux_sym_6426.aux_sym_8261
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have aux_sym_6589 := aux_lem_31505 hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := aux_mem_lem_1148 hD hδ hq aux_sym_6589 hs' (aux_sym_8036 _) hc
    unfold aux_sym_5167.aux_sym_6426.aux_sym_344
    exact aux_lem_21375 (hw _ (aux_mem_lem_2582 (mul_mem (pow_mem (prod_mem fun i _ => (aux_sym_6589 i i).1.1) 2)
      (pow_mem hE 7)) (aux_sym_6589 0 0).1)) 7
  · simp [aux_sym_8994]

end

end AuxNs1121

theorem AuxNs1121 : auxDef_11888 := by
  intro K F _ _ _ _ _ D u h_step_2799 S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → AuxNs1121.aux_sym_10993 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, h_step_30675, hR⟩ := hF
    exact AuxNs1121.aux_le_lem_7116 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R h_step_30675)
  · obtain ⟨R, h_step_30675, hR⟩ := hF
    exact AuxNs1121.le_of_sum_lem_4 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R h_step_30675) h_step_2799.eq h_step_2799.ne k

end aux_sym_5167.aux_sym_6426
