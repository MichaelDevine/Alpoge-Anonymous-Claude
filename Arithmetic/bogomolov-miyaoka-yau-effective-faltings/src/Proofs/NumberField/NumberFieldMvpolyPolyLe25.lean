import Proofs.NumberField.NumberFieldPlaceMvpoly56

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

namespace AuxNs3657

variable {v : AbsoluteValue aux_sym_7787 ℝ}

theorem aux_lem_504 (aux_sym_6589 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → aux_sym_7787) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem sum_lt_of_finset_lem_13 (aux_sym_6589 : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → aux_sym_7787)
    (h : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans_lt (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def aux_sym_8606 (v : AbsoluteValue aux_sym_7787 ℝ) (f : Polynomial aux_sym_7787) : Prop := ∀ n, v (f.coeff n) ≤ 1

theorem aux_lem_25030 (aux_sym_6589 : IsNonarchimedean v) {f g : Polynomial aux_sym_7787} (hf : aux_sym_8606 v f)
    (hg : aux_sym_8606 v g) : aux_sym_8606 v (f * g) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact aux_lem_504 aux_sym_6589 _ _ zero_le_one fun x _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.nonneg _) (hg _)).trans (hf _)

theorem aux_lem_24824 : aux_sym_8606 v 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

theorem aux_lem_4892 (aux_sym_6589 : IsNonarchimedean v) {x y : aux_sym_7787} (hy : v y = 1)
    (hxy : v (x - y) = 1) : aux_sym_8606 v (Lagrange.basisDivisor x y) := by
  intro n
  rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, map_mul, map_inv₀, hxy, inv_one, one_mul,
    Polynomial.coeff_sub, sub_eq_add_neg]
  refine (aux_sym_6589 _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.coeff_X]
    split_ifs <;> simp
  · rw [map_neg_eq_map, Polynomial.coeff_C]
    split_ifs <;> simp [hy]

theorem finset_coeff_lt_lem (aux_sym_6589 : IsNonarchimedean v) {s : ℕ} {b : Fin s → aux_sym_7787} (hb : auxDef_1205 v b)
    (w : Fin s → aux_sym_7787) (hw : ∀ i, v (w i) < 1) (n : ℕ) :
    v ((Lagrange.interpolate Finset.univ b w).coeff n) < 1 := by
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine sum_lt_of_finset_lem_13 aux_sym_6589 _ _ fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  have h_step_52168 : aux_sym_8606 v (Lagrange.basis Finset.univ b i) := by
    unfold Lagrange.basis
    refine Finset.prod_induction _ (aux_sym_8606 v) (fun _ _ => aux_lem_25030 aux_sym_6589) aux_lem_24824 fun j hj => ?_
    exact aux_lem_4892 aux_sym_6589 (hb.1 j) (hb.2 i j (Finset.ne_of_mem_erase hj).symm)
  exact (mul_le_of_le_one_right (v.nonneg _) (h_step_52168 n)).trans_lt (hw i)

end AuxNs3657

open AuxNs3657 in
theorem AuxNs3657 : auxDef_4864 := by
  intro L F _ _ _ P s r b u η v l hb hu hab hunit a i
  obtain ⟨aux_sym_6589, t, ht, h_step_756⟩ := hab
  have h_step_17229 : ∀ x : F, 0 ≤ l x := fun x => by
    exact l.1.nonneg x
  have hp0 : ((P.p l : ℕ) : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.mpr (P.prime l).ne_zero
  have hvp : v ((P.p l : ℕ) : aux_sym_7787) < 1 := by
    have h := h_step_756 ((P.p l : ℕ) : F)
    rw [up, map_natCast] at h
    rw [h]
    exact Real.rpow_lt_one (h_step_17229 _) (P.lt l) ht
  have hS := hu.fin v aux_sym_6589 (P.p l) (P.prime l) hvp
  have hinj : Set.InjOn b (Finset.univ : Finset (Fin s)) := hb.inj.injOn
  have hw : ∀ k, v (((P.p l : ℕ) : aux_sym_7787) * u a k) < 1 := fun k => hS.unit a k (hunit.1 k)
  have hinv : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (n : ℕ),
      γ ((Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k).coeff n) =
        (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k).coeff n := by
    intro γ n
    have aux_sym_5060 : (Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k).map
        (γ : aux_sym_7787 →+* aux_sym_7787) =
        Lagrange.interpolate Finset.univ b fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ ?_
      · rw [Polynomial.degree_map]
        exact Lagrange.degree_interpolate_lt _ hinj
      · intro j _
        obtain ⟨k, hk⟩ := hb.aux_sym_940 γ.symm j
        have hk' : γ (b k) = b j := by rw [← hk]; simp
        have hk'' : (γ : aux_sym_7787 →+* aux_sym_7787) (b k) = b j := hk'
        rw [← hk'', Polynomial.eval_map, Polynomial.eval₂_at_apply,
          Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ k)]
        simp [hu.aux_sym_2144 γ k j hk' a]
    have h := congrArg (fun f => f.coeff n) aux_sym_5060
    simpa [Polynomial.coeff_map] using h
  have hcoeff : ∀ n, v ((Lagrange.interpolate Finset.univ b
      fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k).coeff n) ≤ v (up (P.π l)) := by
    intro n
    obtain ⟨c, hc⟩ := (L.plain F).2.2.1 _ fun γ => hinv γ n
    have hlt := finset_coeff_lt_lem aux_sym_6589 hunit _ hw n
    rw [← hc, h_step_756] at hlt ⊢
    have hc1 : l c < 1 := lt_of_not_ge fun h1 => (Real.one_le_rpow h1 ht.le).not_gt hlt
    rw [h_step_756]
    exact Real.rpow_le_rpow (h_step_17229 _) (P.top l c hc1) ht.le
  have aux_sym_1515 : v (((P.p l : ℕ) : aux_sym_7787) * u a i) ≤ v (up (P.π l)) := by
    rw [← Lagrange.eval_interpolate_at_node (fun k => ((P.p l : ℕ) : aux_sym_7787) * u a k) hinj
      (Finset.mem_univ i), Polynomial.eval_eq_sum_range]
    refine aux_lem_504 aux_sym_6589 _ _ (v.nonneg _) fun n _ => ?_
    rw [map_mul, map_pow, hunit.1 i, one_pow, mul_one]
    exact hcoeff n
  have hpos : 0 < v ((P.p l : ℕ) : aux_sym_7787) := v.pos hp0
  rw [up, map_div₀, map_natCast, map_div₀, le_div_iff₀ hpos, mul_comm, ← map_mul]
  exact aux_sym_1515

end aux_sym_5167.AuxNs6225.AuxNs9
