import Proofs.Measure.MeasureMvpolyTrace

open MvPolynomial

namespace aux_sym_5167.AuxNs6095

open aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem aux_le_lem_10228 {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : aux_sym_384 dep) :
    1 / (p : ℝ) ^ n ≤ aux_sym_3308 p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [aux_sym_3308]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem aux_le_lem_803 {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : aux_sym_87 dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ aux_sym_377 p 1 a := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : aux_sym_377 p 1 a = ∑ u ∈ a.support, (a u : ℝ) * aux_sym_3308 p u := by
    simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero aux_sym_6589)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ aux_sym_3308 p v := aux_le_lem_10228 hn v
    _ ≤ (a v : ℝ) * aux_sym_3308 p v := le_mul_of_one_le_left (aux_lt_lem_377 v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * aux_sym_3308 p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * aux_sym_3308 p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (aux_lt_lem_377 u).le) (Finsupp.mem_support_iff.2 aux_sym_6589)

variable {K : Type} [Field K]

private theorem aux_mem_lem_963 [Finite ι] (y : aux_sym_3628 p ι K) {Q : AuxStruct4 K dep} {γ : ℝ}
    (h : Q ∈ submoduleDef_45 p dep K 1 γ) : aux_sym_79 dep K y Q ∈ submoduleDef_45 p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine aux_sym_6919.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ submoduleDef_41 p dep K 1 (γ + ε) :=
    aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact aux_iff_lem_1151.1 (aux_mem_lem_2768 (fun _ => zero_le_one) y hQ) a ha

private theorem aux_eq_lem_5186 (y : aux_sym_3628 p ι K) (Q : AuxStruct4 K dep) : aux_sym_79 dep K y (aux_sym_79 dep K (-y) Q) = Q := by
  rw [← aux_eq_lem_2881, add_neg_cancel, aux_eq_lem_9178, AlgHom.id_apply]

private theorem aux_mem_lem_878 {Q : AuxStruct4 K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ submoduleDef_52 p dep K 1 γ) : Q ∈ submoduleDef_80 p dep K 1 θ :=
  aux_iff_lem_549.2 fun a ha => hθ.trans_le (aux_iff_lem_1923.1 h a ha)

private theorem aux_mem_lem_2170 (Q : AuxStruct4 K dep) : Q ∈ submoduleDef_52 p dep K 1 0 :=
  aux_iff_lem_1923.2 fun a _ => aux_le_lem_931 (fun _ => zero_le_one) a

theorem aux_lem_32364 : primeFinsetDef_17 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have aux_sym_3753 : aux_sym_5845 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [aux_sym_5845]
  rw [aux_sym_3753]
  generalize wittDef_21 p (aux_sym_7328 p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = aux_sym_79 dep (aux_sym_7328 p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = aux_sym_79 dep (aux_sym_7328 p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (aux_sym_7328 p) dep y F := by
    rw [hF', constantCoeff_eq, coeff_lem_5, aux_lem_13119, Module.End.one_apply]
  generalize ev (aux_sym_7328 p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : AuxStruct4 (aux_sym_7328 p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := h_step_52427 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have h_step_54639 : u ∈ submoduleDef_52 p dep (aux_sym_7328 p) 1 δ := aux_iff_lem_1923.2 fun a ha => h_step_52427 ▸ aux_le_lem_803 hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨aux_sym_7169, h_step_16007⟩ : ∃ aux_sym_7169 : AuxStruct4 (aux_sym_7328 p) dep, aux_sym_7169 = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : AuxStruct4 (aux_sym_7328 p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have h_step_33499 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * aux_sym_7169 = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * h_step_33499 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * h_step_16007
  obtain ⟨H', h_step_8668⟩ : ∃ H' : AuxStruct4 (aux_sym_7328 p) dep,
      H' = ∑ a ∈ aux_sym_7169.support.filter (fun a => aux_sym_377 p 1 a ≤ x), monomial a (aux_sym_7169.coeff a) := ⟨_, rfl⟩
  obtain ⟨aux_sym_5108, h_step_48405⟩ : ∃ aux_sym_5108 : AuxStruct4 (aux_sym_7328 p) dep,
      aux_sym_5108 = ∑ a ∈ aux_sym_7169.support.filter (fun a => ¬aux_sym_377 p 1 a ≤ x), monomial a (aux_sym_7169.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : aux_sym_7169 = H' + aux_sym_5108 := by
    rw [h_step_8668, h_step_48405, Finset.sum_filter_add_sum_filter_not]
    exact aux_sym_7169.as_sum
  have h_step_47210 : H' ∈ submoduleDef_45 p dep (aux_sym_7328 p) 1 x := h_step_8668 ▸ Submodule.sum_mem _ fun a ha =>
    aux_sym_6919.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have h_step_12352 : aux_sym_5108 ∈ submoduleDef_80 p dep (aux_sym_7328 p) 1 x := h_step_48405 ▸ Submodule.sum_mem _ fun a ha =>
    aux_iff_lem_549.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + aux_sym_5108 * F' := by
    linear_combination (-1 : AuxStruct4 (aux_sym_7328 p) dep) * key + F' * hsplit
  refine ⟨aux_sym_79 dep (aux_sym_7328 p) (-y) H', aux_mem_lem_963 (-y) h_step_47210, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, aux_eq_lem_5186, ← hF', ← hG', e]
  refine Submodule.add_mem _ (aux_mem_lem_878 (hxk.trans_eq (add_zero _).symm)
    (aux_mem_lem_766 (aux_mem_lem_123 h_step_54639 k) (aux_mem_lem_2170 G'))) ?_
  simpa using aux_mem_lem_1528 h_step_12352 (aux_mem_lem_2170 F')

end aux_sym_5167.AuxNs6095
