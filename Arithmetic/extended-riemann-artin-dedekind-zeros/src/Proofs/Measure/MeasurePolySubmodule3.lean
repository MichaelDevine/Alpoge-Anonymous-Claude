module

public import Proofs.Measure.MeasureZmodPrime81
import Proofs.Submodule.SubmoduleLinearMapZmod12

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

private def linearMapZmodDef_2 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem poly_eq_lem_139 (l : ℕ) : linearMapZmodDef_2 p m (Polynomial.X ^ l) = aux_sym_253 l := by
  simpa [linearMapZmodDef_2, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem poly_eq_of_zmod_lem (f : (ZMod (p ^ (m + 1)))[X]) :
    linearMapZmodDef_2 p m (Polynomial.X * f) = aux_sym_9758 p m (· + 1) (linearMapZmodDef_2 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, poly_eq_lem_139, poly_eq_lem_139, map_smul, aux_eq_lem_4083]

private def aux_sym_407 (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem poly_mem_lem_4 : Polynomial.X - 1 ∈ aux_sym_407 p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem aux_sym_8811 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ aux_sym_407 p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem poly_mem_lem_7 : Polynomial.X ^ p ^ m - 1 ∈ aux_sym_407 p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 poly_mem_lem_4).pow_pow_add_one aux_sym_8811 m)

omit [Fact p.Prime] in
private theorem eval_eq_zero_of_zmod_lem {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ aux_sym_407 p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (aux_sym_407 p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [aux_sym_407, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem mem_of_zmod_lem_5 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ aux_sym_407 p m ^ n) :
    ∃ G : aux_sym_10453 p m, X.AuxNs5377 Nat.cast G ∧ linearMapZmodDef_2 p m f ∈ G ∧
      ∀ v ∈ G, (linearMapZmodDef_2 p m).symm v ∈ aux_sym_407 p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨finsuppDef_45 p m (linearMapZmodDef_2 p m f).support, AuxNs2134.AuxNs5377.of_finset_lem_103 _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (aux_sym_407 p m) n] at hf
    nth_rw 1 [aux_sym_407] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, h_step_55440, h_step_22868⟩ := ih hy
    obtain ⟨G', hG', h_step_21571, h_step_30098⟩ := ih hz
    have h_step_35702 : ∀ u ∈ G ⊔ G', (linearMapZmodDef_2 p m).symm u ∈ aux_sym_407 p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (h_step_22868 g hg) (h_step_30098 g' hg')
    have e₁ : ∀ s, linearMapZmodDef_2 p m ((Polynomial.X - 1) * s) =
        (aux_sym_9758 p m (· + 1) - LinearMap.id : aux_sym_7019 p m →ₗ[_] _) (linearMapZmodDef_2 p m s) := by
      simp [sub_mul, poly_eq_of_zmod_lem]
    have e₂ : ∀ s, linearMapZmodDef_2 p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] _)
          (linearMapZmodDef_2 p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.aux_decl_213 hG').aux_sym_302, ?_, fun v aux_sym_6589 => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left h_step_55440))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right h_step_21571))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      rw [pow_succ' (aux_sym_407 p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (linearMapZmodDef_2 p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul poly_mem_lem_4 (h_step_35702 u hu)
      · rw [← (linearMapZmodDef_2 p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul aux_sym_8811 (h_step_35702 u' hu')

private theorem aux_lem_26320 : X.AuxNs5377 Nat.cast (aux_sym_251 (aux_sym_253 (p ^ m) - aux_sym_253 0)) := by
  obtain ⟨G, hG, hf, aux_sym_6589⟩ := mem_of_zmod_lem_5 X (m + 1) poly_mem_lem_7
  have aux_sym_4960 : ∀ l, (linearMapZmodDef_2 p m).symm (aux_sym_253 l) = Polynomial.X ^ l := fun l =>
    (linearMapZmodDef_2 p m).symm_apply_eq.2 (poly_eq_lem_139 l).symm
  convert hG.aux_sym_23 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨h_step_6200, h_step_36671⟩ => ?_
  · rwa [map_sub, poly_eq_lem_139, ← pow_zero Polynomial.X, poly_eq_lem_139] at hf
  · exact sub_mem (aux_mem_lem_994 (by simp)) (aux_mem_lem_994 (by simp))
  rw [SetLike.mem_coe, finsuppDef_45, Finsupp.supported_eq_span_single, Set.image_pair] at h_step_36671
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h_step_36671
  have h0 := eval_eq_zero_of_zmod_lem (aux_sym_6589 _ h_step_6200)
  simp only [map_add, map_smul, aux_sym_4960, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem AuxNs2134.finsupp_lem_46 {a : ℕ} {v : aux_sym_7019 p m} (h : v a = 1) : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_251 v) := by
  refine AuxNs2134.AuxNs4544.aux_lem_287 m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (aux_sym_253 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : AuxNs3239 f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => aux_iff_lem_612.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (aux_sym_251 (aux_sym_253 (p ^ m) - aux_sym_253 0)).map f = aux_sym_251 v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((aux_lem_26320 X).map hf).aux_sym_6376

end aux_sym_4249.AuxNs4096
