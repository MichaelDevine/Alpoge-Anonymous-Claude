module

public import Proofs.Measure.MeasureZmodPrime17
import Proofs.Submodule.SubmoduleLinearMapZmod2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {ι : Type}

private def linearMapZmodDef_2 (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem poly_eq_lem_139 (l : ℕ) : linearMapZmodDef_2 p m (Polynomial.X ^ l) = aux_sym_253 l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem poly_eq_of_zmod_lem (f : (ZMod (p ^ (m + 1)))[X]) :
    linearMapZmodDef_2 p m (Polynomial.X * f) = aux_sym_9758 p m (· + 1) (linearMapZmodDef_2 p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, poly_eq_lem_139, aux_eq_lem_4083]

private def aux_sym_407 (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem poly_mem_lem_4 : Polynomial.X - 1 ∈ aux_sym_407 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem aux_sym_8811 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ aux_sym_407 p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem poly_mem_lem_7 : Polynomial.X ^ p ^ m - 1 ∈ aux_sym_407 p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one aux_sym_8811 (SModEq.sub_mem.2 poly_mem_lem_4) m)

omit [Fact p.Prime] in
private theorem eval_eq_zero_of_zmod_lem {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ aux_sym_407 p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (aux_sym_407 p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [aux_sym_407, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem mem_of_zmod_lem_5 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ aux_sym_407 p m ^ n) :
    ∃ G : aux_sym_10453 p m, X.AuxNs5377 Nat.cast G ∧ linearMapZmodDef_2 p m f ∈ G ∧ ∀ v ∈ G, (linearMapZmodDef_2 p m).symm v ∈ aux_sym_407 p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .of_finset_lem_103 (linearMapZmodDef_2 p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (aux_sym_9758 p m (· + 1) - LinearMap.id : aux_sym_7019 p m →ₗ[_] _) (linearMapZmodDef_2 p m g) =
        linearMapZmodDef_2 p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, poly_eq_of_zmod_lem]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (linearMapZmodDef_2 p m g) =
        linearMapZmodDef_2 p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (aux_sym_407 p m)] at hf
    conv at hf => enter [1, 1]; rw [aux_sym_407, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, h_step_36584, aux_sym_6952⟩ := ih hy
    obtain ⟨G', hG', h_step_856, h_step_22639⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (linearMapZmodDef_2 p m).symm v ∈ aux_sym_407 p m ^ n := fun v aux_sym_6589 => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      exact map_add (linearMapZmodDef_2 p m).symm u u' ▸ add_mem (aux_sym_6952 u hu) (h_step_22639 u' hu')
    refine ⟨_, (hG.aux_decl_213 hG').aux_sym_302, ?_, fun v aux_sym_6589 => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left h_step_36584, rfl⟩ ⟨_, Submodule.mem_sup_right h_step_856, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
      rw [← (linearMapZmodDef_2 p m).apply_symm_apply u, ← (linearMapZmodDef_2 p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (aux_sym_407 p m)]
      exact add_mem (Ideal.mul_mem_mul poly_mem_lem_4 (sub u hu)) (Ideal.mul_mem_mul aux_sym_8811 (sub u' hu'))

private theorem aux_lem_26320 : X.AuxNs5377 Nat.cast (aux_sym_251 (aux_sym_253 (p ^ m) - aux_sym_253 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (linearMapZmodDef_2 p m).symm (aux_sym_253 0) = 1 := by rw [← poly_eq_lem_139, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (linearMapZmodDef_2 p m).symm (aux_sym_253 (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← poly_eq_lem_139, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := mem_of_zmod_lem_5 X (m + 1) poly_mem_lem_7
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.aux_sym_23 {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (aux_mem_lem_994 (by simp)) (aux_mem_lem_994 (by simp))⟩) fun v aux_sym_6589 => ?_
  obtain ⟨aux_sym_6589, hs⟩ := aux_sym_6589
  rw [finsuppDef_45, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_eq_zero_of_zmod_lem (sub _ aux_sym_6589)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem AuxNs2134.finsupp_lem_46 {a : ℕ} {v : aux_sym_7019 p m} (h : v a = 1) : X.AuxNs4544 (Finsupp.single a 1) (aux_sym_251 v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.AuxNs4544 (Finsupp.single (p ^ m) 1) (aux_sym_251 (aux_sym_253 (p ^ m) - aux_sym_253 0)) := by
    refine .aux_lem_287 m ((aux_lem_26320 X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact aux_mem_lem_994 (by simp)
    · exact aux_mem_lem_994 (by simp [hq.symm])
  let f : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (aux_sym_253 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have h_step_25654 : ∀ u, f u = u (p ^ m) • aux_sym_253 a - u 0 • v.erase a := fun _ => rfl
  have hf : AuxNs3239 f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [h_step_25654]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using aux_mem_lem_994 (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine aux_iff_lem_612.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra aux_sym_8036
        exact hl' (by simp [hl, aux_sym_8036])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (aux_sym_253 (p ^ m) - aux_sym_253 0) = v := by
    rw [h_step_25654]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((AuxNs5377.aux_lem_27173 (Submodule.fg_span_singleton _) h₁).map hf).aux_sym_6376
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end aux_sym_4249.AuxNs4096
