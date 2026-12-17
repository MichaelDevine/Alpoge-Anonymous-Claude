module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs2543
namespace AuxNs1490
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem aux_eq_lem_6292 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : aux_sym_3199) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem aux_eq_lem_4406 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : aux_sym_3199) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem aux_eq_zero_lem_3 (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem coeff_eq_lem_195 (F : aux_sym_3199) (n : ℕ) : (aux_decl_278 F).coeff n = derivative (F.coeff n) := by
  rw [aux_decl_278, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem aux_eq_lem_9432 (F G : aux_sym_3199) : aux_decl_278 (F + G) = aux_decl_278 F + aux_decl_278 G := by
  ext1 n; simp [coeff_eq_lem_195]

theorem eq_of_poly_lem_58 (n : ℕ) (c : ℚ[X]) : aux_decl_278 (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [coeff_eq_lem_195, coeff_monomial]; split_ifs <;> simp

theorem eq_of_derivation_lem_493 (D : Derivation ℚ M M) (u v : M) (F : aux_sym_3199) :
    D (aevalAeval u v F) = aevalAeval u v (aux_decl_278 F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, aux_eq_lem_9432, hp, hq]; ring
  | monomial n c =>
    rw [eq_of_poly_lem_58, aux_eq_lem_6292, aux_eq_lem_6292, aux_eq_lem_6292]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem mem_of_poly_lem_8 {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem aux_lt_lem_1337 {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem aux_eq_lem_16560 (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def subalgebraDef (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem aux_mem_lem_2049 (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (aux_sym_6589 : v ∈ O) (F : aux_sym_3199) :
    aevalAeval u v F ∈ O := by
  have h := aux_eq_lem_4406 (subalgebraDef O hQ).val (⟨u, hu⟩ : subalgebraDef O hQ) ⟨v, aux_sym_6589⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : subalgebraDef O hQ) ⟨v, aux_sym_6589⟩ F).2

theorem aux_lt_lem_220 (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : aux_sym_3199) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : subalgebraDef O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : subalgebraDef O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : subalgebraDef O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : subalgebraDef O hQ) ⟨b, hb⟩ F, aux_eq_lem_6292,
      aux_eq_lem_6292]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : subalgebraDef O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(subalgebraDef O hQ).val) hk
  simp only [map_sub, map_mul, aux_eq_lem_4406, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact aux_lt_lem_1337 O k.2 hab

theorem lt_of_alg_hom_lem_19 [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using aux_sym_8036 _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : AuxNs1909 M) (O : ValuationSubring M)

theorem aux_lem_23226 : P.aux_sym_368 O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem aux_lem_26204 {φ ψ : M} (h₁ : P.aux_sym_368 O φ) (h₂ : P.aux_sym_368 O ψ) :
    P.aux_sym_368 O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem aux_lem_13144 {c u v : M} (hc : O.valuation c < 1) :
    P.aux_sym_368 O (c * (P.aux_sym_211 u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem sum_mem_of_finset_lem_69 {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.aux_sym_368 O (f i)) :
    P.aux_sym_368 O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_23226 P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aux_lem_26204 P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem eval_sum_eq_of_poly_lem_8 [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have h_step_8216 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have h_step_42386 : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) h_step_42386
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), h_step_8216] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, h_step_8216]
  simp only [id]
  ring

theorem aux_sym_365 (hS : AuxNs46) : auxDef_11051 := by
  classical
  intro M _ _ _ P O G A hG aux_sym_4595 hadj hQ h_step_31574
  obtain ⟨h_step_11985, h_step_14724, h_step_30563, h_step_44911⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have aux_sym_398 : ∀ (u : M) (F : aux_sym_3199),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => aux_eq_lem_6292 _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := aux_eq_zero_lem_3 P.D₁ ⟨w, hw, h0⟩
    rw [h_step_11985] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG aux_sym_4595
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have h_step_43943 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [aux_sym_398, hg, derivative_map]
  have aux_sym_5102 : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (aux_decl_278 G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have h_step_41509 : aevalAeval P.x ρ G = 0 := (aux_sym_398 ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := eq_of_derivation_lem_493 P.D₁ P.x ρ G
    have h2 := eq_of_derivation_lem_493 P.D₂ P.x ρ G
    rw [h_step_41509, map_zero, h_step_11985, mul_one, h_step_43943] at h1
    rw [h_step_41509, map_zero, h_step_30563, mul_zero, zero_add, h_step_43943] at h2
    exact ⟨h_step_41509, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (aux_sym_5102 _ h).2.2.1
    rw [h_step_44911] at h2
    exact one_ne_zero h2
  have aux_sym_8921 : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.aux_sym_368 O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [aux_sym_398, aux_sym_398, ← ha, ← hg, eval_sum_eq_of_poly_lem_8 hgm hsep aux_sym_8921 hy]
  refine sum_mem_of_finset_lem_69 P O _ _ fun ρ hρ => ?_
  have h_step_22640 : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨h_step_41509, hd, h_step_56127, himp⟩ := aux_sym_5102 ρ h_step_22640
  have h_step_42386 : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, h_step_56127] at h_step_44911
    exact zero_ne_one h_step_44911
  have h_step_46942 : aevalAeval P.x ρ A = a.eval ρ := by rw [aux_sym_398, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx h_step_41509
    rw [h_step_46942, h_step_43943] at hc
    have hj : P.aux_sym_211 P.x (P.y - ρ) = 1 := by simp [AuxNs1909.aux_sym_211, h_step_11985, h_step_30563, h_step_44911, h_step_56127]
    convert aux_lem_13144 P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have aux_sym_8159 : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using aux_mem_lem_2049 O hQ hx hx (C c)
  obtain ⟨n, hn, h_step_48820⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [aux_sym_311] using h_step_31574
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (aux_sym_8159 n)) h_step_48820
  obtain ⟨α, hα, h_step_2897⟩ := lt_of_alg_hom_lem_19 O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        aux_eq_lem_16560 O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have h_step_50855 : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp h_step_2897.le
    simpa using O.sub_mem hx h
  have h_step_49239 : ρ ∈ O :=
    mem_of_poly_lem_8 hgm (fun k => by simpa [hg, coeff_map] using aux_sym_8159 (G.coeff k)) h_step_22640
  obtain ⟨β, hβ, h_step_44508⟩ := lt_of_alg_hom_lem_19 O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← aux_eq_lem_6292, ← sub_zero (aevalAeval α ρ G), ← h_step_41509]
      exact aux_lt_lem_220 O hQ h_step_50855 hx h_step_49239 (by rw [← Valuation.map_neg, neg_sub]; exact h_step_2897) G)
  obtain ⟨p', q', r', h_step_27032⟩ := aux_sym_4595
  have hk := congrArg (aevalAeval P.x ρ) h_step_27032
  simp only [map_add, map_mul, map_one, h_step_41509, mul_zero, add_zero, h_step_43943] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.aux_sym_211 (P.x - α) (P.y - ρ) = 1 := by
    simp [AuxNs1909.aux_sym_211, h_step_11985, h_step_30563, h_step_44911, h_step_56127, aux_eq_zero_lem_3 P.D₁ hα, aux_eq_zero_lem_3 P.D₂ hα]
  have e2 : P.aux_sym_211 (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [AuxNs1909.aux_sym_211, h_step_14724, h_step_44911, h_step_56127, aux_eq_zero_lem_3 P.D₁ hβ, aux_eq_zero_lem_3 P.D₂ hβ]
  have h_step_24730 : P.x - α ≠ 0 := fun h => by
    have h1 := aux_eq_zero_lem_3 P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [h_step_11985] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.aux_sym_211 (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.aux_sym_211 (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases h_step_46439 : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp h_step_46439]; exact aux_eq_zero_lem_3 P.D₁ hβ
      rw [h_step_46439, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have h_step_15612 : a.eval ρ ∈ O := h_step_46942 ▸ aux_mem_lem_2049 O hQ hx h_step_49239 A
  refine aux_lem_26204 P O (aux_lem_13144 P O ?_) (aux_lem_13144 P O ?_)
  · exact aux_lt_lem_1337 O (mul_mem h_step_15612 (aux_mem_lem_2049 O hQ hx h_step_49239 q')) h_step_2897
  · rw [Valuation.map_neg]
    exact aux_lt_lem_1337 O (mul_mem h_step_15612 (aux_mem_lem_2049 O hQ hx h_step_49239 p')) h_step_44508

end AuxNs1490

theorem aux_sym_4768 : AuxNs1490 := AuxNs1490.aux_sym_365

end aux_sym_5167.AuxNs288.AuxNs2543
