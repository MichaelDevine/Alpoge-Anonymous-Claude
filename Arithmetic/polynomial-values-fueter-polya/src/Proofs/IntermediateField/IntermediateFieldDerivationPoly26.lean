module

public import Proofs.Polynomial.PolyPowerSeriesAlgHomEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace IntermediateFieldDerivationNs61

open Polynomial IntermediateFieldPolyNs22 PolyPowerSeriesNs2

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def polyFinsetCoeffDef_2 (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem coeff_eq_of_poly_lem_48 (q : L[X]) (n : ℕ) : (polyFinsetCoeffDef_2 δ q).coeff n = δ (q.coeff n) := by
  rw [polyFinsetCoeffDef_2, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem poly_le_lem_157 (q : L[X]) : (polyFinsetCoeffDef_2 δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_eq_of_poly_lem_48, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem aux_sym_93 {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (polyFinsetCoeffDef_2 δ q) := by
  rw [aeval_eq_sum_range, polyFinsetCoeffDef_2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem aeval_eq_of_poly_lem_57 (j : 𝓑.AuxNs73 ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (polyFinsetCoeffDef_2 (P.pd j) q) :=
  aux_sym_93 (P.pd j) (Y.pd j) (Y.alg_hom_fld_35 j) _ (Y.fld_897 j _) q

theorem eq_of_poly_lem_110 (j : 𝓑.AuxNs73 ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (aux_sym_113 𝓑 Y.y a) = aux_sym_113 𝓑 Y.y (fun l => polyFinsetCoeffDef_2 (P.pd j) (a l)) := by
  simp only [aux_sym_113, map_sum, Derivation.leibniz, Y.fld_897, aeval_eq_of_poly_lem_57, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem aux_mem_lem_1232 (j : 𝓑.AuxNs73 ⊕ ι) {f : Y.E} (hf : f ∈ auxDef_10237 Y) : Y.pd j f ∈ auxDef_10237 Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (eq_of_poly_lem_110 Y j a).symm⟩

def aux_sym_5398 (𝔭 : Ideal (auxDef_10237 Y)) (h_step_13091 : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : auxDef_10237 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ auxDef_10237 Y}
  mul_mem' := by
    rintro f g ⟨s, hs, aux_sym_9274⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_step_13091.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : auxDef_10237 Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem aux_sym_9274 hsg
  add_mem' := by
    rintro f g ⟨s, hs, aux_sym_9274⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_step_13091.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : auxDef_10237 Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 aux_sym_9274) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 h_step_13091.ne_top, by
    simp⟩

theorem aux_iff_lem_2026 {𝔭 : Ideal (auxDef_10237 Y)} {h_step_13091 : 𝔭.IsPrime} {f : Y.E} :
    f ∈ aux_sym_5398 Y 𝔭 h_step_13091 ↔ ∃ s : auxDef_10237 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ auxDef_10237 Y := Iff.rfl

theorem aux_mem_lem_2205 {𝔭 : Ideal (auxDef_10237 Y)} (h_step_13091 : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ auxDef_10237 Y) :
    f ∈ aux_sym_5398 Y 𝔭 h_step_13091 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 h_step_13091.ne_top, by simpa using hf⟩

theorem mem_of_ideal_lem_35 (j : 𝓑.AuxNs73 ⊕ ι) {𝔭 : Ideal (auxDef_10237 Y)} (h_step_13091 : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ aux_sym_5398 Y 𝔭 h_step_13091) : Y.pd j f ∈ aux_sym_5398 Y 𝔭 h_step_13091 := by
  obtain ⟨s, hs, aux_sym_9274⟩ := hf
  refine ⟨s * s, h_step_13091.mul_notMem hs hs, ?_⟩
  have e : ((s * s : auxDef_10237 Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (aux_mem_lem_1232 Y j aux_sym_9274)) (mul_mem (aux_mem_lem_1232 Y j s.2) aux_sym_9274)

theorem mem_of_ideal_lem_60 {f : Y.E}
    (h : ∀ (𝔪 : Ideal (auxDef_10237 Y)) (h_step_53203 : 𝔪.IsMaximal), f ∈ aux_sym_5398 Y 𝔪 h_step_53203.isPrime) : f ∈ auxDef_10237 Y := by
  let I : Ideal (auxDef_10237 Y) :=
    { carrier := {s | (s : Y.E) * f ∈ auxDef_10237 Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : auxDef_10237 Y) : Y.E) * f ∈ auxDef_10237 Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : auxDef_10237 Y) : Y.E) * f ∈ auxDef_10237 Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : auxDef_10237 Y) : Y.E) * f ∈ auxDef_10237 Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : auxDef_10237 Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, aux_sym_9274⟩ := h M hM
    exact absurd (hIM aux_sym_9274) hs

theorem aux_ne_lem_18 {p q : 𝓑.AuxNs73 ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u aux_sym_10045
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at aux_sym_10045
      exact ⟨aux_sym_10045, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at aux_sym_10045
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, aux_sym_10045, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.aux_sym_60 ({p}ᶜ : Set (𝓑.AuxNs73 ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem aeval_eq_lem_103 (p : 𝓑.AuxNs73 ⊕ ι) : Y.aux_sym_350 p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [AuxNs447.aux_sym_350]

theorem aux_sym_5673 (p : 𝓑.AuxNs73 ⊕ ι) : Y.aux_sym_350 p ∈ auxDef_10237 Y := aeval_eq_lem_103 Y p ▸ aux_sym_8037 Y _

theorem aux_eq_lem_11506 (p q : 𝓑.AuxNs73 ⊕ ι) : aux_sym_42 Y q ⟨_, aux_sym_5673 Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.aux_sym_350 p, aux_sym_5673 Y p⟩ : auxDef_10237 Y) = ⟨_, aux_sym_8037 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (aeval_eq_lem_103 Y p)
  rw [e, aux_sym_42, aeval_eq_of_poly_lem_61]
  simp

def aux_decl_927 (p : 𝓑.AuxNs73 ⊕ ι) : Ideal (auxDef_10237 Y) := RingHom.ker (aux_sym_42 Y p)

theorem aux_lem_4086 (p : 𝓑.AuxNs73 ⊕ ι) : (aux_decl_927 Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem aux_iff_lem_880 {p : 𝓑.AuxNs73 ⊕ ι} {b : auxDef_10237 Y} : b ∈ aux_decl_927 Y p ↔ aux_sym_42 Y p b = 0 :=
  RingHom.mem_ker

theorem aux_injective_lem_264 : Function.Injective (aux_decl_927 Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, aux_sym_5673 Y p⟩ : auxDef_10237 Y) ∈ aux_decl_927 Y p := by
    rw [aux_iff_lem_880, aux_eq_lem_11506, sub_self]
  rw [hpq, aux_iff_lem_880, aux_eq_lem_11506, sub_eq_zero] at hp
  exact aux_ne_lem_18 (Ne.symm h) hp

theorem aeval_eq_of_poly_alg_hom_lem_4 {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    aux_sym_113 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * aux_sym_113 𝓑 φ a := by
  simp [aux_sym_113, Finset.mul_sum, mul_assoc]

def auxDef_4668 (p : 𝓑.AuxNs73 ⊕ ι) : Y.E := aux_sym_113 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem aux_mem_lem_1339 (p : 𝓑.AuxNs73 ⊕ ι) : auxDef_4668 Y p ∈ auxDef_10237 Y := ⟨_, rfl⟩

theorem aux_lem_31475 (p : 𝓑.AuxNs73 ⊕ ι) : Y.kernel p = auxDef_4668 Y p / Y.aux_sym_350 p := by
  simp [AuxNs447.kernel, auxDef_4668, aux_sym_113, Algebra.smul_def]

theorem aux_eq_lem_12828 (p : 𝓑.AuxNs73 ⊕ ι) : aux_sym_42 Y p ⟨_, aux_mem_lem_1339 Y p⟩ = 1 := by
  refine (eq_of_poly_lem_238 Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (aux_mem_lem_1339 Y p)).trans ?_
  rw [aux_sym_113]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← sum_eq_lem_751 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem alg_hom_eq_lem_148 (p : 𝓑.AuxNs73 ⊕ ι) (b : auxDef_10237 Y) : ∃ c ∈ auxDef_10237 Y,
    (b : Y.E) * auxDef_4668 Y p - algebraMap P.L Y.E (aux_sym_42 Y p b) * auxDef_4668 Y p = Y.aux_sym_350 p * c := by
  set a := aux_sym_313 Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := aux_sym_42 Y p b
  have aux_sym_6589 : v = aux_sym_113 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := polySumDef_19 𝓑 a E - fun l => C v * E l
  have aux_sym_5102 : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [aeval_lem 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, polySumDef_19, eval_finset_sum, E, aux_sym_6589, aux_sym_113,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, aeval_sum_eq_lem_5, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨aux_sym_113 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [aeval_eq_lem_103, ← aeval_eq_of_poly_alg_hom_lem_4]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (aux_sym_5102 _)]
  rw [show δ = polySumDef_19 𝓑 a E - fun l => C v * E l from rfl, aux_eq_lem_357, ← aux_eq_lem_5460, alg_hom_eq_of_poly_lem_15,
    show aux_sym_113 𝓑 Y.y a = b from aux_eq_lem_9371 Y b]
  rfl

end IntermediateFieldDerivationNs61
end AuxNs3019.AuxNs6255
