import Proofs.IntermediateField.IntermediateFieldMatrixDet19
import Proofs.Polynomial.PolyTendstoNhds
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq32
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs462.T
variable {V : ValuationSubring ℂ} {p : ℕ}

def subringComplexDef_10 (V : ValuationSubring ℂ) (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
theorem iff_of_complex_lem_122 {σ : Type} {F : MvPowerSeries σ ℂ} : F ∈ subringComplexDef_10 V σ ↔ aux_sym_4592 V F :=
  ⟨fun ⟨G, e⟩ a => e ▸ (coeff a G).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩
theorem aux_lem_8783 (V : ValuationSubring ℂ) (σ : Type) : ∃ r : subringComplexDef_10 V σ →+* MvPowerSeries σ (IsLocalRing.ResidueField V),
    ∀ F a, coeff a (r F) = IsLocalRing.residue V ⟨_, iff_of_complex_lem_122.1 F.2 a⟩ := by
  let e := RingEquiv.ofBijective (map (σ := σ) V.subtype).rangeRestrict ⟨fun F G h => MvPowerSeries.ext fun a =>
    Subtype.ext (congrArg (coeff a) (congrArg Subtype.val h)), RingHom.rangeRestrict_surjective _⟩
  refine ⟨(map (IsLocalRing.residue V)).comp e.symm.toRingHom, fun F a => ?_⟩
  obtain ⟨G, rfl⟩ := e.surjective F
  exact congrArg (fun H => IsLocalRing.residue V (coeff a H)) (e.symm_apply_apply G)
def aux_sym_27 (V : ValuationSubring ℂ) (σ : Type) := (aux_lem_8783 V σ).choose
theorem aux_lem_21176 (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
theorem local_ring_coeff_eq_lem {σ : Type} (F : subringComplexDef_10 V σ) (a) : coeff a (aux_sym_27 V σ F) = IsLocalRing.residue V ⟨_, iff_of_complex_lem_122.1 F.2 a⟩ :=
  (aux_lem_8783 V σ).choose_spec F a
theorem aux_lem_7964 {σ : Type} (F : subringComplexDef_10 V σ) : aux_sym_27 V σ F = 0 ↔ aux_sym_10453 V F.1 :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun a => by rw [local_ring_coeff_eq_lem, map_zero, aux_lem_21176])
section
variable {σ σ' K : Type} [CommRing K] {j : K →+* ℂ} {F G : MvPowerSeries σ ℂ}
theorem aux_lem_22892 : F ∈ (map j).range ↔ ∀ a, coeff a F ∈ j.range :=
  ⟨fun ⟨G, e⟩ a => ⟨coeff a G, congrArg (coeff a) e⟩, fun h => ⟨fun a => (h a).choose, MvPowerSeries.ext fun a => (h a).choose_spec⟩⟩
theorem aux_eq_lem_4123 [Finite σ] {L : Type} [CommRing L] (j : K →+* L) {a : σ → MvPowerSeries σ' K} (z : ∀ s, constantCoeff (a s) = 0)
    (F : MvPowerSeries σ K) : map j (subst a F) = subst (fun s => map j (a s)) (map j F) :=
  map_subst (hasSubst_of_constantCoeff_zero z) F
theorem mem_of_complex_lem_46 [Finite σ] (i : Function.Injective j) {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0)
    (h : ∀ s, a s ∈ (map j).range) (k : F ∈ (map j).range) : subst a F ∈ (map j).range := by
  choose b e using h
  obtain ⟨F, rfl⟩ := k
  obtain rfl := funext e
  exact ⟨_, aux_eq_lem_4123 j (fun s => i ((z s).trans (map_zero j).symm)) F⟩
theorem aux_lem_32659 (h : aux_sym_10453 V F) : aux_sym_4592 V F := fun a => (V.valuation_le_one_iff _).1 (h a).le
theorem aux_lem_10966 (F : MvPowerSeries σ V) : aux_sym_10453 V (map V.subtype F) ↔ map (IsLocalRing.residue V) F = 0 :=
  (MvPowerSeries.ext_iff.trans (forall_congr' fun a => aux_lem_21176 (coeff a F))).symm
theorem aux_lem_27073 [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0) (h : ∀ s, aux_sym_4592 V (a s)) (k : aux_sym_10453 V F) :
    aux_sym_10453 V (subst a F) := by
  choose b e using fun s => iff_of_complex_lem_122.2 (h s)
  obtain ⟨F, rfl⟩ := iff_of_complex_lem_122.2 (aux_lem_32659 k)
  obtain rfl := funext e
  have z' : ∀ s, constantCoeff (b s) = 0 := fun s => Subtype.ext (z s)
  rw [← aux_eq_lem_4123 _ z', aux_lem_10966, aux_eq_lem_4123 _ z', (aux_lem_10966 F).1 k, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun s => by
    rw [constantCoeff_map, z', map_zero]), map_zero]
theorem aux_lem_2140 (h : aux_sym_10453 V F) (k : aux_sym_4592 V G) : aux_sym_10453 V (F * G) :=
  (aux_lem_7964 ((⟨F, iff_of_complex_lem_122.2 (aux_lem_32659 h)⟩ : subringComplexDef_10 V σ) * ⟨G, iff_of_complex_lem_122.2 k⟩)).1 (by rw [map_mul, (aux_lem_7964 _).2 h, zero_mul])
theorem local_ring_of_prime_lem (hp : p.Prime) (lt : V.valuation p < 1) : CharP (IsLocalRing.ResidueField V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue V), aux_lem_21176]; simpa using lt)
theorem coeff_lt_of_prime_lem (hp : p.Prime) (lt : V.valuation p < 1) (h : aux_sym_4592 V F) {J : σ →₀ ℕ} (d : J.degree = 1) :
    V.valuation (coeff J (F ^ p)) < 1 := by
  classical
  haveI := local_ring_of_prime_lem hp lt
  haveI := Fact.mk hp
  haveI := charP_of_injective_ringHom (C_injective (σ := σ) (R := IsLocalRing.ResidueField V)) p
  refine (aux_lem_21176 _).1 ((local_ring_coeff_eq_lem ((⟨F, iff_of_complex_lem_122.2 h⟩ : subringComplexDef_10 V σ) ^ p) J).symm.trans ?_)
  rw [map_pow]
  generalize aux_sym_27 V σ ⟨F, iff_of_complex_lem_122.2 h⟩ = G
  rw [← add_sub_cancel (C (constantCoeff G)) G, add_pow_char, ← map_pow, map_add, coeff_C, if_neg (by rintro rfl; simp at d), zero_add]
  exact coeff_of_lt_order (lt_of_lt_of_le (by rw [d]; exact_mod_cast hp.one_lt) (le_order_pow_of_constantCoeff_eq_zero p (by simp)))
def aux_sym_2693 (V : ValuationSubring ℂ) := (algebraMap aux_sym_4014 ℂ).comp (V.comap (algebraMap aux_sym_4014 ℂ)).subtype
theorem aux_injective_lem_302 : Function.Injective (aux_sym_2693 V) := Subtype.val_injective.comp Subtype.val_injective
theorem aux_lem_8092 : F ∈ (map (aux_sym_2693 V)).range ↔ aux_sym_4592 V F ∧ ∀ a, coeff a F ∈ aux_sym_4014 := aux_lem_22892.trans
  ⟨fun h => ⟨fun a => let ⟨y, e⟩ := h a; e ▸ y.2, fun a => let ⟨y, e⟩ := h a; e ▸ y.1.2⟩, fun h a => ⟨⟨⟨_, h.2 a⟩, h.1 a⟩, rfl⟩⟩
theorem aux_eq_lem_6123 (h : F ∈ (map (aux_sym_2693 V)).range) (u : V.valuation (constantCoeff F) = 1) : ∃ G ∈ (map (aux_sym_2693 V)).range, F * G = 1 := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((ValuationSubring.valuation_eq_one_iff _ (constantCoeff F)).2
    ((aux_iff_lem_1376 _ (constantCoeff F).2).2 fun l => u.not_lt ((comap_iff_of_ring_hom_lem_10 V _ _).1 l)))).exists_right_inv
  exact ⟨_, ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
end
theorem aux_sym_9431 {n : ℕ} : n ≠ 0 → V.valuation n < 1 → ∃ p : ℕ, p.Prime ∧ V.valuation p < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => simp
  | prime p h => exact fun _ l => ⟨p, h, l⟩
  | mul a b i j =>
    intro n l
    by_cases c : V.valuation a < 1
    · exact i (left_ne_zero_of_mul n) c
    · exact j (right_ne_zero_of_mul n) (by rwa [Nat.cast_mul, map_mul, (aux_iff_lem_1376 V (natCast_mem V a)).2 c, one_mul] at l)
theorem aux_lem_9171 : complexCoeffDef_5 := by
  classical
  intro V r F d d0 q h
  obtain ⟨G, g⟩ : ∃ G : MvPowerSeries (Fin r) ℂ, ∀ a, coeff a G = if coeff a F ∈ V then coeff a F else 0 := ⟨fun a => _, fun _ => rfl⟩
  have g1 : G ∈ subringComplexDef_10 V _ := iff_of_complex_lem_122.2 fun a => by rw [g]; split_ifs with c; exacts [c, zero_mem _]
  by_contra n
  obtain ⟨a, e⟩ := exists_finsupp_eq_lexOrder_of_ne_zero (φ := F - G) fun z => n (sub_eq_zero.1 z ▸ iff_of_complex_lem_122.1 g1)
  obtain ⟨b, e'⟩ := exists_finsupp_eq_lexOrder_of_ne_zero d0
  have c0 := coeff_ne_zero_of_lexOrder e.symm
  have c1 : coeff a F ∉ V := fun c => c0 (by rw [map_sub, g, if_pos c, sub_self])
  have c2 : coeff a (F - G) = coeff a F := by rw [map_sub, g, if_neg c1, sub_zero]
  have k : ∀ n : ℕ, ∃ t : Fin r →₀ ℕ, lexOrder (d * (F - G) ^ n) = toLex t ∧ coeff t (d * (F - G) ^ n) = coeff b d * coeff a F ^ n := fun n => by
    induction n with
    | zero => exact ⟨b, by simpa using e', by simp⟩
    | succ n i =>
      obtain ⟨t, i, i'⟩ := i
      exact ⟨t + a, by rw [pow_succ, ← mul_assoc, lexOrder_mul, i, e]; rfl,
        by rw [pow_succ, ← mul_assoc, coeff_mul_of_add_lexOrder i e, i', c2, pow_succ, mul_assoc]⟩
  have al := (mem_algebraicClosure_iff.1 (q a).1).inv
  have l : V.valuation (coeff a F)⁻¹ < 1 := (aux_sym_236 V).2 (.inr (by rwa [inv_inv]))
  obtain ⟨N, aux_sym_3759, aux_sym_8466⟩ := aux_sym_9078.aux_sym_6397.aux_ne_zero_lem_712 V al (inv_ne_zero (c2 ▸ c0)) l
  obtain ⟨p, hp, lt⟩ := aux_sym_9431 aux_sym_3759 aux_sym_8466
  obtain ⟨n, s⟩ := aux_decl_198 hp V lt (mem_algebraicClosure_iff.1 (q b).2) al (coeff_ne_zero_of_lexOrder e'.symm) l
  obtain ⟨t, -, i⟩ := k n
  have : d * (F - G) ^ n ∈ subringComplexDef_10 V _ := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact sum_mem fun i _ => by
      rw [← mul_assoc, ← mul_assoc]; exact mul_mem (mul_mem (iff_of_complex_lem_122.2 (h i)) (pow_mem (neg_mem g1) _)) (natCast_mem _ _)
  have := (V.valuation_le_one_iff _).2 (iff_of_complex_lem_122.1 this t)
  rw [i, map_mul, map_pow, ← le_div_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (c2 ▸ c0))) n), one_div, ← inv_pow, ← map_inv₀] at this
  exact s.not_ge this
theorem iff_of_prime_lem_19 (hp : p.Prime) (lt : V.valuation p < 1) : ∃ v : AbsoluteValue aux_sym_4014 ℝ, IsNonarchimedean v ∧
    ∀ a : aux_sym_4014, (v a ≤ 1 ↔ a.1 ∈ V) ∧ (v a < 1 ↔ V.valuation a.1 < 1) := by
  let w := V.valuation.comap (algebraMap aux_sym_4014 ℂ)
  haveI : w.IsNontrivial := ⟨p, by simp [hp.ne_zero], by simpa [w] using lt.ne⟩
  obtain ⟨h⟩ := (Valuation.nonempty_rankOne_iff_mulArchimedean (v := w)).2 ⟨fun x y l => by
    obtain ⟨a, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ x
    obtain ⟨b, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ y
    change ∃ n : ℕ, w.restrict a ≤ w.restrict b ^ n
    replace l : 1 < w b := not_le.1 fun c => l.not_ge (w.restrict_le_one_iff.2 c)
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨0, by simp⟩
    obtain ⟨n, s⟩ := aux_decl_198 hp V lt (mem_algebraicClosure_iff.1 a.2).inv (mem_algebraicClosure_iff.1 b.2).inv
      (inv_ne_zero fun z => a0 (Subtype.ext z)) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)
    refine ⟨n, ?_⟩
    rw [← map_pow, w.restrict_le_iff, map_pow]
    rw [map_inv₀, map_inv₀, inv_pow] at s
    exact ((inv_lt_inv₀ (pow_pos (zero_lt_one.trans l) n) (zero_lt_iff.2 ((map_ne_zero w).2 a0))).1 s).le⟩
  let u := w.restrict.map h.hom' h.strictMono'.monotone
  have aux_sym_2268 : ∀ a b, (u (a + b) : ℝ) ≤ max (u a : ℝ) (u b) := fun a b => by exact_mod_cast u.map_add a b
  refine ⟨⟨⟨fun a => u a, fun a b => by simp⟩, fun a => (u a).2, fun a => by simp, fun a b => (aux_sym_2268 a b).trans
    (max_le_add_of_nonneg (u a).2 (u b).2)⟩, aux_sym_2268, fun a => ⟨?_, ?_⟩⟩
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) ≤ 1 ↔ _
    rw [NNReal.coe_le_one, ← map_one h.hom', h.strictMono'.le_iff_le, w.restrict_le_one_iff]; exact V.valuation_le_one_iff _
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) < 1 ↔ _
    rw [NNReal.coe_lt_one, ← map_one h.hom', h.strictMono'.lt_iff_lt, w.restrict_lt_one_iff]; rfl
theorem aux_sym_6114 (hp : p.Prime) (lt : V.valuation p < 1) {n N : ℕ} {a : Fin n → MvPowerSeries (Fin n) ℂ} (a0 : ∀ s, constantCoeff (a s) = 0)
    (a1 : ∀ s, a s ∈ (map (aux_sym_2693 V)).range ∧ ∀ J, J.degree = 1 → V.valuation (coeff J (a s)) < 1) {ι : Type} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) ℂ} {A : ι → ι → MvPowerSeries (Fin n) ℂ} (f1 : ∀ i J, coeff J (f i) ∈ aux_sym_4014)
    (A1 : ∀ i j J, coeff J (A i j) ∈ aux_sym_4014 ∧ p ^ N * coeff J (A i j) ∈ V) (e : ∀ i, f i = ∑ j, A i j * subst a (f j)) (i : ι)
    {S : Type} [CommRing S] (s : S →+* MvPowerSeries (Fin n) ℂ) (s1 : ∀ y, s y ∈ (map (aux_sym_2693 V)).range) (t : s.IsIntegralElem (f i)) :
    aux_sym_4592 V (f i) := by
  obtain ⟨v, aux_sym_2268, aux_sym_6589⟩ := iff_of_prime_lem_19 hp lt
  let q := map (σ := Fin n) (algebraMap aux_sym_4014 ℂ)
  have aux_sym_2212 : Function.Injective q := fun F G h => MvPowerSeries.ext fun J => Subtype.ext (congrArg (coeff J) h)
  have l : ∀ F : MvPowerSeries (Fin n) ℂ, (∀ J, coeff J F ∈ aux_sym_4014) → F ∈ q.range := fun F h => aux_lem_22892.2 fun J => ⟨⟨_, h J⟩, rfl⟩
  choose a' aux_sym_10896 using fun s => l _ (aux_lem_8092.1 (a1 s).1).2
  choose f' aux_sym_2110 using fun i => l _ (f1 i)
  choose A' eA using fun i j => l _ fun J => (A1 i j J).1
  obtain rfl := funext aux_sym_10896
  obtain rfl := funext aux_sym_2110
  obtain rfl := funext₂ eA
  have z : ∀ s, constantCoeff (a' s) = 0 := fun s => Subtype.ext (a0 s)
  haveI : Finite {J : Fin n →₀ ℕ | J.degree = 1} := ((Finsupp.finite_of_degree_le (σ := Fin n) 1).subset fun J (h : J.degree = 1) => h.le).to_subtype
  obtain ⟨ε, h_step_49238, h_step_35845⟩ : ∃ ε < 1, ∀ k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1}, v (coeff k.2.1 (a' k.1)) ≤ ε := by
    obtain _ | _ := isEmpty_or_nonempty (Fin n × {J : Fin n →₀ ℕ | J.degree = 1})
    · exact ⟨0, one_pos, isEmptyElim⟩
    · obtain ⟨k, h⟩ := Finite.exists_max fun k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1} => v (coeff k.2.1 (a' k.1))
      exact ⟨_, (aux_sym_6589 _).2.2 ((a1 _).2 _ k.2.2), h⟩
  have p0 : 0 < v (p ^ N) := v.pos (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
  obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := t
  obtain ⟨Q, aux_sym_9284, -, aux_sym_4884⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := q) (P.map s)).2
    fun k => by rw [Polynomial.coeff_map]; exact l _ (aux_lem_8092.1 (s1 _)).2) (aux_sym_918.map s)
  refine fun J => (aux_sym_6589 _).1.1 (coeff_le_of_poly_eval_lem aux_sym_2268 (fun ρ h0 h1 => (aux_le_lem_3273 aux_sym_2268 h0 h1 z h_step_49238 (fun s J => ⟨(aux_sym_6589 _).1.2 ((aux_lem_8092.1 (a1 s).1).1 J),
    fun d => h_step_35845 (s, ⟨J, d⟩)⟩) (C := 1 / v (p ^ N)) (A := A') (fun i j J => (le_div_iff₀' p0).2 (by
      rw [← map_mul]; exact (aux_sym_6589 _).1.2 (by push_cast; exact (A1 i j J).2))) fun i => aux_sym_2212 ((e i).trans (by
        simp only [map_sum, map_mul, q, aux_eq_lem_4123 _ z]))).imp fun _ h => h i) aux_sym_4884 (fun k J => (aux_sym_6589 _).1.2 ?_) (aux_sym_2212 ?_) J)
  · have := (aux_lem_8092.1 (s1 (P.coeff k))).1 J
    rwa [← Polynomial.coeff_map, ← aux_sym_9284, Polynomial.coeff_map] at this
  · rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, aux_sym_9284, Polynomial.eval_map, aux_sym_3199, map_zero]

end aux_sym_6671.aux_sym_3000.P
