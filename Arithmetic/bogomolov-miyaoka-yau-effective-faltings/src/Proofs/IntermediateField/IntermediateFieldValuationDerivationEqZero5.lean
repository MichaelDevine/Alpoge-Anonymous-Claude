import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe8

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1199
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs2047
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] {R : Subring K}
  {f z : L} {G : K[X][Y]} (E : AuxNs4661 f z R G)
include E

theorem aux_sym_196 : aevalAeval f z G = 0 := (E.ker G).2 dvd_rfl

theorem aux_decl_310 {p : K[X][Y]} (hp : p ∈ aux_sym_2937 R) (h : aevalAeval f z p = 0) : ∃ q ∈ aux_sym_2937 R, p = G * q := by
  obtain ⟨q, rfl⟩ := (E.ker p).1 h
  exact ⟨q, aux_mem_lem_55 E.mem E.monic hp, rfl⟩

theorem aux_ne_zero_lem_253 (hf : Transcendental K f) : aevalAeval f z (derivative G) ≠ 0 := fun e => by
  have := aux_lem_9664 hf
  have n : G.natDegree ≠ 0 := E.degree ▸ finrank_pos.ne'
  exact n (derivative_eq_zero.1
    (eq_zero_of_dvd_of_natDegree_lt ((E.ker _).1 e) (natDegree_derivative_lt n)))

theorem aux_lem_25412 : AuxNs4661 f z ⊤ G := ⟨coeff_iff_lem_5.2 fun _ _ => trivial, E.monic, E.degree, E.ker, E.top⟩

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (hA : ∀ y ∈ gen R {f, z}, v y ≤ 1)
  {s w r : L} {a c : K}
include hA

omit E in
theorem small {x : L} (h : v x < 1) {p : K[X][Y]} (hp : p ∈ aux_sym_2937 R) : v (x * aevalAeval f z p) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h (hA _ (aux_mem_lem_1421 hp))

theorem eq_of_alg_hom_lem_148 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (f - algebraMap K L a) = (z - algebraMap K L c) * w) : v (aevalAeval f z (aux_decl_278 G)) = 1 := by
  replace hs := aux_lem_16876 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := aux_lem_16876 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := aux_decl_310 E (sub_mem (mul_mem hs (sub_mem aux_mem_lem_1690 (poly_mem_lem_19 ha)))
    (mul_mem (sub_mem poly_mem_lem_18 (poly_mem_lem_19 hc)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (aux_decl_278 p)) k
  simp only [aux_eq_lem_4309, aux_eq_lem_13450, aux_lem_11118, poly_eq_zero_lem_16, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, aux_sym_196 E] at k
  refine (hA _ (aux_mem_lem_1421 (aux_mem_lem_143 E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h1 (aux_mem_lem_143 hs))) (small v hA h2 (aux_mem_lem_143 hw)) using 2
  linear_combination k

theorem eq_of_alg_hom_lem_227 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R) (u : v s = 1)
    (h1 : v (f - algebraMap K L a) < 1) (h2 : v (z - algebraMap K L c) < 1)
    (e : s * (z - algebraMap K L c) = (f - algebraMap K L a) * w) : v (aevalAeval f z (derivative G)) = 1 := by
  replace hs := aux_lem_16876 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := aux_lem_16876 hw
  obtain ⟨w, hw, rfl⟩ := hw
  obtain ⟨q, hq, k⟩ := aux_decl_310 E (sub_mem (mul_mem hs (sub_mem poly_mem_lem_18 (poly_mem_lem_19 hc)))
    (mul_mem (sub_mem aux_mem_lem_1690 (poly_mem_lem_19 ha)) hw))
    (by simpa only [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative p)) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, map_one, map_zero, aux_sym_196 E] at k
  refine (hA _ (aux_mem_lem_1421 (aux_mem_lem_2603 E.mem))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_add_lt (v.map_sub_lt (small v hA l hq) (small v hA h2 (aux_mem_lem_2603 hs))) (small v hA h1 (aux_mem_lem_2603 hw)) using 2
  linear_combination k

theorem eq_of_alg_hom_lem_165 (hs : s ∈ gen R {f, z}) (hw : w ∈ gen R {f, z}) (hr : r ∈ gen R {f, z}) (ha : a ∈ R) (hc : c ∈ R)
    (u : v (2 * s) = 1) (h1 : v (f - algebraMap K L a) < 1) (h2 : v z < 1) (h3 : v (algebraMap K L c) < 1)
    (e : s * z * z = (f - algebraMap K L a) * w + algebraMap K L c * r) (h4 : v (aevalAeval f z (derivative G)) < 1) :
    v (aevalAeval f z (derivative (derivative G))) = 1 := by
  replace hs := aux_lem_16876 hs
  obtain ⟨s, hs, rfl⟩ := hs
  replace hw := aux_lem_16876 hw
  obtain ⟨w, hw, rfl⟩ := hw
  replace hr := aux_lem_16876 hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨q, hq, k⟩ := aux_decl_310 E (sub_mem (mul_mem (mul_mem hs poly_mem_lem_18) poly_mem_lem_18)
    (add_mem (mul_mem (sub_mem aux_mem_lem_1690 (poly_mem_lem_19 ha)) hw) (mul_mem (poly_mem_lem_19 hc) hr)))
    (by simpa only [map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C, sub_eq_zero] using e)
  replace k := congrArg (fun p => aevalAeval f z (derivative (derivative p))) k
  simp only [derivative_mul, map_sub, map_mul, map_add, aevalAeval_C, aevalAeval_Y, aeval_X, aeval_C,
    derivative_X, derivative_C, derivative_one, map_one, map_zero, aux_sym_196 E] at k
  refine (hA _ (aux_mem_lem_1421 (aux_mem_lem_2603 (aux_mem_lem_2603 E.mem)))).antisymm (not_lt.1 fun l => u.not_lt ?_)
  convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (small v hA l hq) (small v hA h4 (add_mem (aux_mem_lem_2603 hq) (aux_mem_lem_2603 hq))))
    (v.map_add_lt (small v hA h1 (aux_mem_lem_2603 (aux_mem_lem_2603 hw))) (small v hA h3 (aux_mem_lem_2603 (aux_mem_lem_2603 hr)))))
    (small v hA h2 (add_mem (mul_mem (aux_mem_lem_2603 (aux_mem_lem_2603 hs)) poly_mem_lem_18) (nsmul_mem (aux_mem_lem_2603 hs) 4))) using 2
  simp only [map_add, map_mul, map_natCast, aevalAeval_Y, nsmul_eq_mul]
  push_cast
  linear_combination k

end

theorem aux_sym_7162 (hf : Transcendental K f) (d : Derivation K L L) (P : aux_sym_360 K L) (h1 : P.1 f ≤ 1) (h2 : P.1 z ≤ 1)
    (h : ∀ x, P.1 x ≤ 1 → ∃ s ∈ gen (⊤ : Subring K) {f, z}, P.1 s = 1 ∧ s * x ∈ gen (⊤ : Subring K) {f, z}) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  replace E := aux_lem_25412 E
  have hA : ∀ y ∈ gen (⊤ : Subring K) {f, z}, P.1 y ≤ 1 := (aux_lem_7105 (C := P.1.valuationSubring.toSubring)).2
    ⟨fun a _ => alg_hom_le_lem_19 P a, by rintro _ (rfl | rfl); exacts [h1, h2]⟩
  have n := aux_ne_zero_lem_253 E hf
  have k := aux_decl_49 (f := f) (z := z) d G
  rw [aux_sym_196 E, map_zero] at k
  set θ := d f / aevalAeval f z (derivative G)
  have e1 : d f = aevalAeval f z (derivative G) * θ := (mul_div_cancel₀ _ n).symm
  have e2 : d z = -(aevalAeval f z (aux_decl_278 G) * θ) := mul_left_cancel₀ n (by rw [e1] at k; linear_combination -k)
  have le (y) (hy : y ∈ gen (⊤ : Subring K) {f, z}) : P.1 (d y) ≤ P.1 θ := by
    obtain ⟨p, hp, rfl⟩ := aux_lem_16876 hy
    have : d (aevalAeval f z p) = aevalAeval f z (aux_decl_278 p * derivative G - derivative p * aux_decl_278 G) * θ := by
      rw [aux_decl_49, e1, e2, map_sub, map_mul, map_mul]; ring
    rw [this, map_mul]
    exact mul_le_of_le_one_left' (hA _ (aux_mem_lem_1421 (coeff_iff_lem_5.2 fun _ _ => trivial)))
  refine le_antisymm ?_ ?_
  · have t1 := P.aux_lem_12156 h1
    have t2 := P.aux_lem_12156 h2
    have t0 : f - algebraMap K L (P.ev f) ≠ 0 := fun e => alg_hom_iff_lem_7.1 hf ⟨_, (sub_eq_zero.1 e).symm⟩
    rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (f - algebraMap K L (P.ev f))) with l | l
    · obtain ⟨s, s1, s2, aux_sym_7098⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := aux_sym_10098 d P h1
      rwa [e1, map_mul, eq_of_alg_hom_lem_227 E P.1 hA s1 aux_sym_7098 trivial trivial s2 t1 t2 (by field_simp), one_mul] at this
    · have t0 : z - algebraMap K L (P.ev z) ≠ 0 := fun e => t0 (by simpa [e] using l)
      obtain ⟨s, s1, s2, aux_sym_7098⟩ := h (_ / _) ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ l zero_le))
      have := aux_sym_10098 d P h2
      rwa [e2, Valuation.map_neg, map_mul, eq_of_alg_hom_lem_148 E P.1 hA s1 aux_sym_7098 trivial trivial s2 t1 t2 (by field_simp),
        one_mul] at this
  · obtain ⟨s, s1, s2, aux_sym_7098⟩ := h P.u (aux_lt_lem_1171 P).le
    have : s * d P.u = d (s * P.u) - P.u * d s := by simp
    rw [show P.1 (d P.u) = P.1 (s * d P.u) by rw [map_mul, s2, one_mul], this]
    refine P.1.map_sub_le (le _ aux_sym_7098) ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (aux_lt_lem_1171 P).le).trans (le _ s1)

omit E in
theorem aux_lem_603 {d : Derivation K L L} (hd : d ≠ 0) (P : aux_sym_360 K L) {y : L} (h : P.1 y < 1) :
    P.aux_sym_61 y = 1 ↔ P.1 (d y) = P.1 (d P.u) := by
  refine ⟨fun e => (ne_zero_of_derivation_lem_38 hd P e).2, fun e => ?_⟩
  have l := aux_le_lem_1515 P h
  have n : 0 < P.1 (d P.u) := by simpa [zero_lt_iff] using (ne_zero_of_derivation_lem_38 hd P P.exp_ne_zero_lem_2.2.1).1
  obtain ⟨w, rfl⟩ : ∃ w, y = P.u * w := ⟨_, (mul_div_cancel₀ _ (aux_ne_zero_lem_946 P)).symm⟩
  rw [mul_div_cancel_left₀ _ (aux_ne_zero_lem_946 P)] at l
  rcases l.eq_or_lt with l' | l'
  · rw [aux_sym_360.aux_sym_61, map_mul, l', mul_one]; exact P.exp_ne_zero_lem_2.2.1
  · refine (e.not_lt ?_).elim
    rw [d.leibniz, smul_eq_mul, smul_eq_mul]
    refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_right (aux_sym_10098 d P l) _).trans_lt (mul_lt_of_lt_one_left n (aux_lt_lem_1171 P))
    · exact mul_lt_of_lt_one_left n l'

end aux_sym_5167.AuxNs99.AuxNs1199
