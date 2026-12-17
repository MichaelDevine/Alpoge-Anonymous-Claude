import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2047
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def aux_sym_2937 (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem coeff_iff_lem_5 : p ∈ aux_sym_2937 R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem coeff_eq_lem_195 (n : ℕ) : (aux_decl_278 p).coeff n = derivative (p.coeff n) := by
  rw [aux_decl_278, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem aux_eq_lem_9432 : aux_decl_278 (p + q) = aux_decl_278 p + aux_decl_278 q := by ext1; simp [coeff_eq_lem_195]

theorem aux_eq_lem_4309 : aux_decl_278 (p - q) = aux_decl_278 p - aux_decl_278 q := by ext1; simp [coeff_eq_lem_195]

theorem aux_eq_lem_13450 : aux_decl_278 (p * q) = aux_decl_278 p * q + p * aux_decl_278 q := by
  ext1; simp [coeff_eq_lem_195, coeff_mul, Finset.sum_add_distrib]

theorem aux_lem_11118 (a : K[X]) : aux_decl_278 (C a) = C (derivative a) := by
  ext1 n; rw [coeff_eq_lem_195, coeff_C, coeff_C]; split_ifs <;> simp

theorem poly_eq_zero_lem_16 : aux_decl_278 (Y : K[X][Y]) = 0 := by
  ext1 n; rw [coeff_eq_lem_195, coeff_X]; split_ifs <;> simp

theorem aux_eq_lem_15934 : derivative (aux_decl_278 p) = aux_decl_278 (derivative p) := by
  ext1 n; simp [coeff_eq_lem_195, coeff_derivative]

theorem aux_mem_lem_143 (h : p ∈ aux_sym_2937 R) : aux_decl_278 p ∈ aux_sym_2937 R := coeff_iff_lem_5.2 fun i j => by
  rw [coeff_eq_lem_195, coeff_derivative]
  exact mul_mem (coeff_iff_lem_5.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem aux_mem_lem_2603 (h : p ∈ aux_sym_2937 R) : derivative p ∈ aux_sym_2937 R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem aux_mem_lem_2121 (h : p ∈ aux_sym_2937 R) : aux_sym_5764 p ∈ aux_sym_2937 R :=
  sub_mem (mul_mem (aux_mem_lem_143 (aux_mem_lem_143 h)) (aux_mem_lem_2603 (aux_mem_lem_2603 h))) (pow_mem (aux_mem_lem_143 (aux_mem_lem_2603 h)) _)

theorem poly_mem_lem_19 {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ aux_sym_2937 R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem aux_mem_lem_1690 : (C X : K[X][Y]) ∈ aux_sym_2937 R := ⟨C X, by simp⟩

theorem poly_mem_lem_18 : (Y : K[X][Y]) ∈ aux_sym_2937 R := ⟨Y, by simp⟩

theorem aux_mem_lem_55 (hG : G ∈ aux_sym_2937 R) (m : G.Monic) (h : G * q ∈ aux_sym_2937 R) : q ∈ aux_sym_2937 R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem aux_mem_lem_1421 (h : p ∈ aux_sym_2937 R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using alg_hom_mem_of_subring_lem a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (alg_hom_mem_of_subring_lem a.2) (pow_mem (aux_sym_6336 (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (aux_sym_6336 (by simp))

theorem aux_lem_16876 {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ aux_sym_2937 R, aevalAeval f z p = y := by
  refine (aux_lem_7105 (C := (aux_sym_2937 R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, poly_mem_lem_19 ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, aux_mem_lem_1690, by simp⟩
    · exact ⟨_, poly_mem_lem_18, by simp⟩

theorem aux_decl_49 (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (aux_decl_278 p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [aux_lem_11118]
  | add a b ha hb => simp only [map_add, aux_eq_lem_9432, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, aux_eq_lem_13450 (q := Y), derivative_mul (g := Y), poly_eq_zero_lem_16]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end aux_sym_5167.AuxNs99.AuxNs2047
