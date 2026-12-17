import Proofs.MvPolynomial.MvpolyPolyMatrix138
import Proofs.Polynomial.PolyRingHomFinset13
import Proofs.MvPolynomial.MvpolyPolyMatrixIff6
import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section

def numberFieldDef_65 {F : Type} [Field F] [NumberField F] (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : ℝ :=
  1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam + Real.log |(discr F : ℝ)|

abbrev numberFieldMvpolyAlgHomDef_10 {F : Type} [Field F] [NumberField F] (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (AuxStruct153 F)[X] :=
  aux_sym_5294.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev wittNumberFieldMvpolyDef_8 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (AuxStruct153 (aux_sym_7932 p))[X] :=
  (aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map wittRingHomPrimeDef)

theorem mvpoly_eq_of_witt_number_field_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittNumberFieldMvpolyDef_8 σ G = G.map (MvPolynomial.map (wittRingHomPrimeDef.comp σ)) := by
  rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
  congr 1
  ext <;> simp

def mvpolyNormDef {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem mvpoly_poly_lem_24 :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (mvpolyNormDef G H) =
        mvpolyNormDef (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => aux_sym_4781.norm_of_poly_ring_hom_lem_2 (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_6339 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_2091 : aux_sym_4157.ht (0 : F) = 0 := by
  simp [aux_sym_4157.ht]

theorem le_of_mvpoly_lem_153 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ mvpolyCoeffSumDef P :=
  Finset.sum_nonneg fun _ _ => aux_sym_6339 _

theorem aux_le_lem_2261 (G : (AuxStruct153 F)[X]) : 0 ≤ coeffSumDef G :=
  Finset.sum_nonneg fun _ _ => le_of_mvpoly_lem_153 _

theorem le_of_poly_lem_17 (f : F[X]) : 0 ≤ auxDef_24 f :=
  Finset.sum_nonneg fun _ _ => aux_sym_6339 _

end

theorem log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def mvpolyCoeffSumDef_20 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def mvpolyDef_282 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * mvpolyCoeffSumDef_20 0 G + C (MvPolynomial.C β) * mvpolyCoeffSumDef_20 1 G +
    C lam * derivative G

private theorem mvpoly_coeff_eq_lem_44 (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (mvpolyCoeffSumDef_20 i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [mvpolyCoeffSumDef_20, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeff_eq_zero_of_mvpoly_lem_13 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem mvpoly_eq_lem_84 (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem mvpoly_coeff_lem_12 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mvpolyDef_282 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [mvpolyDef_282, coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_44, coeff_derivative]

theorem mvpoly_of_ring_hom_lem_2 {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (mvpolyDef_282 G α β lam).map (MvPolynomial.map f) =
      mvpolyDef_282 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, mvpoly_coeff_lem_12, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem coeff_eq_zero_of_mvpoly_lem_7 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (mvpolyDef_282 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_mvpoly_lem_13 hG h, map_zero]
  simp [mvpoly_coeff_lem_12, hp, coeff_eq_zero_of_mvpoly_lem_13 hG (Nat.lt_succ_of_le hi)]

theorem coeff_of_mvpoly_lem_28 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((mvpolyDef_282 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have h_step_28050 := hG.coeff_fld i hi.le
    have hd := (aux_sym_6910.mul ((hG.coeff_fld (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [mvpoly_coeff_lem_12, mvpoly_eq_lem_84]
    rw [h1] at h_step_28050
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (mvpoly_lem_119 h_step_28050 k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [coeff_eq_zero_of_mvpoly_lem_7 hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem mvpoly_of_ring_hom_lem_4 {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) (φ : R →+* K) :
    AuxNs781 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.coeff_fld i hi).map φ

theorem mvpoly_of_ring_hom_lem {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (AuxStruct153 K)[X]}
    (hG : AuxNs781 a N G) : AuxNs781 a N (G.map (MvPolynomial.map f)) :=
  mvpoly_of_ring_hom_lem_4 ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem of_mvpoly_lem_80 {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2
    a N aux_sym_5294) :
    AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) :=
  mvpoly_of_ring_hom_lem_4 hG _

end

section

theorem of_mvpoly_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : MvpolyPolyCoeffStruct2 a N (G.map (MvPolynomial.map f))) : MvpolyPolyCoeffStruct2 a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => of_mvpoly_ring_hom_lem_14 hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.coeff_fld i hi

theorem mvpoly_coeff_le_lem_51 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.coeff_fld i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeff_eq_zero_of_mvpoly_lem_13 hG hi]

end

section
variable {R : Type} [CommRing R]

theorem le_of_mvpoly_coeff_lem_10 {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, aux_sym_7882 (hG.coeff_fld i hi) hm⟩
  · simp [coeff_eq_zero_of_mvpoly_lem_13 hG hi] at hm

theorem aux_le_lem_2215 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (le_of_mvpoly_coeff_lem_10 hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem mvpoly_coeff_eq_lem_69 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, mvpoly_eq_lem_84]

theorem coeff_of_mvpoly_lem_20 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [mvpoly_coeff_eq_lem_69]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.coeff_fld (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_eq_zero_of_mvpoly_lem_13 hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_of_mvpoly_lem_8 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [mvpoly_coeff_eq_lem_69, coeff_eq_zero_of_mvpoly_lem_13 hG (Nat.lt_succ_of_le hi), mul_zero]

theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) :
    (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  mvpoly_coeff_eq_lem_44 i G n

private theorem aux_lem_17807 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : MvpolyPolyCoeffStruct2 a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem aux_lem_19187 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    (aux_sym_81 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  of_coeff_lem_15 hG (coeff_of_mvpoly_lem_20 (aux_lem_17807 hG)) fun i hi =>
    coeff_eq_zero_of_mvpoly_lem_8 (aux_lem_17807 hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem aux_lem_15506 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (ha : 1 ≤ a) {lam : AuxStruct153 K} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (aux_sym_81 G (aux_sym_9992 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine of_coeff_lem_15 hG
    (coeff_of_mvpoly_lem_28 (aux_lem_17807 hG) ha aux_sym_6910 α β) fun i hi => ?_
  refine coeff_eq_zero_of_mvpoly_lem_7 (aux_lem_17807 hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem aux_ne_zero_lem_304 {a N : ℕ} {G : (AuxStruct153 K)[X]} {α β : K} {lam : AuxStruct153 K}
    (hD : AuxStruct29 a N G α β lam) : aux_sym_81 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have h_step_41110 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases h_step_6692 : aux_sym_81 G (aux_sym_9992 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_step_6692]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(aux_lem_15506 hD.form ha hD.aux_sym_6910 α β).totalDegree h_step_6692] at h
    omega

theorem mvpoly_eval_lem_4 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have aux_sym_11024 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_of_mvpoly_lem_5 (hG.hom i aux_sym_11024), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def mvpolyPolyAevalDef_22 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem mvpoly_eq_of_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    mvpolyPolyAevalDef_22 (G.map (MvPolynomial.map φ)) = (mvpolyPolyAevalDef_22 G).map (mapRingHom
        φ) := by
  rw [mvpolyPolyAevalDef_22, mvpolyPolyAevalDef_22, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem coeff_sum_eq_of_mvpoly_lem_77 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    auxDef_1910 (mvpolyPolyAevalDef_22 G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [auxDef_1910, mvpolyPolyAevalDef_22, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem poly_coeff_le_of_mvpoly_lem_7 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) (i : ℕ) : ((mvpolyPolyAevalDef_22 G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := coeff_sum_eq_of_mvpoly_lem_77 G i j
  rw [auxDef_1910] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (le_of_mvpoly_coeff_lem_10 hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem of_mvpoly_lem_100 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) : AuxNs2401 N (a * N) (mvpolyPolyAevalDef_22 G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (poly_coeff_le_of_mvpoly_lem_7 hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem poly_eq_lem_79 {K : Type} [Field K] {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    (AuxNs6255.aux_sym_3584 G).Monic ∧ (AuxNs6255.aux_sym_3584 G).natDegree = N ∧ AuxNs2401 N (a * N)
        (AuxNs6255.aux_sym_3584 G) ∧
      aux_sym_5568 a (a * N : ℕ) (AuxNs6255.aux_sym_3584 G) := by
  have aux_sym_8921 : (AuxNs6255.aux_sym_3584 G).natDegree = N :=
      by rw [AuxNs6255.aux_sym_3584, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, aux_sym_8921, of_mvpoly_lem_100 (aux_lem_17807 hG),
    fun i hi => ?_⟩
  have aux_sym_11024 : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (aux_sym_8921 ▸ h))
  have h1 := poly_coeff_le_of_mvpoly_lem_7 (aux_lem_17807 hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
  have h3 : ((AuxNs6255.aux_sym_3584 G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem mvpoly_eval_eq_lem_36 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (mvpolyEvalDef_16 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [mvpolyEvalDef_16, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem mvpoly_le_lem_230 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvpolyPolyCoeffStruct2 a N G) : (mvpolyEvalDef_16
        G).totalDegree ≤ a * N := by
  rw [mvpolyEvalDef_16, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have aux_sym_11024 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.coeff_fld i aux_sym_11024).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_11024
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end aux_sym_4781.AuxNs6255
