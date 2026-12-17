import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.Galois.GaloisIntermediateFieldNumberField53

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv AuxNs34 aux_sym_3308)
open Top.AuxNs6648
open Top (aux_sym_6424)
open aux_sym_4504 (AuxNs6081 AuxNs742)


theorem aeval_eq_of_poly_complex_lem_4 {m : ℕ} {A : aux_sym_5046 m ℂ} {z : aux_sym_3583 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem lt_of_complex_lem_10 {p : ℕ} (v : AuxNs5604 p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine aux_lt_lem_84 v.aux_sym_2268 ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem lt_of_complex_lem_18 {p : ℕ} (v : AuxNs5604 p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact aux_lt_lem_84 v.aux_sym_2268 ((v.fr _).2 t1) (lt_of_complex_lem_10 v t1 s1 h1 p)

theorem aux_lem_24097 {p : ℕ} (v : AuxNs5604 p) {f : ℕ} (aux_sym_1305 : 0 < f) : auxDef_5489 v f (v.σ ^ f) :=
  ⟨aux_sym_1305, fun a _ ha => (lt_of_complex_lem_18 v f a ha).1⟩


theorem aeval_eq_of_poly_complex_lem_5 {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : aux_sym_5046 m ℂ} {z : aux_sym_3583 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem aeval_eq_of_poly_lem_35 {m : ℕ} (M : aux_sym_5046 m ℚ) (Q : ℚ[X]) : AuxNs6498.aux_decl_38 (aeval M Q) = aeval (AuxNs6498.aux_decl_38 M) Q := by
  have h : ∀ N : aux_sym_5046 m ℚ, AuxNs6498.aux_decl_38 N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem complex_ne_zero_lem_86 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) {b : ℂ} (hb : b ∈ aux_sym_638 δ₀) : ∃ z : aux_sym_3583 m ℂ, z ≠ 0 ∧ AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = AuxNs6498.aux_decl_38 δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - AuxNs6498.aux_decl_38 δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem aux_eq_lem_15122 {n : ℕ} (L : MatrixSumStruct n) {R : Type} [CommRing R] (r : R) (v : aux_sym_3583 n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem complex_eq_lem_133 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) : ad D.L ℂ (aux_sym_135 x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, aux_sym_135, Matrix.sum_apply, Matrix.map_apply]

theorem aux_eq_lem_4064 (D : AuxStruct54) {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hx : x ∈ aux_sym_4713 𝔱) {δ : aux_sym_5046 D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    aux_sym_4062 δ *ᵥ x = x := by
  have e : ∀ a, aux_sym_4062 δ *ᵥ aux_sym_8218 a = aux_sym_8218 (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (aux_sym_8218 '' (𝔱 : Set (aux_sym_3583 D.n ℚ))) ≤ LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg aux_sym_8218 (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem aux_lem_1587 (D : AuxStruct54) {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (h : aux_sym_4504.AuxNs6081 D 𝔱 x) : D.aux_sym_3590 x := by
  have le : D.aux_decl_364 x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def intermediateFieldComplexDef_3 (τ : aux_sym_5908) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (aux_sym_7115 τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem aux_iff_lem_1644 {k : aux_sym_6424} {τ : aux_sym_5908} : aux_sym_34 k τ ↔ k ≤ intermediateFieldComplexDef_3 τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem complex_card_le_lem_2 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem intermediate_field_lem_58 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (σ : aux_sym_5908) : aux_sym_34 (IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) (σ ^ m.factorial) := by
  refine aux_iff_lem_1644.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := aux_decl_216 σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact aux_sym_5201 (complex_card_le_lem_2 δ₀) hS (by exact_mod_cast hb')


abbrev complexFinsetDef_16 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem iff_of_complex_lem_44 {m : ℕ} {δ₀ : aux_sym_5046 m ℚ} {b : ℂ} : b ∈ complexFinsetDef_16 δ₀ ↔ b ∈ aux_sym_638 δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def polyComplexAevalDef_4 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ complexFinsetDef_16 δ₀, (Polynomial.X - C (aeval b Q))

theorem aeval_eq_zero_of_poly_lem_5 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (AuxNs6498.aux_decl_38 (aeval δ₀ Q)) (polyComplexAevalDef_4 δ₀ Q) = 0 := by
  set A := AuxNs6498.aux_decl_38 δ₀
  set aux_sym_9701 := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A aux_sym_9701 = 0 := by
    rw [aeval_map_algebraMap, ← aeval_eq_of_poly_lem_35, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : aux_sym_9701.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : aux_sym_9701.roots.Nodup := nodup_roots (hs.map)
  have e : aux_sym_9701 = ∏ b ∈ complexFinsetDef_16 δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits aux_sym_9701).eq_prod_roots_of_monic mon
  have aux_sym_3308 : aux_sym_9701 ∣ (polyComplexAevalDef_4 δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, polyComplexAevalDef_4, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := aux_sym_3308
  rw [aeval_eq_of_poly_lem_35, ← aeval_map_algebraMap ℂ (AuxNs6498.aux_decl_38 δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem det_aeval_ne_zero_of_poly_lem {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ aux_sym_638 δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (AuxNs6498.aux_decl_38 (aeval δ₀ P)).det = 0 := by
    rw [show AuxNs6498.aux_decl_38 (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := aeval_eq_of_poly_complex_lem_5 (K := ℂ) (show AuxNs6498.aux_decl_38 (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (polyComplexAevalDef_4 δ₀ P)
  rw [aeval_eq_zero_of_poly_lem_5 δ₀ hs P, zero_mulVec] at e2
  have aux_sym_7858 : aeval (0 : ℂ) (polyComplexAevalDef_4 δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, polyComplexAevalDef_4, eval_prod, Finset.prod_eq_zero_iff] at aux_sym_7858
  obtain ⟨b, hb, aux_sym_755⟩ := aux_sym_7858
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at aux_sym_755
  exact h b (iff_of_complex_lem_44.1 hb) aux_sym_755


theorem ring_hom_complex_eq_of_poly_lem_3 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (Q : ℚ[X]) (σ : aux_sym_5908) : (polyComplexAevalDef_4 δ₀ Q).map (σ : ℂ →+* ℂ) = polyComplexAevalDef_4 δ₀ Q := by
  rw [polyComplexAevalDef_4, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact iff_of_complex_lem_44.2 (aux_decl_216 σ (iff_of_complex_lem_44.1 hb))
  · exact iff_of_complex_lem_44.2 (aux_decl_216 σ.symm (iff_of_complex_lem_44.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [aux_sym_5461]

theorem complex_eq_lem_543 {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem aeval_of_poly_lem_10 {m : ℕ} (δ₀ : aux_sym_5046 m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ aux_sym_638 δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := polyComplexAevalDef_4 δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have aux_sym_9896 : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (iff_of_complex_lem_44.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have aux_sym_612 : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := aux_lem_2095 ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (ring_hom_complex_eq_of_poly_lem_3 δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have aux_sym_4565 : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := complex_eq_lem_543 (aux_sym_612 n) (aux_sym_9896 n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, aux_sym_10576⟩ := lifts_and_natDegree_eq_and_monic aux_sym_4565 mon
  refine ⟨H, aux_sym_10576, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (AuxNs6498.aux_decl_38 : aux_sym_5046 m ℚ → aux_sym_5046 m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc AuxNs6498.aux_decl_38 (aeval (aeval δ₀ Q) H) = AuxNs6498.aux_decl_38 (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg AuxNs6498.aux_decl_38 (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (AuxNs6498.aux_decl_38 (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (aeval_eq_of_poly_lem_35 _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (AuxNs6498.aux_decl_38 (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = AuxNs6498.aux_decl_38 0 := by rw [aeval_eq_zero_of_poly_lem_5 δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem eq_zero_of_prime_coprime_lem {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have aux_sym_1175 : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos aux_sym_1175
  have h_step_51736 : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [h_step_51736]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have aux_sym_3308 : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (aux_sym_1175.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have h_step_39796 : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero aux_sym_3308 ne
    simp at this; omega
  rw [h_step_39796, Int.cast_zero] at h_step_51736
  exact (mul_eq_zero.1 h_step_51736.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem eq_zero_of_prime_coprime_lem_2 {n p : ℕ} (hp : p.Prime) {X : aux_sym_5046 n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine eq_zero_of_prime_coprime_lem hp fun M M0 aux_sym_3979 => ?_
  obtain ⟨j, A, e⟩ := h M M0 aux_sym_3979
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [aux_sym_3395] using this

theorem aux_lem_9659 {n p M : ℕ} {X Y : aux_sym_5046 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [aux_sym_3395] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def auxDef_10804 {n : ℕ} (p : ℕ) (Y : aux_sym_5046 n ℚ) : Prop := ∃ j : ℕ, ∃ Z : aux_sym_5046 n ℤ, (p : ℚ) ^ j • Y = aux_sym_3395 Z

theorem aux_lem_23349 {n p M : ℕ} {X Y : aux_sym_5046 n ℚ} (hX : Eqv p M X 0) (hY : auxDef_10804 p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : aux_sym_5046 n ℤ, aux_sym_3395 (B * C) = aux_sym_3395 B * aux_sym_3395 C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = aux_sym_3395 Z * ((M : ℚ) • aux_sym_3395 A) := by rw [eZ, eA]
      _ = (M : ℚ) • aux_sym_3395 (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • aux_sym_3395 A) * aux_sym_3395 Z := by rw [eA, eZ]
      _ = (M : ℚ) • aux_sym_3395 (A * Z) := by rw [hz, smul_mul_assoc]


theorem aux_eq_lem_2313 {n : ℕ} (L : MatrixSumStruct n) {R : Type} [CommRing R] (v w : aux_sym_3583 n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_13782 {n : ℕ} (L : MatrixSumStruct n) (b : aux_sym_3583 n ℤ) : ad L ℚ (aux_sym_7755 b) = aux_sym_3395 (ad L ℤ b) := by
  ext i j
  simp only [ad, aux_sym_7755, aux_sym_3395, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem aux_eq_lem_7633 {n : ℕ} (U : aux_sym_5046 n ℤ) (b : aux_sym_3583 n ℤ) : aux_sym_3395 U *ᵥ aux_sym_7755 b = aux_sym_7755 (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem aux_eq_lem_16181 {n : ℕ} (B C : aux_sym_5046 n ℤ) : aux_sym_3395 (B * C) = aux_sym_3395 B * aux_sym_3395 C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem aux_lt_lem_362 {n : ℕ} (a : aux_sym_3583 n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : aux_sym_3583 n ℤ, aux_sym_7755 a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [aux_sym_7755, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem aux_lem_22988 {n p M : ℕ} {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 M A B) : Eqv p M (aux_sym_3395 A - aux_sym_3395 B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [aux_sym_3395, Matrix.sub_apply]
  exact_mod_cast this

theorem aux_lem_6490 {n p M : ℕ} {X : aux_sym_5046 n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [aux_sym_3395]

theorem aux_lem_15471 {n p M : ℕ} {X Y : aux_sym_5046 n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact aux_lem_9659 hX (aux_lem_6490 hY)

theorem aux_lem_33025 {n p : ℕ} (U : aux_sym_5046 n ℤ) : auxDef_10804 p (aux_sym_3395 U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem aux_lem_19891 {n p : ℕ} {δ : aux_sym_5046 n ℚ} {U : aux_sym_5046 n ℤ} (h : Eqv p 1 δ (aux_sym_3395 U)) : auxDef_10804 p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [aux_sym_3395]

theorem aux_lem_2042 {n : ℕ} (L : MatrixSumStruct n) {p M : ℕ} {E : aux_sym_5046 n ℚ} (h : Eqv p M E 0) (b : aux_sym_3583 n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ aux_sym_7755 b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← aux_eq_lem_15122, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, aux_eq_lem_15122, aux_eq_lem_7633, aux_eq_lem_13782]

theorem eq_of_prime_coprime_lem {n p : ℕ} (hp : p.Prime) (L : MatrixSumStruct n) {δ : aux_sym_5046 n ℚ} {u : ℕ → aux_sym_5046 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (aux_sym_3395 (u M)))
    (hu : ∀ M, 0 < M → ∀ a : aux_sym_3583 n ℤ, aux_sym_2711 M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have aux_sym_1289 : auxDef_10804 p δ := aux_lem_19891 (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : aux_sym_3583 n ℤ, δ * ad L ℚ (aux_sym_7755 b) - ad L ℚ (δ *ᵥ aux_sym_7755 b) * δ = 0 := fun b => eq_zero_of_prime_coprime_lem_2 hp fun M M0 aux_sym_3979 => by
    have hE : Eqv p M (δ - aux_sym_3395 (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 aux_sym_3979; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ aux_sym_7755 b) = ad L ℚ ((δ - aux_sym_3395 (u M)) *ᵥ aux_sym_7755 b) + ad L ℚ (aux_sym_3395 (u M) *ᵥ aux_sym_7755 b) := by
      rw [← aux_eq_lem_2313, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (aux_sym_7755 b) - ad L ℚ (δ *ᵥ aux_sym_7755 b) * δ =
        (aux_sym_3395 (u M) * ad L ℚ (aux_sym_7755 b) - ad L ℚ (aux_sym_3395 (u M) *ᵥ aux_sym_7755 b) * aux_sym_3395 (u M)) + (δ - aux_sym_3395 (u M)) * ad L ℚ (aux_sym_7755 b)
          - ad L ℚ (aux_sym_3395 (u M) *ᵥ aux_sym_7755 b) * (δ - aux_sym_3395 (u M)) - ad L ℚ ((δ - aux_sym_3395 (u M)) *ᵥ aux_sym_7755 b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (aux_sym_3395 (u M) * ad L ℚ (aux_sym_7755 b) - ad L ℚ (aux_sym_3395 (u M) *ᵥ aux_sym_7755 b) * aux_sym_3395 (u M)) 0 := by
      rw [aux_eq_lem_13782, aux_eq_lem_7633, aux_eq_lem_13782, ← aux_eq_lem_16181, ← aux_eq_lem_16181]
      exact aux_lem_22988 (hu M M0 b)
    refine aux_lem_15471 (aux_lem_15471 (aux_lem_9659 t1 (aux_lem_23349 hE ?_).2) (aux_lem_23349 hE ?_).1)
      (aux_lem_23349 (aux_lem_2042 L hE b) aux_sym_1289).2
    · rw [aux_eq_lem_13782]; exact aux_lem_33025 _
    · rw [aux_eq_lem_7633, aux_eq_lem_13782]; exact aux_lem_33025 _
  intro a
  obtain ⟨N, aux_sym_3759, a', ha'⟩ := aux_lt_lem_362 a
  have := hb a'
  rw [ha', aux_eq_lem_15122, mulVec_smul, aux_eq_lem_15122, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 aux_sym_3759.ne'))

theorem eq_of_prime_coprime_lem_4 {n p : ℕ} (hp : p.Prime) {δ : aux_sym_5046 n ℚ} {u : ℕ → aux_sym_5046 n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (aux_sym_3395 (u M))) (b : aux_sym_3583 n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ aux_sym_7755 b = aux_sym_7755 b := by
  funext i
  refine sub_eq_zero.1 (eq_zero_of_prime_coprime_lem hp fun M M0 aux_sym_3979 => ?_)
  obtain ⟨j, A, e⟩ := he M M0 aux_sym_3979
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ aux_sym_7755 b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, aux_eq_lem_7633, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [aux_sym_7755] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem aux_eq_zero_lem_1858 (D : AuxStruct54) {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (h : AuxNs6081 D 𝔱 x) {t : aux_sym_3583 D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ aux_sym_8218 t = 0 := by
  let f : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ aux_sym_8218 t
      map_add' := fun y y' => by simp only [aux_eq_lem_2313, add_mulVec]
      map_smul' := fun r y => by simp only [aux_eq_lem_15122, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : aux_sym_3583 D.n ℚ, ad D.L ℝ (aux_sym_8218 s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, aux_sym_8218, Matrix.sum_apply]
  have : Submodule.span ℝ (aux_sym_8218 '' (𝔱 : Set (aux_sym_3583 D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (aux_sym_8218 s) *ᵥ aux_sym_8218 t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem complex_eq_lem_418 (D : AuxStruct54) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (aux_sym_135 x) ^ 3 = -ad D.L ℂ (aux_sym_135 x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [complex_eq_lem_133, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def aux_sym_4928 (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem complex_eq_lem_707 (k : ℤ) (hk : |k| ≤ 1) : aux_sym_4928 (k : ℂ) = k ∧ aux_sym_4928 (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [aux_sym_4928]

theorem le_of_complex_lem_8 (s : ℂ) : |aux_sym_4928 s| ≤ 1 := by
  unfold aux_sym_4928; split_ifs <;> norm_num

theorem complex_le_lem_19 {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem complex_eq_lem_329 {m : ℕ} {A : aux_sym_5046 m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : aux_sym_3583 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem complex_eq_lem_316 {m : ℕ} (δ : aux_sym_5046 m ℚ) : (AuxNs6498.aux_decl_38 δ).map (starRingEnd ℂ) = AuxNs6498.aux_decl_38 δ := by
  ext i j; simp [AuxNs6498.aux_decl_38]

theorem complex_eq_lem_375 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) : (ad D.L ℂ (aux_sym_135 x)).map (starRingEnd ℂ) = ad D.L ℂ (aux_sym_135 x) := by
  rw [complex_eq_lem_133]; ext i j; simp

theorem complex_eq_of_norm_lem_2 {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem complex_eval_eq_of_poly_lem (D : AuxStruct54) {x : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) {δ₀ : aux_sym_5046 D.n ℚ} {aux_sym_8100 : ℂ[X]}
    (hP : D.aux_sym_905 x = aeval (AuxNs6498.aux_decl_38 δ₀) aux_sym_8100) {z : aux_sym_3583 D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • aux_sym_135 x) *ᵥ z = (aux_sym_4928 (Complex.I * eval b aux_sym_8100) : ℂ) • z ∧
      aux_sym_4928 (Complex.I * eval (starRingEnd ℂ b) aux_sym_8100) = -aux_sym_4928 (Complex.I * eval b aux_sym_8100) := by
  have ev : ∀ {w : aux_sym_3583 D.n ℂ} {c : ℂ}, AuxNs6498.aux_decl_38 δ₀ *ᵥ w = c • w → ad D.L ℂ (aux_sym_135 x) *ᵥ w = eval c aux_sym_8100 • w := fun {w c} hw => by
    have := aeval_eq_of_poly_complex_lem_5 (K := ℂ) hw aux_sym_8100
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have aux_sym_7858 : (eval b aux_sym_8100) ^ 3 = -eval b aux_sym_8100 := by
    have := aeval_eq_of_poly_complex_lem_5 (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, complex_eq_lem_418 D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, aux_sym_7550, hc⟩ := complex_le_lem_19 aux_sym_7858
  have aux_sym_10669 : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have aux_sym_755 := ev (complex_eq_lem_329 (complex_eq_lem_316 δ₀) h)
  have aux_sym_6595 := complex_eq_lem_329 (complex_eq_lem_375 D x) e1
  have aux_sym_8197 : eval (starRingEnd ℂ b) aux_sym_8100 = -eval b aux_sym_8100 := by
    rw [← hc]; exact smul_left_injective ℂ aux_sym_10669 (aux_sym_755.symm.trans aux_sym_6595)
  refine ⟨?_, ?_⟩
  · rw [aux_eq_lem_15122, Matrix.smul_mulVec, e1, smul_smul, ← aux_sym_7550, (complex_eq_lem_707 k hk).1]
  · rw [aux_sym_8197, mul_neg, ← aux_sym_7550, (complex_eq_lem_707 k hk).1, (complex_eq_lem_707 k hk).2]


theorem aeval_eq_of_poly_complex_lem_7 {m : ℕ} {δ₀ ψ : aux_sym_5046 m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : aux_sym_3583 m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : AuxNs6498.aux_decl_38 δ₀ *ᵥ z = b • z) : AuxNs6498.aux_decl_38 ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ aux_sym_638 ψ := by
  have e1 : AuxNs6498.aux_decl_38 ψ *ᵥ z = aeval b P • z := by rw [hψ, aeval_eq_of_poly_lem_35]; exact aeval_eq_of_poly_complex_lem_5 h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := aeval_eq_of_poly_complex_lem_5 e1 (minpoly ℚ ψ)
  rw [← aeval_eq_of_poly_lem_35, minpoly.aeval, show AuxNs6498.aux_decl_38 (0 : aux_sym_5046 m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem aux_lem_12010 : auxDef_6340 := by
  classical
  intro _ aux_sym_8421 aux_sym_1003 sep h_step_18688 fin good h_step_49498 S ord D aux_sym_10991
  obtain ⟨k, h_step_18766, h_step_26621⟩ := ord D aux_sym_10991
  haveI := h_step_18766
  obtain ⟨aux_sym_10933, h_step_46173, h_step_35146⟩ := aux_lem_995 k
  refine ⟨aux_sym_10933 * D.n.factorial, (S.C D).ζ 3, mul_pos h_step_46173 (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf aux_sym_4537 aux_sym_1068 => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨aux_sym_4128, hIn, hkx⟩ := (good D (S.C D)).2 x (aux_lem_1587 D aux_sym_4537)
  haveI : FiniteDimensional ℚ aux_sym_4128 := hIn.2.1
  have h_step_2409 := (S.C D).wf _ x x u aux_sym_1068
  rcases Nat.eq_zero_or_pos f with rfl | aux_sym_1305
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).AuxNs1714 (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x aux_sym_4537.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [aux_sym_47], fun N _ i j => by simp⟩
    have h_step_19234 : (S.C D).AuxNs1714 (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at aux_sym_1068; exact aux_sym_1068
    obtain ⟨hf1, -⟩ := fin D (S.C D) aux_sym_4128 x hIn M hM.1
    have cg := hf1 _ _ _ m1 h_step_19234
    obtain ⟨j, A, e⟩ := aux_lem_22988 (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show aux_sym_3395 (1 : aux_sym_5046 D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, aux_sym_8159, aux_sym_8100, hPc⟩ := sep D 𝔱 x aux_sym_4537
  obtain ⟨N, aux_sym_3759, hN⟩ := h_step_26621 𝔱 x δ₀ aux_sym_4537 hsep
  obtain ⟨-, -, h_step_28807, -⟩ := h_step_18688 D x aux_sym_4537.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hsep.1.2.2)
  haveI : Finite (aux_sym_638 δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : aux_sym_6424 := k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ⊔ aux_sym_4128
  have h_step_6654 : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer aux_sym_5908 ((S.C D).ζ 3)) hζ f
  have h_step_46522 : aux_sym_34 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : aux_sym_10933 ∣ aux_sym_10933 * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ aux_sym_10933 * D.n.factorial).trans cf
    have h1 : aux_sym_34 k τ := by
      show aux_sym_34 k (v.σ ^ f); rw [hs, pow_mul]; exact (aux_decl_371 k).pow_mem (h_step_35146 v.σ) s
    have h2 : aux_sym_34 (IntermediateField.adjoin ℚ (aux_sym_638 δ₀)) τ := by
      show aux_sym_34 _ (v.σ ^ f); rw [hs', pow_mul]; exact (aux_decl_371 _).pow_mem (intermediate_field_lem_58 δ₀ v.σ) s'
    exact aux_iff_lem_1644.2 (sup_le (sup_le (aux_iff_lem_1644.1 h1) (aux_iff_lem_1644.1 h2)) (aux_iff_lem_1644.1 (hkx τ u h_step_6654 aux_sym_1068)))
  let mk : aux_sym_5908 → ℕ → aux_sym_5046 D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).AuxNs1714 σ x x w then h.choose else 1
  have h_step_45975 : ∀ σ, aux_sym_34 k' σ → (S.C D).AuxNs1714 σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact aux_sym_1068
    · have ex := (aux_sym_8421 D (S.C D) aux_sym_4128 x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have h_step_22536 : ∀ σ, (S.C D).AuxNs1714 σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact aux_sym_1068
    · by_cases ex : ∃ w, (S.C D).AuxNs1714 σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have h_step_10250 : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => aux_sym_4928 (Complex.I * eval b aux_sym_8100)
  obtain ⟨P, hPb, hPe⟩ := h_step_49498 D.n N δ₀ wt k' mk aux_sym_3759 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (aux_sym_638 δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ₀))
        (IntermediateField.subset_adjoin ℚ (aux_sym_638 δ₀) hb)), h_step_28807 b hb, le_of_complex_lem_8 _, by
      obtain ⟨z, hz, hzb⟩ := complex_ne_zero_lem_86 δ₀ hb
      show aux_sym_4928 (Complex.I * eval b⁻¹ aux_sym_8100) = -aux_sym_4928 (Complex.I * eval b aux_sym_8100)
      rw [complex_eq_of_norm_lem_2 (h_step_28807 b hb)]; exact (complex_eval_eq_of_poly_lem D aux_sym_4537.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, h_step_6867, hE⟩ := fin D (S.C D) aux_sym_4128 x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (h_step_45975 _ ((aux_decl_371 k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (h_step_45975 σ' hσ') (h_step_45975 σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (h_step_45975 σ hσ)).2.2.2.1 M' M hM hd, E, h_step_6867, fun σ hσ => ?_⟩
      rcases h_step_22536 σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : aux_sym_34 k' w.σ := hw.aux_sym_35
      obtain ⟨ψ, hψ, h_step_17533, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (h_step_45975 _ hfw)
      obtain ⟨P', hP'⟩ := aux_sym_8159 ψ hψ
      obtain ⟨-, -, h_step_49185, -⟩ := h_step_18688 D x aux_sym_4537.1.1 ψ hψ.1.1 hψ.2.1 (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ h_step_17533 M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := complex_ne_zero_lem_86 δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eq_of_poly_complex_lem_7 hP' hz hzb
      exact ⟨h_step_49185 _ e2, hψs z _ _ hz (complex_eval_eq_of_poly_lem D aux_sym_4537.1.1 hPc hz hzb).1 e1⟩)
    p f v τ h_step_46522 (aux_lem_24097 v aux_sym_1305)
  rw [h_step_10250] at hPe
  have hom := eq_of_prime_coprime_lem hp D.L hPe fun M M0 a => (h_step_2409.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero_of_poly_lem δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', h_step_1023, a', ha'⟩ := aux_lt_lem_362 a
    have mt : aux_sym_7755 a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := eq_of_prime_coprime_lem_4 hp hPe a' fun M i M0 => aux_sym_1003 D (S.C D) τ x u aux_sym_1068 a' (aux_eq_zero_lem_1858 D aux_sym_4537 mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 h_step_1023.ne') this
  obtain ⟨iso, -⟩ := h_step_18688 D x aux_sym_4537.1.1 _ hom det (aux_eq_lem_4064 D aux_sym_4537.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine aeval_of_poly_lem_10 δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end aux_sym_6671.AuxNs5964
