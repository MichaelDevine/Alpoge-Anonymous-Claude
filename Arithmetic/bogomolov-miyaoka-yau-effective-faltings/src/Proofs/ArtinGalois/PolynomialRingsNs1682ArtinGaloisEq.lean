import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace ArtinGaloisNs646

open Arithmetic2.V.SchemeSetting

section

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem artin_galois_eq_lem_992 (p : ℕ) (a : K) (w : Fin p → K) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      exteriorPower.ιMulti K (p + 1)
        (Fin.cons (KaehlerDifferential.D L K a) fun i => KaehlerDifferential.D L K (w i)) := by
  unfold wedgeD
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem artin_galois_eq_zero_lem_636 (p : ℕ) (a : K) (w : Fin p → K) (h : KaehlerDifferential.D L K a = 0) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) = 0 := by
  rw [artin_galois_eq_lem_992]
  exact AlternatingMap.map_coord_zero _ 0 (by simpa using h)

theorem artin_galois_eq_lem_5904 (p : ℕ) (a b e u v : K) (w : Fin p → K)
    (h : KaehlerDifferential.D L K a =
      u • KaehlerDifferential.D L K b + v • KaehlerDifferential.D L K e) :
    wedgeD L (p + 1) (Fin.cons a w : Fin (p + 1) → K) =
      u • wedgeD L (p + 1) (Fin.cons b w : Fin (p + 1) → K) +
        v • wedgeD L (p + 1) (Fin.cons e w : Fin (p + 1) → K) := by
  rw [artin_galois_eq_lem_992, artin_galois_eq_lem_992, artin_galois_eq_lem_992, h]
  have e1 := fun x y =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_add
      (fun i => KaehlerDifferential.D L K (w i)) x y
  have e2 := fun (c : K) x =>
    (exteriorPower.ιMulti K (p + 1) (M := Ω[K⁄L])).toMultilinearMap.cons_smul
      (fun i => KaehlerDifferential.D L K (w i)) c x
  simp only [AlternatingMap.coe_multilinearMap] at e1 e2
  rw [e1, e2, e2]

theorem artin_galois_eq_zero_lem_1012 [CharZero L] {s : K} (hs : IsAlgebraic L s) :
    KaehlerDifferential.D L K s = 0 := by
  have hi := hs.isIntegral
  have hsep := (minpoly.irreducible hi).separable
  have h0 := (KaehlerDifferential.D L K).map_aeval (minpoly L s) s
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval L s))

theorem artin_galois_eq_zero_lem_834 {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : KaehlerDifferential.D L K s = 0) :
    sum_eq_lem_32 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  unfold sum_eq_lem_32
  exact Finset.sum_eq_zero fun a _ => by rw [artin_galois_eq_zero_lem_636 p s (y a) h, smul_zero]

theorem artin_galois_eq_lem_1156 {p t : ℕ} (u : K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    sum_eq_lem_32 L (fun a => u * c a) y = u • sum_eq_lem_32 L c y := by
  simp [sum_eq_lem_32, Finset.smul_sum, mul_smul]

end

theorem val_ne_zero_lem_2 {K : Type} [Field K] (O : ValuationSubring K) (x : K) (m : ℕ)
    (h : x ^ (m + 1) ∈ O) : x ∈ O := by
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow]; field_simp
  rw [e] at hx
  exact hx (O.mul_mem _ _ h (O.pow_mem hinv _))

end ArtinGaloisNs646

namespace ArtinGaloisNs646

open Arithmetic2.V.SchemeSetting

theorem core_arithmetic_prop_lem_28 {h_eq_hyp_7516 K K' : Type} [Field h_eq_hyp_7516] [CharZero h_eq_hyp_7516] [Field K] [Algebra h_eq_hyp_7516 K] [Field K']
    [Algebra h_eq_hyp_7516 K'] [Algebra K K'] [IsScalarTower h_eq_hyp_7516 K K'] [Algebra.IsAlgebraic K K']
    (trdeg : PolynomialRingsStruct386) (val_fld_898 : MvpolyPolyStruct206) (dual : Dual) (extend : CoreArithmeticNs144)
    (hX : Nonempty (ArtinGaloisNs80 h_eq_hyp_7516 K)) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (s : K)
    (h : sum_eq_lem_32 h_eq_hyp_7516 (fun a => algebraMap K K' (c a))
      (fun a => (Fin.cons (algebraMap K K' s) (fun i => algebraMap K K' (y a i)) :
        Fin (p + 1) → K')) = 0) :
    sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨n, z, hz⟩ := trdeg h_eq_hyp_7516 K hX
  obtain ⟨D, hD⟩ := (dual h_eq_hyp_7516 K n z).1 hz
  have hz' : IsTranscendenceBasis h_eq_hyp_7516 (algebraMap K K' ∘ z) := hz.algebraMap_comp
  obtain ⟨D', hD'⟩ := (dual h_eq_hyp_7516 K' n _).1 hz'
  have schemes_curves_eq_lem_3492 : ∀ j w, D' j (algebraMap K K' w) = algebraMap K K' (D j w) := by
    intro j w
    rw [extend h_eq_hyp_7516 K h_eq_hyp_7516 K' (algebraMap K K') n D z (D' j) w
      (fun a => ⟨a, IsScalarTower.algebraMap_apply h_eq_hyp_7516 K K' a⟩) hD]
    rw [Finset.sum_eq_single j]
    · have := hD'.1 j j
      simp only [Function.comp_apply, ↓reduceIte] at this
      rw [this, mul_one]
    · intro i _ hij
      have := hD'.1 j i
      simp only [Function.comp_apply, Ne.symm hij, ↓reduceIte] at this
      rw [this, mul_zero]
    · simp
  have h_step_hyp_22058 : ∀ {q : ℕ} (J : Fin q → Fin n) (v : Fin q → K),
      algebraMap K K' (mvpolyPolyMvpolyDef (D ∘ J) v) = mvpolyPolyMvpolyDef (D' ∘ J) (algebraMap K K' ∘ v) := by
    intro q J v
    unfold mvpolyPolyMvpolyDef
    rw [RingHom.map_det]
    congr 1
    ext a i
    simp [schemes_curves_eq_lem_3492]
  have h0 : sum_eq_lem_32 h_eq_hyp_7516 (Fin.elim0 : Fin 0 → K') (Fin.elim0 : Fin 0 → Fin (p + 1) → K') = 0 := by
    simp [sum_eq_lem_32]
  have hK' := ((val_fld_898 h_eq_hyp_7516 K' (p + 1)).2 t 0 _ _ Fin.elim0 Fin.elim0).1 (h.trans h0.symm)
  have key := ((val_fld_898 h_eq_hyp_7516 K (p + 1)).2 t 0 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K))
    Fin.elim0 Fin.elim0).2 n D z hD (by
      intro J _
      apply (algebraMap K K').injective
      have := hK' (D' ∘ J)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero] at this ⊢
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, h_step_hyp_22058, Fin.comp_cons]
      rfl)
  rw [key]
  simp [sum_eq_lem_32]

theorem artin_galois_prop_lem_1302 {h_eq_hyp_7516 K K' : Type} [Field h_eq_hyp_7516] [Field K] [Algebra h_eq_hyp_7516 K] [Field K']
    [Algebra h_eq_hyp_7516 K'] [Algebra K K'] [IsScalarTower h_eq_hyp_7516 K K'] (root : ComplexAnalyticNs2) (transport : IsMatrixLinearExistsPred6)
    {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K) (g : K) (u : K') (hg : g ≠ 0)
    (hu : u ^ (m + 1) = algebraMap K K' g)
    (diff_on_diff_exists_lem_8 : ∀ O : ValuationSubring K, (∀ a : h_eq_hyp_7516, algebraMap h_eq_hyp_7516 K a ∈ O) →
      IsSumProdExistsPred O (poly_eq_lem_2 (m + 1) (sum_eq_lem_32 h_eq_hyp_7516 c y) g))
    (O' : ValuationSubring K') (h_eq_hyp_4800 : ∀ a : h_eq_hyp_7516, algebraMap h_eq_hyp_7516 K' a ∈ O') :
    IsSumProdExistsPred2 O' (sum_eq_lem_32 h_eq_hyp_7516 (fun a => u * algebraMap K K' (c a))
      (fun a i => algebraMap K K' (y a i))) := by
  set φ := algebraMap K K'
  have hO : ∀ a : h_eq_hyp_7516, algebraMap h_eq_hyp_7516 K a ∈ O'.comap φ := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h_eq_hyp_4800 a
  obtain ⟨t1, c1, core_arithmetic_le_lem_1694, hc1, he⟩ := root h_eq_hyp_7516 K p m (O'.comap φ) (sum_eq_lem_32 h_eq_hyp_7516 c y) g hg (diff_on_diff_exists_lem_8 _ hO)
  have ht := transport h_eq_hyp_7516 K h_eq_hyp_7516 K' φ p t t1 c y (fun a => c1 a / ∏ i, core_arithmetic_le_lem_1694 a i) core_arithmetic_le_lem_1694
    (fun a => ⟨a, IsScalarTower.algebraMap_apply h_eq_hyp_7516 K K' a⟩) he
  refine ⟨t1, fun a => u * φ (c1 a), fun a i => φ (core_arithmetic_le_lem_1694 a i), fun a => ?_, ?_⟩
  · apply val_ne_zero_lem_2 _ _ m
    rw [mul_pow, hu, ← map_pow, ← map_mul]
    exact ValuationSubring.mem_comap.mp (hc1 a)
  · rw [artin_galois_eq_lem_1156]
    change u • sum_eq_lem_32 h_eq_hyp_7516 (φ ∘ c) (fun a => φ ∘ y a) = _
    rw [ht, ← artin_galois_eq_lem_1156]
    congr 1
    funext a
    simp [map_div₀, map_prod, mul_div_assoc]

end ArtinGaloisNs646

namespace ArtinGaloisNs646

open Arithmetic2.V.SchemeSetting

theorem artin_galois_nonempty_lem_4 {h_eq_hyp_7516 K Ω : Type} [Field h_eq_hyp_7516] [Field K] [Algebra h_eq_hyp_7516 K] [Field Ω] [Algebra K Ω]
    [Algebra h_eq_hyp_7516 Ω] [IsScalarTower h_eq_hyp_7516 K Ω] (X : ArtinGaloisNs80 h_eq_hyp_7516 K) (abelianHeightsDef_526 h_step_hyp_7516 : Ω) (hr : abelianHeightsDef_526 ≠ 0)
    (hσ : h_step_hyp_7516 ≠ 0) : Nonempty (ArtinGaloisNs80 h_eq_hyp_7516 (IntermediateField.adjoin K ({abelianHeightsDef_526, h_step_hyp_7516} : Set Ω))) := by
  set E := IntermediateField.adjoin K ({abelianHeightsDef_526, h_step_hyp_7516} : Set Ω)
  let r : E := ⟨abelianHeightsDef_526, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_step_hyp_7516, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let x : Fin (X.M + 2 + 1) → E := fun i =>
    if h : (i : ℕ) < X.M + 1 then algebraMap K E (X.x ⟨i, h⟩)
    else if (i : ℕ) = X.M + 1 then r else σ
  have hxK : ∀ b : Fin (X.M + 1), x ⟨b, by omega⟩ = algebraMap K E (X.x b) := fun b => by
    simp only [x, b.2, ↓reduceDIte]
  have hxr : x ⟨X.M + 1, by omega⟩ = r := by simp [x]
  have h_step_hyp_43982 : x ⟨X.M + 2, by omega⟩ = σ := by simp [x]
  refine ⟨⟨X.M + 2, x, ?_, ?_, ?_⟩⟩
  · have := hxK 0
    simpa [X.x_zero] using this
  · intro i
    simp only [x]
    split_ifs
    · exact (map_ne_zero _).2 (X.x_ne _)
    · exact fun h => hr (congrArg Subtype.val h)
    · exact fun h => hσ (congrArg Subtype.val h)
  · set A := IntermediateField.adjoin h_eq_hyp_7516 (Set.range x)
    have hK : ∀ k : K, algebraMap K E k ∈ A := by
      intro k
      have hk : k ∈ IntermediateField.adjoin h_eq_hyp_7516 (Set.range X.x) :=
        X.adjoin_x ▸ IntermediateField.mem_top
      have := (IntermediateField.mem_map (f := IsScalarTower.toAlgHom h_eq_hyp_7516 K E) _).2 ⟨k, hk, rfl⟩
      rw [IntermediateField.adjoin_map] at this
      refine IntermediateField.adjoin.mono _ _ _ ?_ this
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hxK b⟩
    let A' : IntermediateField K E := A.toSubfield.toIntermediateField hK
    have hle : IntermediateField.adjoin K ({abelianHeightsDef_526, h_step_hyp_7516} : Set Ω) ≤ A'.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      have h_le_hyp_3174 : r ∈ A := IntermediateField.subset_adjoin h_eq_hyp_7516 _ ⟨_, hxr⟩
      have h_step_hyp_31414 : σ ∈ A := IntermediateField.subset_adjoin h_eq_hyp_7516 _ ⟨_, h_step_hyp_43982⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact (IntermediateField.mem_map _).2 ⟨r, h_le_hyp_3174, rfl⟩
      · exact (IntermediateField.mem_map _).2 ⟨σ, h_step_hyp_31414, rfl⟩
    rw [eq_top_iff]
    intro e _
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, hee⟩ := hle e.2
    have : e' = e := Subtype.ext hee
    exact this ▸ matrix_linear_eq_zero_lem_1192

end ArtinGaloisNs646

namespace ArtinGaloisNs646

open Arithmetic2.V.SchemeSetting

section

variable {h_eq_hyp_7516 E : Type} [Field h_eq_hyp_7516] [Field E] [Algebra h_eq_hyp_7516 E]

theorem artin_galois_eq_zero_of_sum_lem_26 {p t : ℕ} (σ r : E) (hr : r ≠ 0) (c : Fin t → E) (w : Fin t → Fin p → E)
    (h1 : ∑ a, wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) = 0)
    (h2 : ∑ a, wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) = 0) :
    sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons (σ * r * c a) (w a) : Fin (p + 1) → E) =
      σ • wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons (r * c a) (w a) : Fin (p + 1) → E) +
      (r * c a) • wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => artin_galois_eq_lem_5904 p _ _ _ _ _ _ (by rw [mul_assoc, Derivation.leibniz])
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h1, smul_zero, zero_add] at h2
  have h4 : r • sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0 := by
    rw [← artin_galois_eq_lem_1156]
    exact h2
  exact (smul_eq_zero.mp h4).resolve_left hr

theorem witt_subspace_le_lem_116 {p t : ℕ} (m : ℕ) (σ s : E) (hσ : σ ^ (m + 1) = s) (c : Fin t → E)
    (w : Fin t → Fin p → E) (h : sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons σ (w a) : Fin (p + 1) → E)) = 0) :
    sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons s (w a) : Fin (p + 1) → E)) = 0 := by
  have e : ∀ a, wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E) =
      (((m + 1 : ℕ) : E) * σ ^ m) • wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E) :=
    fun a => by
      rw [artin_galois_eq_lem_5904 p s σ σ (((m + 1 : ℕ) : E) * σ ^ m) 0 _ (by
        rw [← hσ, Derivation.leibniz_pow, zero_smul, add_zero, mul_smul, Nat.cast_smul_eq_nsmul]
        simp)]
      simp
  unfold sum_eq_lem_32 at h ⊢
  calc ∑ a, c a • wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons s (w a) : Fin (p + 1) → E)
      = ∑ a, (((m + 1 : ℕ) : E) * σ ^ m) •
          (c a • wedgeD h_eq_hyp_7516 (p + 1) (Fin.cons σ (w a) : Fin (p + 1) → E)) :=
        Finset.sum_congr rfl fun a _ => by rw [e, smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [← Finset.smul_sum, h, smul_zero]

end

end ArtinGaloisNs646

namespace ArtinGaloisNs646

open Arithmetic2.V.SchemeSetting

theorem ideal_exists_of_prime_lem {h_eq_hyp_7516 K : Type} [Field h_eq_hyp_7516] [Algebra h_eq_hyp_7516 ℂ] [CharZero h_eq_hyp_7516] [Field K] [Algebra h_eq_hyp_7516 K]
    (trdeg : PolynomialRingsStruct386) (val_fld_898 : MvpolyPolyStruct206) (dual : Dual) (transport : IsMatrixLinearExistsPred6) (extend : CoreArithmeticNs144)
    (root : ComplexAnalyticNs2) (witt_subspace_eq_lem_1198 : SumStruct126) {p m t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (f s : K) (hX : Nonempty (ArtinGaloisNs80 h_eq_hyp_7516 K)) (hf : f ≠ 0) (hs : s ≠ 0)
    (diff_on_diff_exists_lem_8 : ∀ O : ValuationSubring K, (∀ a : h_eq_hyp_7516, algebraMap h_eq_hyp_7516 K a ∈ O) →
      IsSumProdExistsPred O (poly_eq_lem_2 (m + 1) (sum_eq_lem_32 h_eq_hyp_7516 c y) f) ∧
        IsSumProdExistsPred O (poly_eq_lem_2 (m + 1) (sum_eq_lem_32 h_eq_hyp_7516 c y) (s * f))) :
    sum_eq_lem_32 h_eq_hyp_7516 c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0 := by
  obtain ⟨abelianHeightsDef_526, hr0⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) f) (Nat.succ_pos m)
  obtain ⟨h_step_hyp_7516, h_le_hyp_11494⟩ :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) s) (Nat.succ_pos m)
  have h_ne_zero_hyp_450 : abelianHeightsDef_526 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at hr0
    exact hf hr0
  have h_ne_zero_hyp_1266 : h_step_hyp_7516 ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero m), eq_comm, map_eq_zero] at h_le_hyp_11494
    exact hs h_le_hyp_11494
  set E := IntermediateField.adjoin K ({abelianHeightsDef_526, h_step_hyp_7516} : Set (AlgebraicClosure K))
  have h_step_hyp_7706 : Nonempty (ArtinGaloisNs80 h_eq_hyp_7516 E) := artin_galois_nonempty_lem_4 hX.some abelianHeightsDef_526 h_step_hyp_7516 h_ne_zero_hyp_450 h_ne_zero_hyp_1266
  have : Algebra.IsAlgebraic K E := IntermediateField.isAlgebraic_tower_bot
  let r : E := ⟨abelianHeightsDef_526, IntermediateField.subset_adjoin _ _ (by simp)⟩
  let σ : E := ⟨h_step_hyp_7516, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hr : r ^ (m + 1) = algebraMap K E f := Subtype.ext hr0
  have hσ : σ ^ (m + 1) = algebraMap K E s := Subtype.ext h_le_hyp_11494
  have hr1 : r ≠ 0 := fun h => h_ne_zero_hyp_450 (congrArg Subtype.val h)
  set φ := algebraMap K E
  have h1 := witt_subspace_eq_lem_1198 h_eq_hyp_7516 E t p (fun a => r * φ (c a)) (fun a i => φ (y a i)) h_step_hyp_7706
    (fun O' h_eq_hyp_4800 => artin_galois_prop_lem_1302 root transport c y f r hf hr (fun O hO => (diff_on_diff_exists_lem_8 O hO).1) O' h_eq_hyp_4800)
  have h2 := witt_subspace_eq_lem_1198 h_eq_hyp_7516 E t p (fun a => (σ * r) * φ (c a)) (fun a i => φ (y a i)) h_step_hyp_7706
    (fun O' h_eq_hyp_4800 => artin_galois_prop_lem_1302 root transport c y (s * f) (σ * r) (mul_ne_zero hs hf)
      (by rw [mul_pow, hσ, hr, map_mul]) (fun O hO => (diff_on_diff_exists_lem_8 O hO).2) O' h_eq_hyp_4800)
  have h3 := artin_galois_eq_zero_of_sum_lem_26 σ r hr1 (fun a => φ (c a)) (fun a i => φ (y a i)) h1 h2
  apply core_arithmetic_prop_lem_28 (K' := E) trdeg val_fld_898 dual extend hX c y s
  exact witt_subspace_le_lem_116 m σ (φ s) hσ _ _ h3

end ArtinGaloisNs646

theorem ArtinGaloisNs646 : IsCoreArithmeticEqPred2326 := by
  intro trdeg val_fld_898 dual transport extend root val_fld_3624 witt_subspace_eq_lem_1198 L K _ _ _ _ p m t c y f s
    hX hf diff_on_diff_exists_lem_8
  have : CharZero L := (algebraMap L ℂ).charZero
  by_cases hs : IsAlgebraic L s
  · exact ArtinGaloisNs646.artin_galois_eq_zero_lem_834 c y s (ArtinGaloisNs646.artin_galois_eq_zero_lem_1012 hs)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · exfalso
      apply hs
      have h1 := val_fld_3624 L K p (sum_eq_lem_32 L c y) f fun O hO => (diff_on_diff_exists_lem_8 O hO).1
      have h2 := val_fld_3624 L K p (sum_eq_lem_32 L c y) (s * f) fun O hO => (diff_on_diff_exists_lem_8 O hO).2
      have := h2.mul h1.inv
      rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one] at this
    · exact ⟨m, rfl⟩
  have hs0 : s ≠ 0 := fun h => hs (h ▸ isAlgebraic_zero)
  exact ArtinGaloisNs646.ideal_exists_of_prime_lem trdeg val_fld_898 dual transport extend root witt_subspace_eq_lem_1198 c y f s hX hf hs0
    diff_on_diff_exists_lem_8

end Arithmetic2.PolynomialRingsNs1682
