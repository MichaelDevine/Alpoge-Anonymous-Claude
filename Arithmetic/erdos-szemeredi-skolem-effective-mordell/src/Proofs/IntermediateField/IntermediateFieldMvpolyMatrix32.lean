module
public import Proofs.Matrix.MatrixFinrankSubmodule10
public import Proofs.IntermediateField.IntermediateFieldMatrixSubfield
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private def submoduleComplexDef_31 (g M N : ℕ) : Submodule ℂ (aux_sym_765 g) :=
  Submodule.span ℂ {F | F ∈ aux_sym_7552 g M ∧ ∃ e < N, AuxNs6355 e F}

private theorem aux_le_lem_8681 {M A B : ℕ} (h : A ≤ B) : submoduleComplexDef_31 g M A ≤ submoduleComplexDef_31 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem aux_mem_lem_357 {M N e : ℕ} {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M)
    (hd : AuxNs6355 e F) (he : e < N) : F ∈ submoduleComplexDef_31 g M N :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem aux_eq_lem_2193 (g M : ℕ) : submoduleComplexDef_31 g M 0 = ⊥ := by
  rw [submoduleComplexDef_31, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem aux_eq_lem_12071 (g M N : ℕ) : submoduleComplexDef_31 g M (N + 1) = submoduleComplexDef_31 g M N ⊔ submoduleDef_18 g M N := by
  rw [submoduleComplexDef_31, submoduleComplexDef_31, submoduleDef_18, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one N), hd⟩
    · exact ⟨hF, N, Nat.lt_add_one N, hd⟩

private theorem finrank_complex_le_lem_4 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ n) (N : ℕ) :
    FiniteDimensional ℂ (submoduleComplexDef_31 g M N) ∧ Module.finrank ℂ (submoduleComplexDef_31 g M N) ≤ N * (C * N ^ n) := by
  induction N with
  | zero =>
    rw [aux_eq_lem_2193]
    exact ⟨inferInstance, by simp⟩
  | succ N ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨h_step_30417, hle'⟩ := hC N
    rw [aux_eq_lem_12071]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : N ^ n ≤ (N + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ N) n
    calc Module.finrank ℂ (submoduleComplexDef_31 g M N) + Module.finrank ℂ (submoduleDef_18 g M N)
        ≤ N * (C * N ^ n) + C * (N + 1) ^ n := add_le_add hle hle'
      _ ≤ N * (C * (N + 1) ^ n) + C * (N + 1) ^ n := by gcongr
      _ = (N + 1) * (C * (N + 1) ^ n) := by ring

private theorem aux_mem_lem_571 {M A B : ℕ} {F G : aux_sym_765 g} (hF : F ∈ submoduleComplexDef_31 g M A)
    (hG : G ∈ submoduleComplexDef_31 g M B) : F * G ∈ submoduleComplexDef_31 g M (A + B) := by
  have h : submoduleComplexDef_31 g M A * submoduleComplexDef_31 g M B ≤ submoduleComplexDef_31 g M (A + B) := by
    rw [submoduleComplexDef_31, submoduleComplexDef_31, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', aux_sym_7719, hd'⟩, rfl⟩
    exact aux_mem_lem_357 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem aux_mem_lem_592 (g M : ℕ) : (1 : aux_sym_765 g) ∈ submoduleComplexDef_31 g M 1 :=
  aux_mem_lem_357 (one_mem _) (by simpa using alg_hom_complex_lem_23 (g := g) 1) Nat.zero_lt_one

private theorem sum_prod_mem_of_finset_lem_27 {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → aux_sym_765 g) (A : ι → ℕ)
    (h : ∀ i ∈ s, F i ∈ submoduleComplexDef_31 g M (A i)) : ∏ i ∈ s, F i ∈ submoduleComplexDef_31 g M (∑ i ∈ s, A i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_592 g M
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, add_assoc]
    exact aux_mem_lem_571 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem aux_mem_lem_2450 {M D : ℕ} {F : aux_sym_765 g} (hF : F ∈ submoduleComplexDef_31 g M D) (a : ℕ) :
    F ^ a ∈ submoduleComplexDef_31 g M (D * a + 1) := by
  induction a with
  | zero => simpa using aux_mem_lem_592 g M
  | succ a ih =>
    rw [pow_succ]
    have h := aux_mem_lem_571 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem aux_mem_lem_1702 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) :
    ∃ D, F ∈ submoduleComplexDef_31 g M D := by
  obtain ⟨D, G, hG, rfl⟩ := aux_lem_2139 g M F hF
  exact ⟨D, Submodule.sum_mem _ fun d hd => aux_mem_lem_357 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩

private theorem intermediate_field_lem_61 {M : ℕ} (hM : 0 < M) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {auxDef_11426 M}) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ : IsPrimitiveRoot (auxDef_11426 M) (8 * M ^ 2) := by
    have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
    rw [auxDef_11426]
    convert h using 3
    push_cast
    ring
  exact IntermediateField.adjoin.finiteDimensional ((hζ.isIntegral (by positivity)).tower_top)

private theorem lin_indep_lem_41 {M : ℕ} (hM : 0 < M) {m : ℕ} (k : ℕ) {x : Fin m → aux_sym_765 g}
    (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent (IntermediateField.adjoin ℚ {auxDef_11426 M})
      (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  set K := IntermediateField.adjoin ℚ {auxDef_11426 M}
  have := intermediate_field_lem_61 hM
  let φ : K →+* aux_sym_765 g := (algebraMap ℂ (aux_sym_765 g)).comp K.val.toRingHom
  let ψ : MvPolynomial (Fin m) K →+* aux_sym_765 g := MvPolynomial.eval₂Hom φ x
  have hψ : Function.Injective ψ := by
    let _ := MvPolynomial.algebraMvPolynomial (σ := Fin m) (R := ℚ) (S := K)
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) ℚ) (MvPolynomial (Fin m) K)) =
        (MvPolynomial.aeval x : MvPolynomial (Fin m) ℚ →ₐ[ℚ] aux_sym_765 g).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
      · simp [ψ, φ, IsScalarTower.algebraMap_apply ℚ ℂ (aux_sym_765 g)]
      · simp [ψ]
    have hint : ∀ p : MvPolynomial (Fin m) K, IsIntegral (MvPolynomial (Fin m) ℚ) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have h := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map
          (IsScalarTower.toAlgHom ℚ K (MvPolynomial (Fin m) K))
        exact h.tower_top
      | add p q hp hq => exact hp.add hq
      | mul_X p i hp =>
        have hX : IsIntegral (MvPolynomial (Fin m) ℚ) (MvPolynomial.X i : MvPolynomial (Fin m) K) := by
          simpa using isIntegral_algebraMap (R := MvPolynomial (Fin m) ℚ)
            (A := MvPolynomial (Fin m) K) (x := MvPolynomial.X i)
        exact hp.mul hX
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply Ideal.under_ne_bot_of_integral_mem (I := RingHom.ker ψ) hp0 (RingHom.mem_ker.2 hp) (hint p)
    rw [Ideal.under, RingHom.comap_ker, hcomp]
    exact algebraicIndependent_iff_ker_eq_bot.1 hx
  rw [linearIndependent_iff']
  intro s c hc f hf
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  let p : MvPolynomial (Fin m) K := ∑ f ∈ s, MvPolynomial.monomial (e f) (c f)
  have hp : ψ p = 0 := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    change _ = (c f : ℂ) • ∏ i, x i ^ (f i : ℕ)
    rw [Algebra.smul_def]
    simp [e, φ]
  have hp0 : p = 0 := hψ (hp.trans ψ.map_zero.symm)
  have h := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff (e f)) hp0
  simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff, hf] using h

private theorem aux_lem_19490 {M C n : ℕ} (hM : 0 < M)
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → aux_sym_765 g) (hxR : ∀ i, x i ∈ aux_sym_7552 g M) :
    ¬ AlgebraicIndependent ℚ x := by
  intro hx
  choose D hD using fun i => aux_mem_lem_1702 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → aux_sym_765 g := fun f => ∏ i, x i ^ (f i : ℕ)
  have h_step_51284 : ∀ f, v f ∈ aux_sym_7552 g M := fun f => prod_mem fun i _ => pow_mem (hxR i) _
  have h_step_54789 : ∀ f, v f ∈ submoduleComplexDef_31 g M N := by
    intro f
    have h_step_44711 : ∀ i, x i ∈ submoduleComplexDef_31 g M D' := fun i =>
      aux_le_lem_8681 (hD'.symm ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)) (hD i)
    have h1 := sum_prod_mem_of_finset_lem_27 Finset.univ (fun i => x i ^ (f i : ℕ)) (fun i => D' * (f i : ℕ) + 1)
      (fun i _ => aux_mem_lem_2450 (h_step_44711 i) _)
    refine aux_le_lem_8681 ?_ h1
    have hf : ∀ i, D' * (f i : ℕ) + 1 ≤ D' * k + 1 := fun i => by
      have := (f i).is_lt
      gcongr
      omega
    calc ∑ i, (D' * (f i : ℕ) + 1) + 1 ≤ ∑ _i : Fin (n + 2), (D' * k + 1) + 1 := 
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => hf i) 1
      _ = N := by simp [hN]
  have hK := lin_indep_lem_41 hM k hx
  have h_step_37224 := aux_lem_17225 (g := g) hM _ v h_step_51284 hK
  obtain ⟨hfin, hle⟩ := finrank_complex_le_lem_4 hC N
  have hw : LinearIndependent ℂ (fun f => (⟨v f, h_step_54789 f⟩ : submoduleComplexDef_31 g M N)) :=
    LinearIndependent.of_comp (submoduleComplexDef_31 g M N).subtype h_step_37224
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  have h_step_35558 : N ≤ A * (k + 1) := by
    rw [hN, hA]
    have : D' * k + 1 ≤ (D' + 1) * (k + 1) := by nlinarith
    nlinarith
  have h2 : N * (C * N ^ n) ≤ A * (k + 1) * (C * (A * (k + 1)) ^ n) := by gcongr
  have h3 : A * (k + 1) * (C * (A * (k + 1)) ^ n) = k * (k + 1) ^ (n + 1) := by
    calc A * (k + 1) * (C * (A * (k + 1)) ^ n) = C * A ^ (n + 1) * (k + 1) ^ (n + 1) := by
          rw [mul_pow]
          ring
      _ = k * (k + 1) ^ (n + 1) := by rw [← hk]
  have hP : 0 < (k + 1) ^ (n + 1) := by positivity
  have h4 : k * (k + 1) ^ (n + 1) < (k + 1) ^ (n + 2) := by
    rw [pow_succ (k + 1) (n + 1)]
    nlinarith
  omega

theorem aux_lem_30640 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    cardDef_86 g M := by
  obtain ⟨C, hC⟩ := finrank_complex_le_lem_3 hL
  unfold cardDef_86 Algebra.trdeg
  rw [Fintype.card_option]
  refine ciSup_le' fun s => ?_
  by_contra hs
  push Not at hs
  have hle : ((Fintype.card (auxDef_8359 g) + 2 : ℕ) : Cardinal) ≤ Cardinal.mk s.1 := by
    have := Order.succ_le_of_lt hs
    rw [Cardinal.succ_natCast] at this
    exact_mod_cast this
  rw [← Cardinal.mk_fin, Cardinal.le_def] at hle
  obtain ⟨e⟩ := hle
  have hx : AlgebraicIndependent ℚ (fun i => ((e i : aux_sym_7552 g M) : aux_sym_765 g)) :=
    (s.2.comp e e.injective).map' (f := (aux_sym_7552 g M).val) Subtype.val_injective
  exact aux_lem_19490 hL.aux_sym_233 hC _ (fun i => (e i : aux_sym_7552 g M).2) hx

theorem aux_le_lem_8205 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    cardDef_86 g M := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => aux_lem_30640 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
