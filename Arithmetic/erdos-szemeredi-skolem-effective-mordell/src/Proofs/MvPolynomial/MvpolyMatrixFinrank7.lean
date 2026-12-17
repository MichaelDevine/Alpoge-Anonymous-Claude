module
public import Proofs.Convex.ConvexMvpolyPoly2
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

private theorem aux_mem_lem_2169 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ subalgebraComplexDef_4 g M) :
    ∃ D, F ∈ submoduleComplexDef_31 g M D := by
  rw [subalgebraComplexDef_4] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact aux_mem_lem_1702 hF
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (aux_mem_lem_592 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (aux_le_lem_8681 (Nat.le_add_right A B) hA) (aux_le_lem_8681 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, aux_mem_lem_571 hA hB⟩

private theorem lin_indep_lem_41 {m : ℕ} (k : ℕ) {x : Fin m → aux_sym_765 g}
    (hx : AlgebraicIndependent ℂ x) :
    LinearIndependent ℂ (fun f : Fin m → Fin (k + 1) => ∏ i, x i ^ (f i : ℕ)) := by
  classical
  let e : (Fin m → Fin (k + 1)) → (Fin m →₀ ℕ) := fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have h := ((MvPolynomial.basisMonomials (Fin m) ℂ).linearIndependent.comp e he).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 hx)
  convert h using 1
  funext f
  simp [e, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

private theorem aux_lem_19490 {M C n : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleDef_18 g M d) ∧
      Module.finrank ℂ (submoduleDef_18 g M d) ≤ C * (d + 1) ^ n)
    (x : Fin (n + 2) → aux_sym_765 g) (hxR : ∀ i, x i ∈ subalgebraComplexDef_4 g M) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  choose D hD using fun i => aux_mem_lem_2169 (hxR i)
  obtain ⟨D', hD'⟩ : ∃ D', D' = ∑ i, D i := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (n + 2) * (D' + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = C * A ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (n + 2) * (D' * k + 1) + 1 := ⟨_, rfl⟩
  let v : (Fin (n + 2) → Fin (k + 1)) → aux_sym_765 g := fun f => ∏ i, x i ^ (f i : ℕ)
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
  have h_step_37224 := lin_indep_lem_41 k hx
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

private theorem AuxNs5899.aux_mem_lem_39 {M : ℕ} (N : AuxNs5899 g M) (i : optionDef_95 g) :
    N.aux_sym_198 i ∈ subalgebraComplexDef_4 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (aux_sym_4061 M a)) _

theorem AuxNs5899.complex_mem_lem_51 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (N : AuxNs5899 g M) (F : aux_sym_765 g), F ∈ subalgebraComplexDef_4 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F := by
  intro N F hF
  obtain ⟨C, hC⟩ := finrank_complex_le_lem_3 hL
  by_contra h_step_14620
  have hind : AlgebraicIndependent ℂ (fun o : Option (optionDef_95 g) => o.elim F N.aux_sym_198) :=
    AlgebraicIndependent.option_iff.2 ⟨N.aux_sym_2425, h_step_14620⟩
  have hcard : Fintype.card (Option (optionDef_95 g)) = Fintype.card (auxDef_8359 g) + 2 := by
    simp [Fintype.card_option]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine aux_lem_19490 hC (fun i => (e i).elim F N.aux_sym_198) (fun i => ?_) (hind.comp e e.injective)
  rcases e i with _ | j
  · exact hF
  · exact N.aux_mem_lem_39 j

theorem AuxNs5899.aux_lem_29959 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : AuxNs5899 g M) (F : aux_sym_765 g), F ∈ subalgebraComplexDef_4 g M →
      IsAlgebraic (Algebra.adjoin ℂ (Set.range N.aux_sym_198)) F := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 => AuxNs5899.complex_mem_lem_51 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
