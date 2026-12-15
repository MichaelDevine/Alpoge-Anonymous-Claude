import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart7
import Proofs.SchemesCurves.CoreArithmeticNs2522LocalRing
import Proofs.ArtinGalois.ArtinGaloisNs896PrimeSpectrumIdeal

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField Matrix

variable {K : AlgClosureLoc10} [NumberField K] {n : ℕ}

theorem submodule_abs_mem_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {v : Fin n → AlgebraicNumbers}
    (h : ∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ i, γ.1 (v i) = v i) {M : Submodule (valPrimeDef ι) (Fin n → AlgebraicNumbers)}
    (hM : ∀ γ : CoreArithmeticNs92 K, γ.1 ∘ v ∈ M) : v ∈ Submodule.span (valPrimeDef ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := SchemesCurvesNs36.ArtinGaloisNs674.galois_finrank_exists_lem_2 K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] AlgebraicNumbers) (y : 𝓞 L) : τ y ∈ valPrimeDef ι := ArtinGaloisNs790.ArtinGaloisNs2322.combinatorics_graph_le_of_fin_place_lem_2 (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] AlgebraicNumbers) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z => ι.injective (RingHom.congr_fun (matrix_linear_eq_of_prime_norm_lem_2 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y => (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := ArtinGaloisNs790.ArtinGaloisNs2322.artin_galois_eq_lem_9026 K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : AlgebraicNumbers →+* AlgebraicNumbers).eqLocusField
      (RingHom.id AlgebraicNumbers)).toIntermediateField fun a : K => γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] AlgebraicNumbers)) : ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] AlgebraicNumbers, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (valPrimeDef ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal AlgebraicNumbers) (AlgHom.normal_bijective K AlgebraicNumbers AlgebraicNumbers _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i => (τ.liftNormal_commutes AlgebraicNumbers (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : AlgebraicNumbers) • (_ : Fin n → AlgebraicNumbers)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul, zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : AlgebraicNumbers) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by rw [ideal_prime_norm_iff_lem, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem matrix_linear_mem_of_matrix_lem_56 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (e : AlgebraicNumbers →+* ℂ) {T : Type} {v : T → Fin n → AlgebraicNumbers}
    (int : ∀ t i, v t i ∈ valPrimeDef E.e) (schemes_curves_eq_lem_248 : ∀ (γ : CoreArithmeticNs92 K) t, ∃ t', γ.1 ∘ v t = v t')
    (fixed : ∀ γ : CoreArithmeticNs92 K, IsNormAbsPrimeLePred E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) AlgebraicNumbers) (B : Matrix (Fin n) (Fin m) AlgebraicNumbers), (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ valPrimeDef E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (valPrimeDef E.e).toSubring.map e) → ∀ l, c l ∈ (valPrimeDef E.e).toSubring.map e := by
  have val {a : K} : a ∈ localRing w ↔ (a : AlgebraicNumbers) ∈ valPrimeDef E.e := SchemesCurvesNs36.ArtinGaloisNs896.val_le_lem_2 ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (valPrimeDef E.e) (Set.range v)
  let M : Submodule (localRing w) (Fin n → localRing w) :=
    { carrier := {u | (fun i => ((u i : K) : AlgebraicNumbers)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing (localRing w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K AlgebraicNumbers)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K AlgebraicNumbers)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K AlgebraicNumbers)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := submodule_abs_mem_of_prime_lem (M := N) (fun γ q => fixed γ q t) fun γ =>
      (schemes_curves_eq_lem_248 γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ => LinearMap.range (Algebra.linearMap (valPrimeDef E.e) AlgebraicNumbers) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M := ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) => r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : AlgebraicNumbers) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : AlgebraicNumbers)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (valPrimeDef E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q => simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib, -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ => map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end CoreArithmeticNs2522
