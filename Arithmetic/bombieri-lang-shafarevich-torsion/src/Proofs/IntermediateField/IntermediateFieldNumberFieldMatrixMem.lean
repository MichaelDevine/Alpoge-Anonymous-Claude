import Proofs.NumberField.NumberFieldSubmoduleLocalizationEq
import Proofs.Scheme.SchemeNumberFieldValuation
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealEq

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField Matrix

variable {K : AuxStruct297} [NumberField K] {n : ℕ}

theorem submodule_mem_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {ι : aux_sym_4014 →+* PadicAlgCl p} {v : Fin n → aux_sym_4014}
    (h : ∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 ι 1 γ.1 → ∀ i, γ.1 (v i) = v i) {M : Submodule (aux_decl_438 ι) (Fin n → aux_sym_4014)}
    (hM : ∀ γ : AuxNs181 K, γ.1 ∘ v ∈ M) : v ∈ Submodule.span (aux_decl_438 ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := AuxNs372.aux_sym_2246.aux_sym_2496 K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] aux_sym_4014) (y : 𝓞 L) : τ y ∈ aux_decl_438 ι := AuxNs1944.AuxNs5077.aux_sym_3266 (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] aux_sym_4014) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z => ι.injective (RingHom.congr_fun (eq_of_number_field_ring_hom_lem_17 (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y => (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := AuxNs1944.AuxNs5077.aux_decl_929 K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : aux_sym_4014 →+* aux_sym_4014).eqLocusField
      (RingHom.id aux_sym_4014)).toIntermediateField fun a : K => γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] aux_sym_4014)) : ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] aux_sym_4014, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (aux_decl_438 ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal aux_sym_4014) (AlgHom.normal_bijective K aux_sym_4014 aux_sym_4014 _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i => (τ.liftNormal_commutes aux_sym_4014 (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : aux_sym_4014) • (_ : Fin n → aux_sym_4014)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul, zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : aux_sym_4014) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by rw [aux_lem_19938, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem matrix_complex_eq_of_ring_hom_lem_2 {w : AuxNs5604 K} (E : AuxNs79 w) (e : aux_sym_4014 →+* ℂ) {T : Type} {v : T → Fin n → aux_sym_4014}
    (int : ∀ t i, v t i ∈ aux_decl_438 E.e) (aux_sym_940 : ∀ (γ : AuxNs181 K) t, ∃ t', γ.1 ∘ v t = v t')
    (fixed : ∀ γ : AuxNs181 K, ringHomPrimeNormDef_7 E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) aux_sym_4014) (B : Matrix (Fin n) (Fin m) aux_sym_4014), (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ aux_decl_438 E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (aux_decl_438 E.e).toSubring.map e) → ∀ l, c l ∈ (aux_decl_438 E.e).toSubring.map e := by
  have val {a : K} : a ∈ aux_sym_5398 w ↔ (a : aux_sym_4014) ∈ aux_decl_438 E.e := AuxNs372.aux_sym_3065.aux_lem_351 ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (aux_decl_438 E.e) (Set.range v)
  let M : Submodule (aux_sym_5398 w) (Fin n → aux_sym_5398 w) :=
    { carrier := {u | (fun i => ((u i : K) : aux_sym_4014)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing (aux_sym_5398 w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype) (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K aux_sym_4014)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K aux_sym_4014)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K aux_sym_4014)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := submodule_mem_of_ring_hom_prime_lem (M := N) (fun γ q => fixed γ q t) fun γ =>
      (aux_sym_940 γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ => LinearMap.range (Algebra.linearMap (aux_decl_438 E.e) aux_sym_4014) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M := ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) => r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : aux_sym_4014) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : aux_sym_4014)) (b.sum_repr u')).symm.trans ?_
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
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (aux_decl_438 E.e).toSubring.map e := by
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

end AuxNs4304
