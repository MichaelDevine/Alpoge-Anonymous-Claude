import Proofs.Derivation.DerivationMvpolySubmoduleIff
import Proofs.Derivation.DerivationMvpolyMatrixEq22

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.W.AuxNs5389

variable {N n d a b c : ℕ}

theorem aux_decl_50 {K : Type} [Field K] {I : Ideal (aux_sym_123 N K)} (h : AuxNs6188 n d a b I) : I.IsPrime ∧ ∀ f, aux_sym_305 I f → f ∈ I := by
  have h1 : ∀ f, aux_sym_305 I f → f ∈ I := fun f hf => (h.cut f).2 fun l => by
    obtain ⟨e, he⟩ := hf l
    obtain ⟨e', aux_sym_7719⟩ := (h.cut _).1 he l
    exact ⟨e' + e, by rwa [pow_add, mul_assoc]⟩
  obtain ⟨P, h2, h3, -⟩ := h.integral K (RingHom.id K)
  rw [show (map (RingHom.id K) : aux_sym_123 N K →+* aux_sym_123 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
  obtain rfl : P = I := Ideal.ext fun f => (h3 f).trans ⟨h1 f, fun hf => AuxNs76.aux_le_lem_7113 I hf⟩
  exact ⟨h2, h1⟩

theorem aux_sym_3750 (gb : mvpolyRingHomEvalDef_6) (ge : AuxNs48) {K L : Type} [Field K] [CharZero K] [Field L] {I : Ideal (aux_sym_123 N K)}
    (hM : AuxNs6188 n d a b I) (ψ : K →+* L) (ξ : Fin N → L) (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) :
    ∃ (H : Fin (N - (n + 1)) → aux_sym_123 N K) (h : aux_sym_123 N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
  obtain ⟨p1, p2⟩ := aux_decl_50 hM
  have on : aux_sym_7508 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l =>
    ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
  obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  obtain rfl : gen H = I := e
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, aux_sym_7508 (gen H) φ x →
      (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (aux_sym_14 H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (aux_sym_14 H ι κ) = 0 := fun k _ φ x hx => by
    obtain ⟨w, -, h1, h2, -⟩ := hc.2 k φ x hx.1 hx.2
    exact ((((gb N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
  obtain ⟨ι, κ, h, h1, h2⟩ := ge N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1)
    (fun ι κ => AuxNs76.aux_le_lem_7113 _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
  exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)),
    fun f hf => aux_sym_5345.mem_of_ideal_lem_10 h1 hf⟩

theorem swap {A k : Type} [CommRing A] [Field k] (φ : A →+* k) (x : Fin N → k) (H G : Fin c → aux_sym_123 N A) (h : aux_sym_123 N A)
    (κ : Fin c → Fin N) (hH : ∀ t, eval₂ φ x (H t) = 0) (hG : ∀ t, eval₂ φ x (G t) = 0) (h0 : eval₂ φ x h ≠ 0)
    (h1 : ∀ t, h * G t ∈ gen H) (h2 : eval₂ φ x (aux_sym_14 G id κ) ≠ 0) :
    ∃ u, eval₂ φ x u ≠ 0 ∧ ∀ t, u * H t ∈ gen G := by
  choose M hM using fun t => aux_sym_5345.aux_decl_325 (h1 t)
  have q : eval₂ φ x h • (aux_sym_5345.aux_sym_9735 φ x G).submatrix id κ =
      (eval₂Hom φ x).mapMatrix (Matrix.of M) * (aux_sym_5345.aux_sym_9735 φ x H).submatrix id κ := by
    ext t i
    have e := aux_sym_5345.aux_sym_378 φ x (fun t => h * G t) H M hM hH t (κ i)
    simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hG, zero_mul, add_zero] at e
    exact e
  refine ⟨(Matrix.of M).det, fun e => ?_, fun t => ?_⟩
  · have q' := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, ← RingHom.map_det, coe_eval₂Hom, e, zero_mul, ← aux_sym_5345.det_eval_eq_lem] at q'
    exact mul_ne_zero (pow_ne_zero _ h0) h2 q'
  · have e : (Matrix.of M).mulVec H = fun t => h * G t := _root_.funext fun t => (hM t).symm
    have e' := congrFun (congrArg (Matrix.of M).adjugate.mulVec e) t
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at e'
    rw [e']
    have m : ∀ s, h * G s ∈ gen G := fun s => Ideal.mul_mem_left _ h (Ideal.subset_span ⟨s, rfl⟩)
    show ∑ s, (Matrix.of M).adjugate t s * (h * G s) ∈ gen G
    exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (m s)

section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem clear (h : aux_sym_123 N K) : ∃ (h₀ : aux_sym_123 N A) (u : K), u ≠ 0 ∧ map (algebraMap A K) h₀ = h * C u := by
  obtain ⟨⟨h₀, _, u, hu, rfl⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) h
  exact ⟨h₀, algebraMap A K u, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hu,
    e.symm.trans (congrArg (h * ·) (map_C _ u))⟩

theorem aux_decl_16 (I : Ideal (aux_sym_123 N A)) (f : aux_sym_123 N A) (h : map (algebraMap A K) f ∈ I.map (map (algebraMap A K))) :
    ∃ u : A, u ≠ 0 ∧ C u * f ∈ I := by
  obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (aux_sym_123 N K) I f).1 h
  exact ⟨u, nonZeroDivisors.ne_zero hu, e⟩

end

variable {A K L : Type} [CommRing A] [IsDomain A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [Field L]
  {I : Ideal (aux_sym_123 N K)}

theorem aux_sym_110 (gb : mvpolyRingHomEvalDef_6) (ge : AuxNs48) (hM : AuxNs6188 n d a b I) (ψ : K →+* L) (ξ : Fin N → L)
    (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) (G : Fin (N - (n + 1)) → aux_sym_123 N A) (κ : Fin (N - (n + 1)) → Fin N)
    (hG : ∀ t, map (algebraMap A K) (G t) ∈ I) (h0 : map (algebraMap A K) (aux_sym_14 G id κ) ∉ I) :
    ∃ h : aux_sym_123 N A, map (algebraMap A K) h ∉ I ∧ ∀ f, map (algebraMap A K) f ∈ I → ∃ u : A, u ≠ 0 ∧ C u * (h * f) ∈ gen G := by
  obtain ⟨H, h, h1, h2, h3⟩ := aux_sym_3750 gb ge hM ψ ξ hξ
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (gb N A _ G).2.2.2 K (algebraMap A K)
  obtain ⟨u, u1, aux_sym_8753⟩ := swap ψ ξ H (aux_sym_10091 (algebraMap A K) G) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 (hG t))
    (fun e => h2 ((hξ _).1 e)) (fun t => h3 _ (hG t)) fun e => h0 (aux_sym_6691 _ id κ ▸ (hξ _).1 e)
  obtain ⟨h₀, v, v0, e⟩ := clear (A := A) (u * h)
  refine ⟨h₀, fun e' => ?_, fun f hf => aux_decl_16 (K := K) _ _ ?_⟩
  · rw [← hξ, e, eval₂_mul, eval₂_mul, eval₂_C] at e'
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) e'
  · rw [← aux_sym_8407, map_mul, e, mul_right_comm, mul_assoc u]
    exact Ideal.mul_mem_right _ _ (aux_sym_5345.mem_of_ideal_lem_10 aux_sym_8753 (h3 _ hf))

theorem aux_decl_21 (aux_sym_6682 : idealRingHomEvalDef_2) (gb : mvpolyRingHomEvalDef_6) (ge : AuxNs48) (hM : AuxNs6188 n d a b I) (ψ : K →+* L) (ξ : Fin N → L)
    (hξ : ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I) {q : ℕ} (G : Fin q → aux_sym_123 N A) (hG : ∀ j, G j ∈ I.comap (map (algebraMap A K)))
    (hr : AuxNs257 (N - (n + 1)) G)
    (hz : ∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 (gen G) φ x → aux_sym_7508 (I.comap (map (algebraMap A K))) φ x)
    (ld : ∀ (k : Type) [Field k] (φ : A →+* k) (ι : Fin (N - (n + 1)) → Fin q) κ x, aux_sym_7508 (gen G) φ x →
      eval₂ φ x (aux_sym_14 G ι κ) ≠ 0 → ∃ P : Ideal (aux_sym_123 N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
        ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι)) :
    ringHomEvalDef_3 (N - (n + 1)) G ∧ aux_decl_279 (gen G) = I.comap (map (algebraMap A K)) := by
  obtain ⟨p1, p2⟩ := aux_decl_50 hM
  have aux_sym_838 : (I.comap (map (algebraMap A K) : aux_sym_123 N A →+* aux_sym_123 N K)).IsPrime := Ideal.comap_isPrime _ _
  have le : gen G ≤ I.comap (map (algebraMap A K)) := Ideal.span_le.2 (Set.range_subset_iff.2 hG)
  have le' : ∀ ι : Fin (N - (n + 1)) → Fin q, gen (G ∘ ι) ≤ gen G := fun ι =>
    Ideal.span_mono (Set.range_comp_subset_range ι G)
  have loc : ∀ (k : Type) [Field k] (φ : A →+* k) x, aux_sym_7508 (gen G) φ x → ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : _),
      eval₂ φ x (aux_sym_14 G ι κ) ≠ 0 ∧ ∀ f ∈ I.comap (map (algebraMap A K)),
        ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι) := fun k _ φ x hx => by
    obtain ⟨ι, κ, h0⟩ := hr k φ x hx
    obtain ⟨P, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := ld k φ ι κ x hx h0
    obtain ⟨h, h1, h2⟩ := aux_sym_110 gb ge hM ψ ξ hξ (G ∘ ι) κ (fun t => hG _) fun e => h0 ((hz k φ x hx).2 _ e)
    refine ⟨ι, κ, h0, fun f hf => (aux_sym_4257 f).1 ?_⟩
    obtain ⟨u, u0, hu⟩ := h2 f hf
    have h3 : C u * (h * f) ∈ P := (aux_sym_4257 _).2 ⟨1, by simp, by rwa [one_mul]⟩
    refine (aux_sym_1323.mem_or_mem ((aux_sym_1323.mem_or_mem h3).resolve_left fun e => u0 (aux_sym_1492 u e))).resolve_left fun e => h1 ?_
    obtain ⟨g, aux_sym_6713, hg⟩ := (aux_sym_4257 h).1 e
    exact (aux_sym_838.mem_or_mem (le (le' ι hg))).resolve_left fun e => aux_sym_6713 ((hz k φ x hx).2 _ e)
  refine ⟨fun k _ φ x hx => ?_, le_antisymm (fun f hf => p2 _ fun l => ?_) fun f hf l => ?_⟩
  · obtain ⟨ι, κ, h0, h1⟩ := loc k φ x hx
    choose h h2 h3 using fun j => h1 _ (hG j)
    refine ⟨ι, κ, ∏ j, h j, fun j => ?_, ?_⟩
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
      exact Ideal.mul_mem_left _ _ (h3 j)
    · rw [eval₂_mul, eval₂_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h2 j) h0
  · obtain ⟨e, he⟩ := hf l
    exact ⟨e, by simpa using Ideal.mem_comap.1 (le he)⟩
  · obtain ⟨e, he⟩ := (aux_sym_6682 N A (Submodule.comap (LinearMap.toSpanSingleton (aux_sym_123 N A) (aux_sym_123 N A) f) (gen G))).2.2.2.2.1 1
      (fun k _ φ x hx => by
        obtain ⟨ι, κ, -, h1⟩ := loc k φ x ⟨hx.1, fun g hg => hx.2 g (Ideal.mul_mem_right f _ hg)⟩
        obtain ⟨h, h2, h3⟩ := h1 f hf
        exact absurd (hx.2 h (le' ι h3)) h2) l
    rw [mul_one] at he
    exact ⟨e, he⟩

end aux_sym_7646.W.AuxNs5389
