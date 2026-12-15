import Proofs.TensorLiouville.CoreArithmeticNs2818TensorLiouvilleStruct8

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818

open Polynomial IntermediateField

variable {Ω F K Ω' : Type} [Field Ω] [Field F] [Algebra Ω F] [Field K] [Field Ω'] [Algebra Ω' K]

theorem artin_galois_mem_lem_376 (T : Set F) (hT : adjoin Ω T = ⊤) (h : F →+* K)
    (M : IntermediateField Ω' K) (hc : ∀ c : Ω, h (algebraMap Ω F c) ∈ M)
    (hs : ∀ t ∈ T, h t ∈ M) (f : F) : h f ∈ M := by
  let N : IntermediateField Ω F := (M.toSubfield.comap h).toIntermediateField hc
  have hN : adjoin Ω T ≤ N := adjoin_le_iff.mpr hs
  rw [hT] at hN
  exact hN (mem_top (x := f))

omit [Algebra Ω' K] in
theorem sum_eq_lem_738 {ι : Type} [Fintype ι] (a b : ι → ℕ → F) :
    ((fun n => ∑ k, a k n * b k n : ℕ → F) : TensorLiouvilleStruct8 F) = ∑ k, (a k : TensorLiouvilleStruct8 F) * (b k : TensorLiouvilleStruct8 F) := by
  have e : (fun n => ∑ k, a k n * b k n : ℕ → F) = ∑ k, a k * b k := by
    funext n
    simp [Finset.sum_apply]
  rw [e]
  exact (map_sum (Filter.Germ.coeRingHom ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ))
    (fun k => a k * b k) Finset.univ).trans (Finset.sum_congr rfl fun k _ => map_mul _ _ _)

theorem artin_galois_eq_of_sum_lem_28 {ι : Type} [Fintype ι] (b : ι → F) (φ : ℕ → F →+* F) (ψ : ℕ → Ω →+* Ω)
    (hφ : ∀ n c, φ n (algebraMap Ω F c) = algebraMap Ω F (ψ n c)) (G : TensorLiouvilleStruct8 F →+* K)
    (κ : TensorLiouvilleStruct8 Ω →+* Ω') (hG : ∀ w, G (tensorLiouvilleDef_100 (fun _ => algebraMap Ω F) w) = algebraMap Ω' K (κ w))
    (M : IntermediateField Ω' K) (hb : ∀ k, G ((fun n => φ n (b k) : ℕ → F) : TensorLiouvilleStruct8 F) ∈ M)
    (v : ℕ → F) (core_arithmetic_eq_lem_15176 : ∀ n, ∃ c : ι → Ω, v n = ∑ k, algebraMap Ω F (c k) * b k) :
    G ((fun n => φ n (v n) : ℕ → F) : TensorLiouvilleStruct8 F) ∈ M := by
  choose c hc using core_arithmetic_eq_lem_15176
  have h1 : (fun n => φ n (v n) : ℕ → F) =
      fun n => ∑ k, algebraMap Ω F (ψ n (c n k)) * φ n (b k) := by
    funext n
    rw [hc n, map_sum]
    simp only [map_mul, hφ]
  rw [h1, sum_eq_lem_738, map_sum]
  refine M.sum_mem fun k _ => ?_
  rw [map_mul]
  refine M.mul_mem ?_ (hb k)
  have h2 := hG ((fun n => ψ n (c n k) : ℕ → Ω) : TensorLiouvilleStruct8 Ω)
  rw [tensor_liouville_eq_lem_334] at h2
  rw [h2]
  exact M.algebraMap_mem _

theorem artin_galois_eq_lem_826 (S : IntermediateField Ω' K) (h : F →+* S)
    (hS : adjoin Ω' (Set.range fun f => (h f : K)) = S) : adjoin Ω' (Set.range h) = ⊤ := by
  apply map_injective S.val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]
  exact hS

theorem artin_galois_prop_lem_2080 (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) {x : F} (hx : Transcendental Ω x) :
    Transcendental Ω (τ x) := by
  rw [transcendental_iff_injective, injective_iff_map_eq_zero] at hx ⊢
  intro p hp
  have hs : τ.symm.toRingHom.comp (algebraMap Ω F) = (algebraMap Ω F).comp σ.symm.toRingHom := by
    ext c
    apply τ.injective
    simp [hτ]
  have h1 : aeval x (p.map σ.symm.toRingHom) = τ.symm.toRingHom (aeval (τ x) p) := by
    rw [aeval_def, aeval_def, eval₂_map, ← hs, hom_eval₂]
    simp
  rw [hp, map_zero] at h1
  have h2 := hx _ h1
  exact (Polynomial.map_eq_zero_iff σ.symm.injective).mp h2

theorem artin_galois_prop_lem_1228 [Algebra (TensorLiouvilleStruct8 Ω) K] (G : TensorLiouvilleStruct8 F →+* K)
    (hK : algebraMap (TensorLiouvilleStruct8 Ω) K = G.comp (tensorLiouvilleDef_100 fun _ => algebraMap Ω F)) (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) : Transcendental (TensorLiouvilleStruct8 Ω) (G (t : TensorLiouvilleStruct8 F)) := by
  rw [transcendental_iff_injective]
  intro p q hpq
  simp only [aeval_def, hK, ← hom_eval₂] at hpq
  exact inj_eq_lem_540 t ht (G.injective hpq)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.CoreArithmeticNs2818
