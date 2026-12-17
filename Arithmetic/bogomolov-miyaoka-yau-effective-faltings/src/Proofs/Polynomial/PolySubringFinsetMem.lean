import Proofs.Derivation.DerivationPolyAlgHom
import Proofs.Ideal.IdealLocalizationRingHomEqZero2

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace AuxNs3731
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem aux_mem_lem_1421 {R : Subring K} (c : AuxStruct121 K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [AuxStruct121.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (aux_sym_6336 (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (alg_hom_mem_of_subring_lem (hp i j)) (pow_mem (aux_sym_6336 (by simp)) _)

theorem aux_mem_lem_1548 {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using alg_hom_mem_of_subring_lem ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end AuxNs3731
open AuxNs3731

theorem aux_lem_17479 (h : AuxStruct171) : AuxNs96 := by
  intro K L _ _ _ _ _ _
  refine ⟨aux_lem_16031, fun m Q d k Δ => ⟨subring_of_derivation_lem Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.aux_sym_10633 b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.aux_sym_7565 b c hc
      exact aux_lem_7105.2 ⟨fun _ => alg_hom_mem_of_subring_lem, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.aux_sym_10633 b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (aux_mem_lem_1421 c fun i j => ((G.aux_sym_7565 b c hc).2.1.coeff i j).2)
    refine aux_eq_zero_lem_2106 (Δ.aux_sym_10633 b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.aux_sym_10633 b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.aux_sym_7565 b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.aux_sym_452 K L m Q R c g
      exact (aux_eq_zero_lem_1735 H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (aux_lem_7105.2 ⟨fun _ => alg_hom_mem_of_subring_lem, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (aux_sym_6336 (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((aux_sym_2795 H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [aux_sym_2795 H]
  · exact part false
  · exact part true
  · have aux_sym_1305 : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      aux_lem_3770 le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (aux_eq_zero_lem_1735 H (l false) ⟨Δ.f, (G.mem false).2⟩ aux_sym_1305 (l true (G.mem true).2)
      (aux_mem_lem_1548 (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, aux_sym_6336 ⟨i, by simp⟩⟩
    · refine ⟨2, aux_sym_6336 ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 aux_sym_1305)]

end aux_sym_5167.AuxNs99
