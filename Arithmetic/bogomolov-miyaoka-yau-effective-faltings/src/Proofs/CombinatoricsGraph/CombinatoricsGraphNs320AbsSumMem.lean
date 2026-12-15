module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CombinatoricsGraphNs320

variable {W : Type} [AddCommGroup W]

theorem abs_sum_mem_lem_44 {τ : Module.End ℤ W} {w : W} (h : τ w = w) (i : ℕ) : (τ ^ i) w = w := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem sum_mem_lem_1098 (τ : Module.End ℤ W) (t : W) (i : ℕ) :
    (τ ^ i) t - t = ∑ j ∈ Finset.range i, (τ ^ j) (τ t - t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih, map_sub, ← Module.End.mul_apply, ← pow_succ]
    abel

theorem combinatorics_graph_eq_lem_4404 {τ : Module.End ℤ W} {p : ℕ} (hτ : ∀ w, p ^ 2 • w = 0 → τ w = w) {k : ℕ} {u : W}
    (hu : p ^ (k + 2) • u = 0) (i : ℕ) : p ^ k • (τ ^ i) u = p ^ k • u := by
  have h : τ (p ^ k • u) = p ^ k • u := hτ _ (by rw [← mul_nsmul', ← pow_add, add_comm]; exact hu)
  rw [← map_nsmul, abs_sum_mem_lem_44 h]

theorem fin_place_eq_of_prime_spectrum_lem (p : ℕ) (hp : p.Prime) (k : ℕ) : ∀ (τ : Module.End ℤ W), (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ t : W, τ t ≠ t → p ^ (k + 1) • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0 := by
  induction k with
  | zero => intro τ _ t h1 h2; exact ⟨1, by simpa using h1, by simpa using h2⟩
  | succ k ih =>
    intro τ hτ t h1 h2
    by_cases h3 : p ^ (k + 1) • (τ t - t) = 0
    · exact ih τ hτ t h1 h3
    set u := τ t - t with hu
    have hsum : (τ ^ p) t - t = ∑ i ∈ Finset.range p, (τ ^ i) u := sum_mem_lem_1098 τ t p
    have hk : p ^ k • ((τ ^ p) t - t) = p ^ (k + 1) • u := by
      rw [hsum, Finset.smul_sum, Finset.sum_congr rfl fun i _ => combinatorics_graph_eq_lem_4404 hτ h2 i, Finset.sum_const,
        Finset.card_range, smul_comm, ← mul_nsmul', pow_succ]
    have h_step_hyp_34902 : ∀ w, p ^ 2 • w = 0 → (τ ^ p) w = w := fun w hw => abs_sum_mem_lem_44 (hτ w hw) p
    obtain ⟨j, hj1, hj2⟩ := ih (τ ^ p) h_step_hyp_34902 t (fun h => h3 (by rw [← hk, h, sub_self, smul_zero]))
      (by
        have e : p ^ (k + 1) • ((τ ^ p) t - t) = p • (p ^ k • ((τ ^ p) t - t)) := by rw [← mul_nsmul', ← pow_succ']
        rw [e, hk, ← mul_nsmul', ← pow_succ']; exact h2)
    exact ⟨p * j, by rwa [pow_mul], by rwa [pow_mul]⟩

end CombinatoricsGraphNs320

theorem abs_eq_lem_544 : CombinatoricsGraphNs320 := by
  intro W _ τ p hp hτ t m h1 h2
  rcases m with _ | m
  · exact absurd (by simpa using h2) (sub_ne_zero.mpr h1)
  · exact CombinatoricsGraphNs320.fin_place_eq_of_prime_spectrum_lem p hp m τ hτ t h1 h2

end Corollaries.LogCotangent
