import Proofs.WittVector.WittMvpolyPrime11

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_2376 aux_sym_6459 auxDef_260 aux_sym_10033 algHomDef_25 submoduleDef_14 aux_decl_148)

namespace AuxNs5878

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_9888 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n))
    (h : aux_sym_377 p (aux_sym_2376 n k τ) a ≤ E) : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : auxDef_1121 ι Unit s, aux_sym_2376 n k τ t = (aux_sym_6459 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [aux_sym_2376, aux_sym_6459]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * aux_sym_377 p (aux_sym_2376 (m + 1) k τ) a := by
    simp only [aux_sym_5167.E.AuxNs5223.aux_sym_6278, aux_sym_377, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, aux_sym_3308]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a ≤ p ^ m * E)

theorem aux_mem_lem_2761 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n))
    (hF : ∀ a ∈ F.support, aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a ≤ N) :
    aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ N F ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ _ = N
  have h1 : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ (Finsupp.single (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn) (N - aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a)) =
      N - aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a := by
    show Finsupp.weight (fun v : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n) => aux_sym_6459 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ (a + _) = aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a + aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ _ from map_add _ _ _, h1]
  omega

end AuxNs5878

open AuxNs5878 in
theorem aux_decl_665 : AuxNs5878 := by
  intro _ _ h_step_18817 h_step_34158 h_step_17488 ι s n k hn τ p _ E P hP m z' h_step_51707 aux_sym_6647
  set c : aux_sym_1256.aux_sym_7932 p := (z' aux_sym_6521).coeff 0 with h_step_47321
  have aux_sym_2239 : m.coeff 0 * c = 1 := by
    rw [h_step_47321, ← WittVector.mul_coeff_zero, h_step_51707, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at aux_sym_2239
    exact zero_ne_one aux_sym_2239
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : auxDef_1121 ι Unit s → AuxNs265 p := fun l => WittVector.teichmuller p (c⁻¹ ^ aux_sym_6459 n k τ l) * z' l with hx
  have hxt : (x aux_sym_6521).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show aux_sym_6459 n k τ (aux_sym_6521 : auxDef_1121 ι Unit s) = 1 from rfl, pow_one, ← h_step_47321, inv_mul_cancel₀ hc]
  have hW := aux_mem_lem_2761 (k := k) hn τ (p ^ (n - 1) * E)
    (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)
    fun a ha => aux_le_lem_9888 hn τ E a (((Finsupp.mem_supported (aux_sym_1256.aux_sym_7932 p) _).mp hP) ha)
  have h1 := h_step_18817 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (aux_sym_1256.aux_sym_7932 p) _ z' (aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * E)
      (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 := aux_sym_6647
  rw [h0, mul_zero] at h1
  have h2 : ev (aux_sym_1256.aux_sym_7932 p) _ x (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) = 0 := by
    rw [← h_step_34158 ι s n k hn τ p E _ x hxt]
    exact h1
  have aux_sym_6589 : (WittVector.teichmuller p c * m) * x aux_sym_6521 = 1 := by
    simp only [hx]
    rw [show aux_sym_6459 n k τ (aux_sym_6521 : auxDef_1121 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aux_sym_6521) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aux_sym_6521) by ring, hcc, h_step_51707, one_mul]
  rw [h_step_17488 ι s n k τ p P x _ hn hxt aux_sym_6589] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (aux_sym_1256.aux_sym_7932 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show aux_sym_6459 n k τ (Sum.inl l : auxDef_1121 ι Unit s) = aux_sym_10288 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ aux_sym_10288 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ aux_sym_10288 n k τ l *
        (m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end aux_sym_5167.aux_sym_10058.AuxNs5223
