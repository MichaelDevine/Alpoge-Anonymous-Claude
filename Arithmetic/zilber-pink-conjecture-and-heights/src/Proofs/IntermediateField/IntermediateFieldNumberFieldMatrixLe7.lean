import Proofs.NumberField.NumberFieldMatrixFinrank53
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
theorem aux_le_lem_3784 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (h_step_21356 : numberFieldFinrankDef_77) (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (aux_sym_10406 : aux_sym_2249.N.aux_sym_10207 S) {mm : ℕ} {D U₀ D' h_step_45381} (aux_sym_2417 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c)
    (mf' : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D' c) (aux_sym_1194 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_5888 S D D' c) (aux_sym_8208 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c N ζ)
    (h_step_17921 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D' h_step_45381 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ aux_sym_6930)
    (aux_sym_8784 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_315 S D U₀ mm c n₀) (aux_sym_6495 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_299 S D mm f c) (out : aux_sym_4729.AuxNs4961.auxDef_9336 S D D' mm 1) : ∃ c ≤ aux_sym_4729.A 70 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_1725 S D D' U₀ h_step_45381 f c := by
  obtain ⟨a, _, n0, aux_sym_3262⟩ := aux_sym_8784
  obtain ⟨N₀, aux_sym_3759, aux_sym_3308, c, _, h⟩ := finrank_log_le_lem aux_sym_8675 h_step_21356 mk aux_sym_3843 aux_sym_2417 mf' aux_sym_1194 aux_sym_8208 h_step_17921 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) ‹_› n0
  obtain ⟨_, st⟩ := aux_sym_10406 D
  obtain ⟨b, _, aux_sym_7769⟩ := aux_sym_6495
  obtain ⟨o, _, aux_sym_2141⟩ : ∃ o ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_9336 S D D' mm o := ⟨1, le_trans (by decide) aux_sym_8675, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ aux_sym_4729.A 46 aux_sym_6930 := hg.trans_le (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨e₀, _, de⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 60) (E.aux_le_lem_2516 (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 51) aux_sym_8675) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ aux_sym_8248 lo F _ r aux_sym_5389 aux_sym_6612
  obtain ⟨r₁, k₁, r1, aux_sym_1028, f1, aux_sym_3939, u, pl⟩ := aux_sym_3262 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, aux_sym_7974⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have aux_sym_5940 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have aux_sym_1247 : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have aux_sym_10151 : 2 ≤ Y := by linarith
  have aux_sym_4865 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, aux_sym_2249.N.AuxNs2220 R U t e F N τ → ∃ (p : ℕ) (v : AuxNs5604 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ AuxNs2054 mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ aux_decl_960 D.L e (aux_sym_4369 e 𝔱) F ∧ R'.aux_sym_8530 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := aux_decl_233 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, aux_sym_10535, cn, n1, aux_sym_6544, bp⟩ := aux_sym_7974 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos aux_sym_6612 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast aux_sym_3939) (aux_le_lem_4120 Z (aux_sym_7853 Z a) (aux_decl_233 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (aux_sym_1149 Z r1 (mul_pos aux_sym_6612 cl.1) (aux_sym_1028.trans (aux_le_lem_5854 X a))
          (aux_sym_1149 Z aux_sym_6612 cl.1 (aux_decl_233 (by linarith)) (aux_decl_233 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, aux_sym_8905, aux_sym_2622⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) aux_sym_10535) (aux_sym_8480 aux_sym_3308 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => aux_sym_10535 ((a.mul_right _).mul_left _), aux_sym_8905,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => aux_sym_10535 ((a.mul_left _).mul_left _)) cn aux_sym_8905.aux_sym_6542, aux_sym_6544, le_trans (by linarith)
        (hg ▸ aux_sym_4811 Z bp (aux_sym_2622.trans (aux_le_lem_5854 (aux_sym_4811 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, aux_sym_2249.N.AuxNs2220 R U t e F N τ) Y aux_sym_10151 (st k' y R U t B j gp e F _ aux_sym_8248.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (aux_ne_zero_lem_1136 R aux_sym_3759).1 (aux_ne_zero_lem_1136 R' aux_sym_3759).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, aux_sym_8905, aux_sym_4002, -, bp⟩ := aux_sym_4865 N τ m cl
    obtain ⟨N', h_step_55972, bN⟩ := aux_sym_7769 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ aux_sym_8248.fac.1 aux_sym_5389 ev aux_sym_8905 aux_sym_4002
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have aux_sym_2187 := Real.log_natCast_nonneg N
    have aux_sym_3490 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have aux_sym_10256 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have aux_sym_6523 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_step_55972⟩, bN.trans (aux_le_lem_5854 (le_trans (by linarith) (aux_sym_4811 Z (aux_decl_233 le_rfl)
      (aux_sym_6523.trans (aux_le_lem_4120 Z (aux_sym_7853 Z g) (aux_decl_233 aux_sym_10256) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, aux_sym_10535, aux_sym_8905, aux_sym_4002, aux_sym_6544, bp⟩ := aux_sym_4865 N τ m cl
  have := i.2.1
  have := aux_sym_1319 k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_step_21356 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (aux_le_lem_5854 (aux_sym_4811 aux_sym_10151 (aux_decl_233 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, aux_sym_10535, ?_, aux_sym_2141 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex aux_sym_8248 ev aux_sym_8905 aux_sym_4002 aux_sym_6544 m0
    fun l _ z => ?_⟩
  · push_cast
    exact aux_sym_4811 aux_sym_10151 ((le_add_of_nonneg_right (by positivity)).trans bp) (aux_le_lem_5854 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact eq_of_prime_lem_37 (aux_decl_43 R a) (aux_decl_43 R' a') (lo _ γ γ' (aux_iff_lem_440.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
end aux_sym_6671.aux_sym_3065.aux_sym_6115
