import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq15
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler4
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1590
open MvPolynomial IntermediateField Set
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)

theorem aux_sym_734 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_5809 : AuxNs2186.auxDef_11003) : AuxNs2186.auxDef_6416 := by
  intro k K _ _ _ _ fg σ _ _ u D aux_sym_4243 ac m m0 f aux_sym_6568
  obtain ⟨O, aux_sym_8177, aux_sym_2268⟩ : ∃ O, aux_sym_9017.aux_sym_10287 k O ∧ ¬ aux_sym_9017.aux_sym_6738 D O m f 1 := by
    by_contra n
    exact aux_sym_6568 fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := aux_sym_9394 k K fg σ u D aux_sym_4243 O aux_sym_8177
  obtain ⟨w, i, aux_sym_3308, un⟩ := (aux_sym_9242 k K fg σ u D aux_sym_4243 O aux_sym_8177).resolve_left fun h => aux_sym_2268 (by
    clear aux_sym_2268 aux_sym_6568
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 aux_sym_3308 un, one_mul] at aux_sym_2268
  obtain ⟨⟨D', h_step_34112, -⟩, ch⟩ := aux_sym_7649 k K fg σ w aux_sym_3308.1
  have aux_sym_7167 : aux_sym_7980 D w * aux_sym_7980 D' u = 1 := ((ch u D aux_sym_4243).2 D' h_step_34112 u).symm.trans (aux_sym_9017.AuxNs5130.eq_of_derivation_lem_599 aux_sym_4243.dual)
  have g1 : f * aux_sym_7980 D' u ^ m ∉ O := fun o => aux_sym_2268 (by
    have : f = f * aux_sym_7980 D' u ^ m * aux_sym_7980 D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (aux_sym_7980 D' u), aux_sym_7167, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * aux_sym_7980 D' u ^ m = g at g1
  have aux_sym_6713 : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, aux_sym_1403, e0, c0, d0⟩ := (aux_sym_4978 k K fg σ O w i aux_sym_3308).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have aux_sym_8277 : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ aux_sym_10910 k O (η ∘ some) := fun a => aux_decl_774 aux_sym_3308.2.1 aux_sym_3308.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := aux_sym_7798 aux_sym_8177.2 fun o => by
    cases o
    exacts [aux_lem_14276 O aux_sym_1403 e0 c0, aux_sym_9017.AuxNs5130.aux_mem_lem_317 aux_sym_3308.2.1 aux_sym_3308.2.2 _]
  obtain ⟨s, s1, s2, aux_sym_7098⟩ := aux_decl_367 O θ χ₀ (aux_sym_10910 k O η) aux_sym_1403 e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := aux_sym_8277 a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, aux_sym_7015, eA⟩ := aux_mem_lem_575 s1 s2 aux_sym_7098
  obtain ⟨ψ, Q, h_step_4605, e1, d1⟩ := aux_sym_713 η χ₀ fun n => aux_sym_8277 _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, h_step_4605, one_mul]
    exact d0
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := (aux_sym_5809 k K σ).2 η aux_sym_3308.1.1
  obtain ⟨χ, aux_sym_551, ir⟩ := aux_sym_4725 fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((aux_sym_7635 χ aux_sym_551 ir).le (RingHom.mem_ker.2 e2))
  have h_step_41719 : aeval η χ = 0 := RingHom.mem_ker.1 aux_sym_551
  rw [pderiv_mul, map_add, map_mul _ χ, h_step_41719, zero_mul, add_zero] at d2
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_2728 mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, aux_sym_7015, one_mul])
  rw [map_mul, map_mul] at aux_sym_1323
  refine ⟨η, q, χ, A, B, i, D', ?_, h_step_34112, ir, h_step_41719, aux_sym_1492 χ (by rw [h_step_41719, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_1323), right_ne_zero_of_mul aux_sym_1323,
    (eval_X _).symm.trans (aux_sym_1492 (X (some i)) (by rw [aeval_X]; exact aux_sym_3308.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, aux_sym_6713]
end AuxNs2186.AuxNs1590
