import Proofs.Valuation.ValuationFinrankSubmodule4

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

namespace ValuationSubmoduleNs7

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem sum_eq_lem_804 (h : AuxNs420 b ν W) {v : V} (aux_sym_6589 : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), AuxNs3290 b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at aux_sym_6589
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 aux_sym_6589
  exact ⟨r, e, a, he, ha⟩

theorem aux_eq_lem_118 (h : AuxNs420 b ν W) {v : V} (aux_sym_6589 : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := sum_eq_lem_804 h aux_sym_6589
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem aux_eq_zero_lem_13 (h : AuxNs420 b ν W) {v : V} (aux_sym_6589 : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := sum_eq_lem_804 h aux_sym_6589
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem le_of_nnreal_lem_177 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : aux_sym_6360 y ≤ aux_sym_6360 x := by
  unfold aux_sym_6360
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem aux_le_lem_1525 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : GaloisFinrankAlgHomStruct L t)
    {φ ψ : aux_sym_3292 L t → ℝ} (hφ : AuxNs46 φ) (hψ : AuxNs46 ψ) (h : ∀ b, φ b ≤ ψ b) : aux_sym_181 φ ≤ aux_sym_181 ψ := by
  have hd : AuxNs46 fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.fld_1035.add _ _ hd hφ]
  have := hm.fld_1035.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end ValuationSubmoduleNs7

open Module ValuationSubmoduleNs7
open scoped NNReal

theorem aux_lem_14405 : auxDef_4508 := by
  unfold auxDef_4508 auxDef_10499
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have h_step_13936 := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, aux_sym_6589, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ aux_sym_6589, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : aux_sym_3292 L t, ∃ v ∈ W, l v = 1 ∧ ν b v = aux_decl_310 (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).linear_map_nnreal_fld_2 (ν b) l W (hW.1 b)).2 1 h1
  have h_step_50213 : ∀ (b : aux_sym_3292 L t) v, v ∈ W → l v ≠ 0 → aux_decl_310 (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v aux_sym_6589 hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : aux_decl_310 (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ aux_sym_6589, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [aux_eq_lem_118 (hW.1 b) aux_sym_6589, map_inv₀] at hle
    calc aux_decl_310 (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have h_step_27044 : ∀ b : aux_sym_3292 L t, 0 < aux_decl_310 (ν b) l W 1 := fun b => by
    obtain ⟨v, aux_sym_6589, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := aux_eq_zero_lem_13 (hW.1 b) aux_sym_6589 h0
    simp [this] at hlv
  have h_step_54401 : ∀ b : aux_sym_3292 L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ aux_decl_310 (ν b) l W 1 := by
    intro b h
    obtain ⟨v, aux_sym_6589, hlv, he⟩ := hq b
    have := h v aux_sym_6589
    rwa [hlv, map_one, one_mul, he] at this
  have h_step_15514 : ∀ b : aux_sym_3292 L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → aux_decl_310 (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, aux_sym_6589, hlv, aux_sym_10764⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((h_step_50213 b v aux_sym_6589 hlv).trans (aux_sym_10764.trans_eq (mul_comm _ _))) hb
  have hQ := hd.aux_sym_8109 ν l W hW
  have h_step_39849 := h_step_13936.line (fun b => aux_decl_310 (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have aux_sym_8921 : aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker l) = aux_sym_181 fun b => aux_sym_6360 (aux_decl_310 (ν b) l W 1) := by
    rw [← hQ.2, htop, h_step_39849.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => aux_sym_6360 (φ b)) = fun b => aux_sym_6360 (aux_decl_310 (ν b) l W 1) :=
      funext fun b => congrArg aux_sym_6360 (le_antisymm (h_step_54401 b (h b).1) (h_step_15514 b (h b).2))
    rw [e]
    exact h_step_39849.1
  · rw [aux_sym_8921]
    exact aux_le_lem_1525 hm h_step_39849.1 hS fun b => le_of_nnreal_lem_177 (pos_iff_ne_zero.2 (hφ b)) (h_step_54401 b (h b))
  · rw [aux_sym_8921]
    exact aux_le_lem_1525 hm hS h_step_39849.1 fun b => le_of_nnreal_lem_177 (h_step_27044 b) (h_step_15514 b (h b))

end aux_sym_5167.AuxNs6291.Height
