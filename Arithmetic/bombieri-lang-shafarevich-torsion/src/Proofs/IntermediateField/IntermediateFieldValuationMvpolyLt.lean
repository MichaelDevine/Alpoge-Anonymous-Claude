import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe11
import Proofs.Submodule.SubmoduleAlgHomFilterNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem12

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs2488
open Set AuxNs5267.aux_sym_2504.J IntermediateField Submodule Filter
open aux_sym_9017.AuxNs1754.AuxNs4330

variable {F K κ : Type} [Field F] [Field K] [Algebra F K] {M n : ℕ} {x : Fin M → K}

theorem aux_sym_153 {s : Fin n → K} (s0 : s ≠ 0) (g : auxDef_3098 F (range s)) (x : Fin M → K) : ∃ θ ≠ (0 : K), ∃ c, 0 < c ∧ ∀ i, θ * x i ∈ aux_sym_251 F s ^ c := by
  obtain ⟨o, (h : s o ≠ 0)⟩ := Function.ne_iff.1 s0
  have aux_sym_5862 : adjoin F (range fun j => s j / s o) = ⊤ := top_le_iff.1 (g.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rw [← div_div_div_cancel_right₀ h]
    exact div_mem (subset_adjoin F (range fun j => s j / s o) ⟨i, rfl⟩) (subset_adjoin F (range fun j => s j / s o) ⟨j, rfl⟩))))
  obtain ⟨d, d0, e⟩ := AuxNs1749.den (Z := span F (range fun j => s j / s o)) (subset_span ⟨o, div_self h⟩) (fun i => subset_span ⟨i, rfl⟩) aux_sym_5862 x
  obtain ⟨c, p, c0⟩ := (e.and (eventually_gt_atTop 0)).exists
  have le : span F {s o} * span F (range fun j => s j / s o) ≤ aux_sym_251 F s := by
    rw [span_mul_span]
    refine span_mono ?_
    rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (mul_div_cancel₀ _ h).symm⟩
  refine ⟨s o ^ c * d, mul_ne_zero (pow_ne_zero _ h) d0, c, c0, fun i => pow_le_pow_left' le c ?_⟩
  rw [mul_pow, mul_assoc]
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) c) (p i)

theorem aux_decl_348 [Fintype κ] {l : ℕ} {X : K} {e : Fin l → K} {h : κ → K} (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) (aux_sym_2679 : X ≠ 0) (hX : X ∈ range x)
    (he : ∀ j, X * e j ∈ range x) (e0 : ∀ j, e j ≠ 0) (aux_sym_6281 : ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) (tb : IsTranscendenceBasis F h) (d : K) :
    ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a)) ∈ aux_sym_251 F x ^ A := by
  have hX' : X ∈ aux_sym_251 F x := subset_span hX
  have aux_sym_7719 (j) : X * e j ∈ aux_sym_251 F x := subset_span (he j)
  choose A hA using aux_sym_6281
  obtain ⟨p, hp, q, hq, r⟩ := aux_sym_10745 aux_sym_2679 o top (aux_sym_5734 hX' aux_sym_7719) (fun i => ⟨1, 0, by
    simpa [aux_sym_2679] using show x i ∈ aux_sym_251 F x from subset_span (mem_range_self i)⟩) d⁻¹
  obtain ⟨P, P0, w⟩ := aux_lem_19754 tb (aux_sym_5734 hX' aux_sym_7719) (fun i => hA i ▸ aux_decl_54 hX' aux_sym_7719 e0 _) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  obtain ⟨a, ν, t⟩ := mul_mem w (prod_mem (t := Finset.univ) fun i _ => pow_mem (show (h i)⁻¹ ∈ aux_sym_5734 hX' aux_sym_7719 by
    rw [hA, ← Finset.prod_inv_distrib]
    simpa only [Pi.neg_apply, zpow_neg] using aux_decl_54 hX' aux_sym_7719 e0 (-A i)) (γ i))
  refine ⟨P, γ, a + ∑ j, (∑ j, ν j - ν j), ∑ j, ν j, m, ?_⟩
  · rw [pow_add (aux_sym_251 F x)]
    convert Submodule.mul_mem_mul t (aux_sym_176 hX' aux_sym_7719 (fun j => ∑ j, ν j - ν j) le_rfl) using 1
    have : (∏ j, e j) ^ ∑ j, ν j = (∏ j, e j ^ ν j) * ∏ j, e j ^ (∑ j, ν j - ν j) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))]
    simp only [inv_pow, Finset.prod_inv_distrib]
    rw [this, ← r, div_eq_mul_inv, mul_inv, pow_add]
    ring

theorem aux_sym_3987 (ch : aux_sym_9017.prodDef_39) : aux_sym_9017.mvpolyAevalProdDef_3 := by
  intro F K _ _ _ _ fg κ _ _ y D aux_sym_4243 m m0 n s s0 kl g
  obtain ⟨Z₀, aux_sym_5944⟩ := id fg
  obtain ⟨h_step_41578, (n0 : s h_step_41578 ≠ 0)⟩ := Function.ne_iff.1 s0
  have : Nonempty (Fin n) := ⟨h_step_41578⟩
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := SubmoduleAlgHomNs4.aux_decl_61 (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × Fin n)
    (fun O _ _ _ s => AuxNs1749.prod_le_of_finset_lem_28 O s) (fun u => s u.2.2.2 ≠ 0 ∧ (∀ i, ∃ A : Fin u.1 → ℤ, u.2.2.1 i = ∏ j, u.2.1 j ^ A j) ∧
      s u.2.2.2 = (∏ j, u.2.1 j) * (aux_sym_7980 D u.2.2.1 / ∏ c, u.2.2.1 c) ^ m)
    (fun u => range u.2.1 ∪ range fun j => s j / s u.2.2.2) (fun _ => (finite_range _).union (finite_range _)) (fun O aux_sym_7136 => by
      obtain ⟨o, aux_sym_4537⟩ := Finite.exists_max fun j => O.valuation (s j)
      have p := ((Valuation.pos_iff _).2 n0).trans_le (aux_sym_4537 h_step_41578)
      obtain ⟨l, e, h, aux_sym_2833, q⟩ := ch F K fg κ y D aux_sym_4243 m m0 _ ((Valuation.pos_iff _).1 p) (kl o) O aux_sym_7136
      exact ⟨⟨l, e, h, o⟩, ⟨(Valuation.pos_iff _).1 p, q⟩, union_subset (range_subset_iff.2 aux_sym_2833) (range_subset_iff.2 fun j =>
        (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ p).2 (aux_sym_4537 j))))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 aux_sym_7858 using fun i => SubmoduleAlgHomNs4.aux_sym_287 (hL i) (u i).2.1
  obtain ⟨N, hN⟩ := h3 (L + 2)
  obtain ⟨θ, t0, c, c0, hc⟩ := aux_sym_153 s0 g x
  have top : adjoin F (range x) = ⊤ := top_le_iff.1 (aux_sym_5944.ge.trans (adjoin.mono _ _ _ ((subset_union_right.trans (subset_insert _ _)).trans h1)))
  have a1 (i) : X i ∈ range x := mul_one (X i) ▸ (h2 i).2.2 1 (.inl rfl)
  have a2 (i j) : X i * e i j ∈ range x := (h2 i).2.2 _ (insert_subset_insert subset_union_left (e1 i j))
  refine ⟨M, b, L, N, c, x, X, e, fun i => (u i).2.2.1, θ, ⟨(insert_subset_insert subset_union_left).trans h1, fun i =>
    ⟨(h2 i).2.1, a1 i, a2 i, (u i).2.2.2, (h2 i).1.1, fun j => ?_, ?_⟩, hN⟩, top, t0, c0, hc, fun i d _ => ?_⟩
  · rw [mul_div_assoc]
    exact (h2 i).2.2 _ (.inr (.inr ⟨j, rfl⟩))
  · rw [e2]
    exact (h2 i).1.2.2
  · obtain ⟨⟨p, q, r⟩, x0, -⟩ := h2 i
    rw [r, ← e2, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at p
    exact aux_decl_348 (h1 (.inl rfl)) top x0 (a1 i) (a2 i) (fun j => p.1 j (Finset.mem_univ j))
      (fun a => (q a).elim fun A hA => (aux_sym_7858 i A).imp fun _ z => hA.trans z)
      (of_derivation_lem_255 aux_sym_4243.tb fun z => p.2 (by rw [z, zero_div, zero_pow m0.ne'])) d

end aux_sym_9017.AuxNs2488
