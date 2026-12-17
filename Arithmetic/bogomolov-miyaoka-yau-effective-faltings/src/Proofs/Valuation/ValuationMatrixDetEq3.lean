import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

namespace ValuationMatrixNs6

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem aux_eq_lem_14728 {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem sum_eq_lem_8 (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem mem_of_submodule_lem_80 {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem finset_of_nnreal_lem_5 (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem aux_eq_zero_lem_980 (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem aux_lem_16420 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : AuxNs3290 b ν (Fin.append e₀ e₁)) : AuxNs3290 b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_eq_lem_8, finset_of_nnreal_lem_5, aux_eq_zero_lem_980] at h1
  simpa using h1

theorem sum_eq_of_submodule_linear_map_lem {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (aux_sym_6589 : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem aux_sym_6589 (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [sum_eq_lem_8, hx, sub_add_cancel]⟩

theorem sum_of_submodule_linear_map_lem (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    aux_decl_310 ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have h_step_4176 : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (mem_of_submodule_lem_80 hk i)).1
  have aux_sym_6142 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_submodule_lem_80 hk i)).2
  unfold aux_decl_310
  congr 1
  ext s
  constructor
  · rintro ⟨v, aux_sym_6589, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := sum_eq_of_submodule_linear_map_lem hk hc a aux_sym_6589 hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [sum_eq_lem_8]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (h_step_4176 i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [sum_eq_lem_8, map_add, map_sum, map_smul, aux_sym_6142]

theorem of_valuation_submodule_lem_2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : AuxNs3290 b ν (Fin.append k c)) : AuxNs3290 b (aux_decl_310 ν f W) fun j => f (c j) := by
  intro a
  show aux_decl_310 ν f W (∑ j, a j • f (c j)) = _
  rw [sum_of_submodule_linear_map_lem ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, finset_of_nnreal_lem_5]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [aux_eq_zero_lem_980]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem aux_lem_44 (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨aux_sym_6640, aux_sym_969⟩ := submodule_lin_indep_eq_lem_5 (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := submodule_lin_indep_eq_lem_5 (W.map f)
  choose c h_step_37944 hcf using fun j => Submodule.mem_map.mp (aux_sym_10392 (W.map f) j)
  have he : (fun j => f (c j)) = aux_sym_363 (W.map f) := funext hcf
  exact ⟨_, _, aux_sym_363 (W ⊓ LinearMap.ker f), c, aux_sym_969, aux_sym_6640, h_step_37944, he ▸ hy1, he ▸ hy2⟩

theorem lin_indep_of_submodule_linear_map_lem {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have aux_sym_6142 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_submodule_lem_80 hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), sum_eq_lem_8] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, aux_sym_6142] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem submodule_eq_of_linear_map_lem_2 {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (mem_of_submodule_lem_80 hk i)).1
    | right j => simpa using hc j
  · intro v aux_sym_6589
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem aux_sym_6589
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := sum_eq_of_submodule_linear_map_lem hk hc a aux_sym_6589 ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem det_ne_zero_lem {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem eq_of_valuation_submodule_lem (hN : valuationNnrealDef_6) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (h_step_2341 : AuxNs3290 b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    aux_sym_6360 (aux_sym_10069 Ω ν (Fin.append k c)) = aux_sym_6360 (aux_sym_10069 Ω ν k) + aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_submodule_lem_80 he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using mem_of_submodule_lem_80 he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ mem_of_submodule_lem_80 hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : aux_sym_10069 Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).aux_sym_3275 ν n e₀ (Matrix.of g₁) (aux_lem_16420 h_step_2341)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : aux_sym_10069 Ω (aux_decl_310 ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).aux_sym_3275 (aux_decl_310 ν f W) m (fun j => f (e₁ j)) h (of_valuation_submodule_lem_2 he₀ he1 h_step_2341)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : aux_sym_10069 Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).aux_sym_3275 ν (n + m) (Fin.append e₀ e₁) G h_step_2341
  have aux_sym_6395 : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have h_step_41509 : G.det ≠ 0 := det_ne_zero_lem G (hG ▸ hi)
  rw [aux_sym_6395] at h_step_41509
  rw [v1, v2, v3, aux_sym_6395, map_mul, aux_lem_10854]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul h_step_41509)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul h_step_41509)

end Local

section auxDef_12271

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem of_submodule_linear_map_lem_2 {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : aux_sym_309 N ν (Fin.append k c)) :
    aux_sym_309 N (fun b => aux_decl_310 (ν b) f W) fun j => f (c j) := by
  intro γ b b' h_step_27897 a
  show aux_decl_310 (ν b') f W (∑ j, a j • f (c j)) = aux_decl_310 (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [sum_of_submodule_linear_map_lem (ν b') hk hc a, sum_of_submodule_linear_map_lem (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_step_27897 (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [aux_eq_lem_14728 (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' h_step_27897 (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [aux_eq_lem_14728 (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end auxDef_12271

end ValuationMatrixNs6

open Module ValuationMatrixNs6

theorem aux_lem_15120 : auxDef_11481 := by
  intro hN hM hSub h_step_6052 _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, aux_sym_6822⟩ := aux_lem_44 f W
  have hi := lin_indep_of_submodule_linear_map_lem hk hki hfi
  have hs := submodule_eq_of_linear_map_lem_2 hk hc aux_sym_6822
  have h_step_42474 : AuxNs1126 ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, aux_sym_3331⟩, aux_sym_9466⟩ := h_step_6052 L Ω t hB V V' V'' ν _ _ h_step_42474 hi
  have hq : AuxNs1126 (fun b => aux_decl_310 (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).linear_map_nnreal_fld_2 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), aux_sym_6822,
      of_submodule_linear_map_lem_2 hk hc aux_sym_3331, ?_⟩
    obtain ⟨a, ha, hp⟩ := aux_sym_9466
    exact ⟨a, ha, fun b hb => of_valuation_submodule_lem_2 hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : AuxNs1126 ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : AuxNs1126 (fun b => aux_decl_310 (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [aux_sym_6822]; exact hq
  obtain ⟨hK1, hK2, -⟩ := h_step_6052 L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨h_step_8187, h_step_21208, -⟩ := h_step_6052 L Ω t hB V' V' V' (fun b => aux_decl_310 (ν b) f W) m _ hq' hfi
  have aux_sym_2202 : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) (Fin.append k c))) =
      (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) k)) + fun b => aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, h_step_2341⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := AuxNs420.finrank_eq_lem (aux_lem_16420 h_step_2341) h₀
    have aux_sym_4352 : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := AuxNs420.finrank_eq_lem h_step_2341 h₁
    have aux_sym_4074 : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have aux_sym_4595 : s = m := by omega
    subst hrn aux_sym_4595
    exact eq_of_valuation_submodule_lem hN h₀ h₁ h_step_2341 hk hc hi
  have e1 : aux_sym_2348 ν W = aux_sym_181 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : aux_sym_2348 ν (W ⊓ LinearMap.ker f) = aux_sym_181 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (ν b) k) := by
    rw [← hK2, hk]
  have aux_sym_7858 : aux_sym_2348 (fun b => aux_decl_310 (ν b) f W) (W.map f) =
      aux_sym_181 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_sym_10069 Ω (aux_decl_310 (ν b) f W) fun j => f (c j)) := by
    rw [← h_step_21208, aux_sym_6822]
  rw [e1, e2, aux_sym_7858, aux_sym_2202, (hM L Ω t hB).fld_1035.add _ _ hK1 h_step_8187]
  ring

end aux_sym_5167.AuxNs6291
