module

public import Mathlib

@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6756

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def aux_sym_2528 (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

def auxDef_9097 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => aux_sym_2528 φ (f (single l 1))

theorem aux_eq_lem_8268 (a b : ℕ →₀ R) : aux_sym_2528 φ (a + b) = aux_sym_2528 φ a + aux_sym_2528 φ b := by ext; simp [aux_sym_2528]

theorem aux_eq_lem_3440 (c : R) (a : ℕ →₀ R) : aux_sym_2528 φ (c • a) = φ c • aux_sym_2528 φ a := by
  ext; simp [aux_sym_2528]

theorem aux_eq_lem_6980 (l : ℕ) (c : R) : aux_sym_2528 φ (single l c) = single l (φ c) := by
  simp [aux_sym_2528]

theorem aux_eq_lem_6150 (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    auxDef_9097 φ f (single l 1) = aux_sym_2528 φ (f (single l 1)) := by
  simp [auxDef_9097]

theorem aux_eq_lem_3173 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    auxDef_9097 φ f (aux_sym_2528 φ a) = aux_sym_2528 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_2528]
  | add x y hx hy => rw [aux_eq_lem_8268, map_add, hx, hy, map_add, aux_eq_lem_8268]
  | single l c =>
    rw [aux_eq_lem_6980, ← smul_single_one, map_smul, aux_eq_lem_6150, ← smul_single_one _ c, map_smul,
      aux_eq_lem_3440]

theorem aux_eq_lem_8765 : auxDef_9097 φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [aux_eq_lem_6150, aux_eq_lem_6980]

theorem aux_eq_lem_13826 (f f' : Module.End R (ℕ →₀ R)) : auxDef_9097 φ (f * f') = auxDef_9097 φ f * auxDef_9097 φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [aux_eq_lem_6150, aux_eq_lem_3173]

theorem linear_map_eq_lem_55 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    auxDef_9097 φ f ∘ₗ auxDef_9097 φ f' = LinearMap.id :=
  (aux_eq_lem_13826 φ f f').symm.trans (by rw [show f * f' = 1 from h, aux_eq_lem_8765]; rfl)

def auxDef_4781 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (auxDef_9097 φ g.toLinearMap) (auxDef_9097 φ g.symm.toLinearMap)
    (linear_map_eq_lem_55 φ g.comp_symm) (linear_map_eq_lem_55 φ g.symm_comp)

theorem eq_of_linear_map_lem_7 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    auxDef_4781 φ g a = auxDef_9097 φ g.toLinearMap a := by
  rfl

structure AuxNs5263 where
  sec : K → R
  fld_1523 : sec 0 = 0
  aux_sym_511 : sec 1 = 1
  fld_2428 : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : AuxNs5263 φ)

def AuxNs5263.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.fld_1523

theorem AuxNs5263.aux_eq_lem_11972 (a : ℕ →₀ K) : aux_sym_2528 φ (T.lift a) = a := by
  ext; simp [aux_sym_2528, AuxNs5263.lift, T.fld_2428]

theorem AuxNs5263.aux_eq_lem_41 (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [AuxNs5263.lift, T.aux_sym_511]

theorem AuxNs5263.aux_subset_lem_86 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem AuxNs5263.aux_lem_11091 {a : ℕ →₀ R} (h : aux_sym_2528 φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [aux_sym_2528] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem AuxNs5263.aux_lem_522 {f : Module.End R (ℕ →₀ R)} (h : auxDef_9097 φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.aux_lem_11091 (a := (f - 1) a) <| by
    have e := aux_eq_lem_3173 φ f a; rw [h] at e; ext n; simpa [aux_sym_2528, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem AuxNs5263.aux_lem_29120 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (aux_sym_6589 : ∀ l, aux_sym_2528 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), auxDef_4781 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : auxDef_9097 φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [aux_eq_lem_6150, F, aux_sym_6589]
  have hG : auxDef_9097 φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [aux_eq_lem_6150, G, T.aux_eq_lem_11972]
  have u1 := T.aux_lem_522 (f := G * F) (by rw [aux_eq_lem_13826, hG, hF]; ext; simp)
  have aux_sym_8753 := T.aux_lem_522 (f := F * G) (by rw [aux_eq_lem_13826, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 aux_sym_8753
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) aux_sym_8753.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem eq_of_lin_indep_lem_5 {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem linear_map_eventually_eq_of_lin_indep_lem {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let aux_sym_5053 := Module.Basis.sumExtend hA
  let aux_sym_5718 := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis aux_sym_5053; have := Module.Finite.finite_basis aux_sym_5718
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (aux_sym_5718.indexEquiv aux_sym_5053)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := aux_sym_5718.equiv aux_sym_5053 ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← eq_of_lin_indep_lem_5 hB, Module.Basis.equiv_apply]; exact eq_of_lin_indep_lem_5 _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end aux_sym_4249.aux_sym_1256.AuxNs6756
