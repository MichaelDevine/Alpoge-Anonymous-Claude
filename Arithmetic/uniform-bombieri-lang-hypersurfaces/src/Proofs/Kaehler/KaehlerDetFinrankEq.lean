module
public import Proofs.Scheme.SchemeSheafNumberField10
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs2182
open AlgebraicGeometry Module aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790

variable {k : Type} [Field k] {V : AuxNs4790 k}

private theorem eq_of_kaehler_sum_lem_3 (h_step_30533 : kaehlerAlgHomSumDef) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, AuxNs1037 x (z i))
    (hgen : ∀ f, AuxNs1037 x f → ∃ c : Fin V.dim → V.K, (∀ l, AuxNs1037 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : sumDef_84 x ω) :
    ∃ s, AuxNs1037 x s ∧ ω = s • aux_sym_245 z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := h_step_30533 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' aux_sym_7719 using he
    exact ⟨e', by simp only [aux_sym_7719, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem ne_zero_of_kaehler_lin_indep_lem (hK : AuxNs6223) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    aux_sym_245 z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • aux_sym_245 z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : aux_sym_245 z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (aux_sym_245 z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • aux_sym_245 z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (aux_sym_245 z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • aux_sym_245 z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have aux_sym_8526 : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (aux_sym_245 z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) aux_sym_8526

private theorem aux_mem_lem_324 {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, AuxNs1037 x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, AuxNs1037 y (c i) := by
  choose W hxW hW using fun i => aux_mem_lem_2562 (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem aux_lem_15802 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem aux_exists_lem_38 (hCE : AuxNs4914) (hCB : kaehlerLinIndepSumDef)
    (hK : AuxNs6223) (h_step_30533 : kaehlerAlgHomSumDef) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.AuxNs84, D.auxDef_13528 ω := by
  choose U hxU using fun x : V.X => aux_lem_15802 x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, AuxNs1037 y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have aux_sym_2720 := fun x => ne_zero_of_kaehler_lin_indep_lem hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (aux_sym_2720 x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have h_step_42453 : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, AuxNs1037 y f →
      ∃ c : Fin V.dim → V.K, (∀ l, AuxNs1037 y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := aux_mem_lem_324 (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, aux_sym_5952⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := aux_sym_5952 f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (aux_sym_5398 y).sum_mem fun m _ => (aux_sym_5398 y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using h_step_42453
  have h_step_31185 : ∀ x y, y ∈ W x → ∀ ω', sumDef_84 y ω' →
      ∃ a, AuxNs1037 y a ∧ ω' = a • aux_sym_245 (t x ∘ I x) := fun x y hy _ h =>
    eq_of_kaehler_sum_lem_3 h_step_30533 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → sumDef_84 y (aux_sym_245 (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (aux_sym_5398 y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have h_step_28292 : ∀ x y, y ∈ W x → AuxNs1037 y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_step_31185 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (aux_sym_2720 x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have h_step_42872 : ∀ x y, y ∈ W x → AuxNs1037 y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_step_31185 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (aux_sym_2720 y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), h_step_28292 x y hy,
    by rw [inv_div]; exact h_step_42872 x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := h_step_31185 x x (hxW x) _ h
    have aux_sym_8343 : f * g x = a := smul_left_injective V.K (aux_sym_2720 x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact aux_sym_8343 ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end aux_sym_5167.AuxNs416.AuxNs2182

namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry aux_sym_5167.AuxNs416.AuxNs2182

theorem aux_lem_26205 : AuxNs2182 := by
  intro hCE _ hCB hK h_step_30533 k _ V
  refine ⟨fun ω hω => aux_exists_lem_38 hCE hCB hK h_step_30533 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := aux_lem_15802 (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := aux_exists_lem_38 hCE hCB hK h_step_30533 _
    (ne_zero_of_kaehler_lin_indep_lem hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end aux_sym_5167.AuxNs416
