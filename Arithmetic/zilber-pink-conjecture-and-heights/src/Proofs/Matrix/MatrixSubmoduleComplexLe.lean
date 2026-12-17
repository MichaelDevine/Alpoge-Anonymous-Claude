import Proofs.MvPolynomial.MvpolyMatrixSubmodule86
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.Matrix.MatrixSubgroupContinuousEq
import Proofs.MvPolynomial.MvpolyMatrixComplexMem3

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_8303
open Matrix aux_sym_6671 AuxNs1671 Set
open AuxNs1671.AuxNs6218 (aux_sym_7570 aux_sym_5787 aux_sym_179 aux_sym_2974 aux_sym_1043 aux_sym_2838)
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_14402 aux_sym_10057)
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
theorem aux_le_lem_1857 (𝔥 : aux_sym_9078.Lie (g + r)) : aux_sym_2832.aux_decl_215 g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem aux_sym_6727 : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def auxDef_3464 (e : AuxNs79 D μ₀ r B 𝔲) : AuxNs79 D.aux_decl_417 μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨aux_sym_6727, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (aux_le_lem_1857 ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.aux_sym_1028, e.inj, e.pt, e.col, e.aux_sym_5846⟩

variable {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ}
theorem sound (a : AuxStruct182) (t : auxDef_6380) (l1 : finrankDef_40) (lm : aux_sym_8736 B r M θ) : aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1043 M ⊥) := by
  obtain ⟨𝒯, aux_sym_5355⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @AuxNs1671.AuxStruct23.aux_sym_4293
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (aux_sym_9078.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (aux_sym_9078.AuxNs196 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (aux_sym_9078.AuxNs196 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine AuxNs383.aux_sym_5238.aux_sym_218 (fun V v _ => aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_5355 v) ((countable_range fun l : B.L r => AuxNs6218.aux_sym_1032 M {z | aux_sym_7570 l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ aux_sym_6727 p u).1; ⟨_, ⟨⟨_, p, w, aux_le_lem_1857 _, rfl⟩, AuxNs1671.aux_mem_lem_2483 ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := AuxNs6376.aux_le_lem_7532 a t l1 lm.aux_sym_5807.2.1 h m
    exact AuxNs6376.aux_lem_19605 a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((AuxNs6376.aux_subset_lem_45 (aux_le_lem_6824 a k.1 (aux_le_lem_1857 _)) p).trans k.2)

theorem aux_sym_8351 (a : AuxStruct182) (t : auxDef_6380) (l1 : finrankDef_40) (h_step_21256 : AuxNs3028) : auxDef_3621 := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, aux_sym_9946, -⟩, ⟨𝒯, aux_sym_5355⟩, sep, -⟩ := lm
  beta_reduce
  generalize aux_sym_2838 (aux_sym_2832.co M) θ = Θ at s0 aux_sym_5355 sep ⊢
  obtain ⟨-, -, d3, aux_sym_5663⟩ := h_step_21256 n D.aux_decl_417 μ₀ p g r B ⊥ (auxDef_3464 e)
  have m : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have aux_sym_9551 : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, ∀ μ' ∈ AuxNs1671.aux_sym_94 D μ₀, aux_sym_9078.aux_sym_5591 (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.aux_decl_417 Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have aux_sym_4919 : ∀ W ⊆ AuxNs1671.aux_sym_94 D μ₀, aux_decl_279 (B.X r) Θ e.σ W = AuxNs6218.aux_sym_1032 M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => AuxNs1671.aux_subset_lem_64 (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (aux_sym_2832.aux_sym_9218 a.l u) δ (aux_sym_2902.aux_sym_10111 aux_sym_9946 v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ AuxNs1671.aux_sym_94 D μ₀ → aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → aux_decl_279 (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (aux_lem_14402 c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, AuxNs1671.AuxStruct23.AuxNs2662 D.aux_decl_417 U → (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U).Nonempty → aux_sym_1043 M ⊥ (aux_decl_279 (B.X r) Θ e.σ (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U)) ∧
      aux_decl_279 (B.X r) Θ e.σ (aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U)) = aux_decl_279 (B.X r) Θ e.σ (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : aux_sym_1043 M ⊥ (aux_decl_279 (B.X r) Θ e.σ (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, aux_le_lem_1857 _,
      (aux_sym_4919 (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) fun _ x => x.1).trans (congrArg (AuxNs6218.aux_sym_1032 M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : aux_sym_2832.aux_decl_443 (Eqv D.aux_decl_417 Γ) (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) ⊆ AuxNs1671.aux_sym_94 D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := aux_iff_lem_928.1 w
      exact AuxNs1671.AuxStruct23.aux_sym_5908.aux_sym_208 (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (aux_sym_9551 _ q.1.1 _ (c v)).2 q.2⟩)
      (aux_sym_2578 fun x v => ⟨x, v, AuxNs1671.AuxStruct23.aux_sym_1001 x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (aux_sym_9551 μ u μ' v).trans aux_iff_lem_928, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [aux_sym_4919 V (aux_sym_840 (aux_sym_7613 (D := D.aux_decl_417) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @AuxNs1671.AuxStruct23.aux_sym_4293
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_5355 (𝒞 := (fun U => aux_decl_279 (B.X r) Θ e.σ (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U)) ''
      {U | AuxNs1671.AuxStruct23.AuxNs2662 D.aux_decl_417 U ∧ (AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U).Nonempty ∧ ∀ x ∈ AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (aux_lem_14402 c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := AuxNs6376.aux_le_lem_7532 a t l1 aux_sym_9946 h i
        obtain ⟨U, u, u', k⟩ := aux_sym_5663 l' x v w.1 (aux_le_lem_1857 _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := AuxNs1671.aux_sym_108 D.aux_decl_417 μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end AuxNs5875.aux_sym_8303
