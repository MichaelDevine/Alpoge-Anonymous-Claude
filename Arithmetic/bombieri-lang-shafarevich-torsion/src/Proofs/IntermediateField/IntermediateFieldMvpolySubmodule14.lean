import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem7

set_option autoImplicit false
namespace AuxNs2186.AuxNs2720
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem aux_decl_38 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_7269 : aux_sym_9017.auxDef_10264) (aux_sym_1776 : AuxNs2186.auxDef_13312) (aux_sym_8445 : AuxNs2186.intermediateFieldSubmoduleDef_3) (aux_sym_734 : AuxNs2186.auxDef_6416) (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6) (aux_sym_6366 : AuxNs2186.algHomEventuallyFilterDef) : AuxNs2186.aux_sym_3882 := by
  intro E R kl m C N s r κ e ξ η f ⟨aux_sym_6612, m0, aux_sym_1305, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, aux_sym_7413, aux_sym_624, h_step_9543⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, h_step_28952, hχ⟩ := aux_sym_8571 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, aux_sym_2554 n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((aux_sym_1916 F L φ _ κ).2 σ).2 _ aux_sym_624
  have lang : AuxNs5666 Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (aux_sym_1776 E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 aux_sym_7413 q
    obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, aux_sym_1186, by omega, by rw [aux_sym_6544]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (aux_sym_970 χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.auxDef_13048 F W := of_option_lem_13 aux_sym_7649 aux_sym_7269 h_step_28952 (fun o => aux_sym_299 χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 aux_sym_1305) ind m0 fun fg D aux_sym_4243 o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (aux_sym_6366 F W χ _ κ s r η m (f o) _ h_step_28952 aux_sym_624 (aux_sym_734 F W fg _ _ D aux_sym_4243 inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have aux_sym_3843 : ∀ i j, aux_sym_283 N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (aux_sym_283 N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [aux_sym_283, map_sum, map_mul]
    rfl
  have e1 := fun i => aux_sym_970 (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (aux_sym_3843 i)
  have e2 := aux_sym_970 φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := aux_sym_8445 E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ h_step_9543 (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (aux_sym_283 N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, aux_sym_6612⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, aux_sym_6612⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, aux_sym_6612⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, aux_sym_6612⟩) / f none))
end AuxNs2186.AuxNs2720
