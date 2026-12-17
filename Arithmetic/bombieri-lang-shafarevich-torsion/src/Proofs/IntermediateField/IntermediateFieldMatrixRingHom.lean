import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197.AuxNs1100
open IntermediateField aux_sym_10583 aux_sym_9017 GT Set AuxNs5267.aux_sym_2504.J
open Fintype (card)

theorem aux_sym_376 (h_step_32653 : aux_sym_3197.derivationDef_17) (aux_sym_2548 : aux_sym_3197.algHomFinsetDef_6) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : aux_sym_3197.auxDef_11178 := by
  intro Ω R _ _ _ _ ι _ J x hx aux_sym_6360 _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, h_step_32653 Ω R ι J x hx aux_sym_6360 n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (comap_iff_of_ring_hom_lem_19 (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (comap_iff_of_ring_hom_lem_19 (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : aux_sym_10349 J O.valuation x := ⟨j, hj, fun i => (aux_sym_85 O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => aux_sym_2548 Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' aux_sym_4243 O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := aux_ne_zero_lem_662 (algebraMap Ω L ∘ b) O
  have H1 := aux_le_lem_338 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ aux_sym_9017.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact aux_le_lem_7029 (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ aux_sym_9017.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (aux_sym_4243.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have aux_sym_3452 := (aux_sym_9017.AuxNs4357.aux_sym_55 tb co.aux_sym_4243 e aux_sym_4243.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at aux_sym_3452
  obtain ⟨a, a'⟩ := aux_sym_216 aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_4243 o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (aux_sym_7980 D (u i))) (fun i => e i (g (K i))) aux_sym_3452
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := aux_sym_79 (e i) O H1 (hT _) (hu i)
      rwa [aux_sym_6083, map_div₀, map_prod] at r
  refine aux_sym_105 p hβ H1 a fun h1 off => a' h1 fun i c => of_ring_hom_lem_29 (e i : R →+* L) O (hu' i (fun c m => ?_) ((comap_iff_of_ring_hom_lem_19 _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end aux_sym_3197.AuxNs1100
