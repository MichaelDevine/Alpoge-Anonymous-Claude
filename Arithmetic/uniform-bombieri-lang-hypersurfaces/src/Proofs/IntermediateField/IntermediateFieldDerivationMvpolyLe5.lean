import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNonempty
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem4
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3352
open MvPolynomial IntermediateField Set Module aux_sym_9017
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open AuxNs5946 (aux_sym_7787)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem aux_lem_474 (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem aux_lem_22532 [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : AuxStruct153 z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, aux_sym_10287 k O → aux_sym_6738 D O m g (ht x O ^ c)) (O : ValuationSubring L) (aux_sym_8177 : aux_sym_10287 F O) : aux_sym_6738 D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := aux_sym_8177.1
  rcases aux_sym_7442.aux_sym_5108 φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [aux_sym_7442.aux_sym_9735 φ cm, show aux_sym_7980 D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (aux_sym_2116 le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (aux_le_lem_338 _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ aux_sym_8177.2 c'⟩
  obtain ⟨β, b, -, e⟩ := aux_ne_zero_lem_662 x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (aux_sym_2116 ?_ fun i => aux_lem_474 φ O ((aux_le_lem_7029 x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact aux_le_lem_338 _ _
      · exact aux_le_lem_7029 (φ ∘ x) O i
    · simpa only [map_one] using aux_lem_474 φ O (a := 1) (b := β) (by rw [map_one, e]; exact aux_le_lem_338 _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [aux_sym_7442.aux_sym_9735 φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using aux_lem_474 φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem aux_sym_400 (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem aux_sym_2467 (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem aux_sym_3021 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_8860 : aux_sym_9017.auxDef_14185) (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.auxDef_3458 := by
  rintro aux_sym_5932 ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ aux_sym_8277 K _ _ ge n hn z D l u n0 f top ⟨P, P0, aux_sym_6279, aux_sym_5771⟩ ⟨aux_sym_7933, u0, aux_sym_9835, aux_sym_10069⟩ _ => ?_⟩
  have := aux_sym_7755 aux_sym_7787 k
  have : Countable aux_sym_7787 := AuxNs5290.aux_lem_27125 ℚ aux_sym_7787
  have : Countable k := by
    obtain ⟨T, hT⟩ := id aux_sym_8277
    have := AuxNs5290.aux_lem_15669 (F := aux_sym_7787) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := aux_sym_7787) (E := k)).surjective.countable
  obtain ⟨e⟩ := AuxNs5290.aux_sym_240 k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K f.fg ℂ
  have top' := aux_sym_2467 j fr.1 top
  obtain ⟨D', f', -⟩ := (aux_sym_7649 ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (AuxNs572.aux_decl_19 fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => aux_lem_22532 (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (AuxNs572.aux_sym_158 j f.tb f.dual f'.dual) z a
  refine h s L (aux_sym_4751.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans aux_sym_6279, ?_⟩ ⟨aux_sym_7933, (map_ne_zero j).2 u0, fun O d => ?_, fun b aux_sym_3389 => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [aux_sym_5771, map_zero])
  · exact (up (-1) l u (fun O d => (aux_sym_9835 O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [aux_sym_8860 k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (aux_sym_400 j _ (aux_sym_8551 k K f.fg (Fin n) _ D f _).1).trans (aux_sym_10069 b aux_sym_3389)
  · obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_5932 k K f.fg (Fin n) _ D f aux_sym_8277 l aux_sym_7933 ((Submodule.ne_bot_iff _).2 ⟨u, aux_iff_lem_279.2 fun O d => (aux_sym_9835 O d).mono (inv_le_one_of_one_le₀ (aux_le_lem_338 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 aux_sym_6713, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (aux_lem_31587 (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end AuxNs2186.AuxNs3352
