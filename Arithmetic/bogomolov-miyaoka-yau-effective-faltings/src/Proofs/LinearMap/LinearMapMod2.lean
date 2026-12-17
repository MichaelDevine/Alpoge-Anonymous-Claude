import Proofs.Derivation.DerivationMatrixDet30

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

namespace LinearMapNs

variable {k X Y W : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem of_linear_map_lem_16 (hf : matrixTraceSubmoduleDef_3) {E : X →ₗ[k] Y} (E' : Y →ₗ[k] W) (h : linearMapDef_128 E) : linearMapDef_128 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inl h)

theorem of_linear_map_lem_18 (hf : matrixTraceSubmoduleDef_3) (E : X →ₗ[k] Y) {E' : Y →ₗ[k] W} (h : linearMapDef_128 E') : linearMapDef_128 (E' ∘ₗ E) :=
  (hf k X Y).2.1 W E E' (Or.inr h)

theorem of_linear_map_lem_10 (hf : matrixTraceSubmoduleDef_3) {E E' : X →ₗ[k] Y} (h : linearMapDef_128 E) (h' : linearMapDef_128 E') : linearMapDef_128 (E + E') :=
  ((hf k X Y).1 E E' h h').1

theorem aux_lem_2050 (hf : matrixTraceSubmoduleDef_3) {E E' : X →ₗ[k] Y} (h : linearMapDef_128 E) (h' : linearMapDef_128 E') : linearMapDef_128 (E - E') :=
  ((hf k X Y).1 E E' h h').2

theorem aux_eq_lem_5697 (hf : matrixTraceSubmoduleDef_3) {E E' : End k X} (h : linearMapDef_128 E) (h' : linearMapDef_128 E') :
    traceLinearMapDef_2 (E + E') = traceLinearMapDef_2 E + traceLinearMapDef_2 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').1

theorem aux_eq_lem_10038 (hf : matrixTraceSubmoduleDef_3) {E E' : End k X} (h : linearMapDef_128 E) (h' : linearMapDef_128 E') :
    traceLinearMapDef_2 (E - E') = traceLinearMapDef_2 E - traceLinearMapDef_2 E' :=
  ((hf k X X).2.2.1 E E' 0 h h').2.1

theorem eq_of_linear_map_lem_83 (hf : matrixTraceSubmoduleDef_3) (u : X →ₗ[k] Y) (v : Y →ₗ[k] X) (hu : linearMapDef_128 u) :
    traceLinearMapDef_2 (u ∘ₗ v) = traceLinearMapDef_2 (v ∘ₗ u) :=
  (hf k X Y).2.2.2.1 u v hu

end LinearMapNs

open LinearMapNs in
theorem aux_lem_8486 : auxDef_3644 := by
  intro hf k A V _ _ _ _ _ p s T T' U U' hps hT hT'
  obtain ⟨he, aux_sym_7719⟩ := hps
  have aux_sym_2314 : ∀ (T : End k A) (U : End k V), linearMapDef_128 (p ∘ₗ T - U ∘ₗ p) → linearMapDef_128 (p ∘ₗ T ∘ₗ s - U) := by
    intro T U h
    have eq : p ∘ₗ T ∘ₗ s - U = (p ∘ₗ T - U ∘ₗ p) ∘ₗ s - U ∘ₗ (LinearMap.id - p ∘ₗ s) := by
      ext x; simp
    rw [eq]
    exact aux_lem_2050 hf (of_linear_map_lem_18 hf s h) (of_linear_map_lem_16 hf U aux_sym_7719)
  have key : ∀ (T T' : End k A) (U U' : End k V), linearMapDef_128 (p ∘ₗ T - U ∘ₗ p) → linearMapDef_128 (p ∘ₗ T' - U' ∘ₗ p) →
      linearMapDef_128 (p ∘ₗ (T * T') ∘ₗ s - U * U') ∧
      aux_decl_834 p s (T * T') (U * U') = traceLinearMapDef_2 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') +
        traceLinearMapDef_2 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        traceLinearMapDef_2 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) +
        traceLinearMapDef_2 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) + traceLinearMapDef_2 ((p ∘ₗ T ∘ₗ s - U) ∘ₗ U') +
        traceLinearMapDef_2 (U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) := by
    intro T T' U U' h h'
    have hE := aux_sym_2314 T U h
    have h_step_42058 := aux_sym_2314 T' U' h'
    have eq : p ∘ₗ (T * T') ∘ₗ s - U * U' = (((p ∘ₗ T ∘ₗ s - U) ∘ₗ (p ∘ₗ T' ∘ₗ s - U') +
        (p ∘ₗ T ∘ₗ s - U) ∘ₗ U') + U ∘ₗ (p ∘ₗ T' ∘ₗ s - U')) +
        (p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) := by
      ext x; simp; abel
    have h1 := of_linear_map_lem_18 hf (p ∘ₗ T' ∘ₗ s - U') hE
    have h2 := of_linear_map_lem_18 hf U' hE
    have h3 := of_linear_map_lem_16 hf U h_step_42058
    have h4 := of_linear_map_lem_18 hf (T' ∘ₗ s) he
    have h5 := of_linear_map_lem_16 hf (p ∘ₗ T) h4
    refine ⟨eq ▸ of_linear_map_lem_10 hf (of_linear_map_lem_10 hf (of_linear_map_lem_10 hf h1 h2) h3) h5, ?_⟩
    have aux_sym_2220 : traceLinearMapDef_2 ((p ∘ₗ T) ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s)) =
        traceLinearMapDef_2 ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T) -
        traceLinearMapDef_2 (((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T)) := by
      rw [← eq_of_linear_map_lem_83 hf _ _ h4]
      have aux_sym_7377 : ((LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ s) ∘ₗ (p ∘ₗ T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ T' ∘ₗ T -
          ((LinearMap.id - s ∘ₗ p) ∘ₗ T') ∘ₗ ((LinearMap.id - s ∘ₗ p) ∘ₗ T) := by
        ext x; simp; abel
      rw [aux_sym_7377, aux_eq_lem_10038 hf (of_linear_map_lem_18 hf (T' ∘ₗ T) he)
        (of_linear_map_lem_16 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T') (of_linear_map_lem_18 hf T he))]
    show traceLinearMapDef_2 ((LinearMap.id - s ∘ₗ p) ∘ₗ T ∘ₗ T') + traceLinearMapDef_2 (p ∘ₗ (T * T') ∘ₗ s - U * U') = _
    rw [eq, aux_eq_lem_5697 hf (of_linear_map_lem_10 hf (of_linear_map_lem_10 hf h1 h2) h3) h5, aux_eq_lem_5697 hf (of_linear_map_lem_10 hf h1 h2) h3,
      aux_eq_lem_5697 hf h1 h2, aux_sym_2220]
    ring
  obtain ⟨aux_sym_5336, r1⟩ := key T T' U U' hT hT'
  obtain ⟨aux_sym_5555, r2⟩ := key T' T U' U hT' hT
  have hE := aux_sym_2314 T U hT
  have h_step_42058 := aux_sym_2314 T' U' hT'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have lsub : aux_decl_834 p s (T * T' - T' * T) (U * U' - U' * U) =
        aux_decl_834 p s (T * T') (U * U') - aux_decl_834 p s (T' * T) (U' * U) := by
      unfold aux_decl_834
      have aux_sym_1323 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T' - T' * T) =
          (LinearMap.id - s ∘ₗ p) ∘ₗ (T * T') - (LinearMap.id - s ∘ₗ p) ∘ₗ (T' * T) :=
        LinearMap.comp_sub _ _ _
      have aux_sym_1492 : p ∘ₗ (T * T' - T' * T) ∘ₗ s - (U * U' - U' * U) =
          (p ∘ₗ (T * T') ∘ₗ s - U * U') - (p ∘ₗ (T' * T) ∘ₗ s - U' * U) := by
        ext x; simp; abel
      rw [aux_sym_1323, aux_sym_1492, aux_eq_lem_10038 hf (of_linear_map_lem_18 hf _ he) (of_linear_map_lem_18 hf _ he), aux_eq_lem_10038 hf aux_sym_5336 aux_sym_5555]
      ring
    have s1 := eq_of_linear_map_lem_83 hf ((LinearMap.id - s ∘ₗ p) ∘ₗ T) ((LinearMap.id - s ∘ₗ p) ∘ₗ T')
      (of_linear_map_lem_18 hf T he)
    have s2 := eq_of_linear_map_lem_83 hf (p ∘ₗ T' ∘ₗ s - U') (p ∘ₗ T ∘ₗ s - U) h_step_42058
    have aux_sym_7098 := eq_of_linear_map_lem_83 hf (p ∘ₗ T ∘ₗ s - U) U' hE
    have aux_sym_9858 := eq_of_linear_map_lem_83 hf (p ∘ₗ T' ∘ₗ s - U') U h_step_42058
    rw [lsub, r1, r2, s1, s2, ← aux_sym_7098, aux_sym_9858]
    ring
  · have eq : p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p =
        ((p ∘ₗ T - U ∘ₗ p) ∘ₗ T' + U ∘ₗ (p ∘ₗ T' - U' ∘ₗ p)) -
        ((p ∘ₗ T' - U' ∘ₗ p) ∘ₗ T + U' ∘ₗ (p ∘ₗ T - U ∘ₗ p)) := by
      ext x; simp; abel
    rw [eq]
    exact aux_lem_2050 hf (of_linear_map_lem_10 hf (of_linear_map_lem_18 hf T' hT) (of_linear_map_lem_16 hf U hT'))
      (of_linear_map_lem_10 hf (of_linear_map_lem_18 hf T hT') (of_linear_map_lem_16 hf U' hT))
  · unfold aux_decl_834
    have aux_sym_1323 : (LinearMap.id - s ∘ₗ p) ∘ₗ (T + T') =
        (LinearMap.id - s ∘ₗ p) ∘ₗ T + (LinearMap.id - s ∘ₗ p) ∘ₗ T' := LinearMap.comp_add _ _ _
    have aux_sym_1492 : p ∘ₗ (T + T') ∘ₗ s - (U + U') = (p ∘ₗ T ∘ₗ s - U) + (p ∘ₗ T' ∘ₗ s - U') := by
      ext x; simp; abel
    rw [aux_sym_1323, aux_sym_1492, aux_eq_lem_5697 hf (of_linear_map_lem_18 hf _ he) (of_linear_map_lem_18 hf _ he), aux_eq_lem_5697 hf hE h_step_42058]
    ring
  · intro h_step_3945 h
    unfold aux_decl_834
    have q : p ∘ₗ T ∘ₗ s - h_step_3945 = (p ∘ₗ T ∘ₗ s - U) + (U - h_step_3945) := by abel
    rw [q, aux_eq_lem_5697 hf hE h]
    ring

end aux_sym_5167.AuxNs6291.AuxNs253
